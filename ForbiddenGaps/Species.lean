import ForbiddenGaps.SlideClasses

/-!
# Arbitrary species on a path

A word is a list of optional particles, with none denoting a vacancy. The
skeleton keeps the particles in order. Its binary projection keeps the
particle positions. Both maps together are injective. A slide in the
projection lifts with the original species, and a particle swap projects
to a stationary step. Species need not be ordered or even finite.
-/
namespace Species
open Words Words.Letter Gaps Slides PrefixDistance Compartments

variable {P : Type*}
abbrev Seq (P : Type*) := List (Option P)
abbrev Restrictions (P : Type*) := P → P → Set ℕ

/-- Remove vacancies but retain each species. -/
def sk (w : Seq P) : List P := w.filterMap id

/-- Erase the species but retain whether each site is occupied. -/
def mark : Option P → Letter
  | none => o
  | some _ => L

/-- Projection onto the binary vacancy pattern. -/
def shadow (w : Seq P) : Word := w.map mark

/-- Forbidden sets encode Section 2.1 by F p q = ℕ ∖ A_pq on C and
the empty set off C. Both exterior gaps are free. -/
def rules (F : Restrictions P) (s : List P) : Rules
  | 0 => ∅
  | j+1 => {k | ∃ p q, s[j]? = some p ∧ s[j+1]? = some q ∧ k ∈ F p q}

/-- Equation (3) in the general species model. -/
def Good (F : Restrictions P) (u : Seq P) := Legal (rules F (sk u)) (shadow u)

/-- One swap between a particle and a vacancy, in either direction. -/
inductive Move : Seq P → Seq P → Prop where
  | right (a b : Seq P) (p : P) : Move (a ++ some p :: none :: b) (a ++ none :: some p :: b)
  | left (a b : Seq P) (p : P) : Move (a ++ none :: some p :: b) (a ++ some p :: none :: b)

/-- A slide in the induced subgraph of admissible words. -/
def LegalMove (F : Restrictions P) (u v : Seq P) := Good F u ∧ Good F v ∧ Move u v

variable {F : Restrictions P} {u v w : Seq P} {n : ℕ}

/-- Slot membership is exactly the condition on all consecutive particle
pairs in the skeleton. -/
theorem good_iff : Good F u ↔ ∀ j p q, (sk u)[j]? = some p → (sk u)[j+1]? = some q →
    gz (shadow u) (j+1) ∉ F p q := by
  constructor
  · exact fun h j p q hp hq bad => h (j+1) ⟨p,q,hp,hq,bad⟩
  · intro h i
    cases i with
    | zero => exact fun h => h
    | succ j =>
      rintro ⟨p,q,hp,hq,bad⟩
      exact h j p q hp hq bad

/-- The projection has one identical particle for each skeleton entry. -/
theorem sk_shadow (u : Seq P) : skeleton (shadow u) = List.replicate (sk u).length L := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp [shadow,sk,mark,List.replicate_succ] at ih ⊢ <;> exact ih

/-- The skeleton and the occupancy pattern determine the entire word. -/
theorem recover (hs : sk u = sk v) (he : shadow u = shadow v) : u = v := by
  induction u generalizing v with
  | nil => simpa [shadow] using he.symm
  | cons a u ih =>
    cases v with
    | nil => simp [shadow] at he
    | cons b v =>
      cases a <;> cases b <;> simp [sk,shadow,mark] at hs he ⊢
      · exact ih hs he
      · exact ⟨hs.1,ih hs.2 he⟩

/-- A particle-vacancy move always swaps distinct adjacent letters. -/
theorem Move.swap (h : Move u v) : Swap u v := by
  cases h with
  | left a b p => exact .mk a b _ _ (by simp)
  | right a b p => exact .mk a b _ _ (by simp)

/-- A slide keeps the full ordered list of species. -/
theorem Move.sk_eq (h : Move u v) : sk u = sk v := by
  cases h <;> simp [sk]

/-- A slide projects to exactly one binary slide. -/
theorem Move.project (h : Move u v) : Slide (shadow u) (shadow v) := by
  cases h with
  | left a b p => exact ⟨shadow a,shadow b,L,by decide,.inl (by simp [shadow,mark])⟩
  | right a b p => exact ⟨shadow a,shadow b,L,by decide,.inr (by simp [shadow,mark])⟩

/-- Locate the adjacent sites of a projected exchange in its source word. -/
theorem split_shadow {a b : Word} {x y : Letter} (h : shadow u = a ++ x :: y :: b) :
    ∃ c d p q, u = c ++ p :: q :: d ∧ shadow c = a ∧ shadow d = b ∧
      mark p = x ∧ mark q = y := by
  obtain ⟨c,t,e,l,r⟩ := List.map_eq_append_iff.mp h
  obtain ⟨p,t',rfl,hp,h'⟩ := List.map_eq_cons_iff.mp r
  obtain ⟨q,d,rfl,hq,hd⟩ := List.map_eq_cons_iff.mp h'
  exact ⟨c,d,p,q,e,l,hd,hp,hq⟩

/-- Lift one binary slide with the species already present at the occupied site. -/
theorem lift_move {z : Word} (h : Slide (shadow u) z) :
    ∃ v, Move u v ∧ shadow v = z := by
  obtain ⟨a,b,p,hp,⟨start,rfl⟩|⟨start,rfl⟩⟩ := h
  · obtain ⟨c,d,x,y,rfl,rfl,rfl,hx,hy⟩ := split_shadow start
    cases x <;> cases y <;> simp [mark] at hx hy <;> subst p <;> try contradiction
    exact ⟨_,.left _ _ _,by simp [shadow,mark]⟩
  · obtain ⟨c,d,x,y,rfl,rfl,rfl,hx,hy⟩ := split_shadow start
    cases x <;> cases y <;> simp [mark] at hx hy <;> subst p <;> try contradiction
    exact ⟨_,.right _ _ _,by simp [shadow,mark]⟩

/-- Lift a path even before its final species word has been specified. -/
theorem lift_exists {z : Word}
    (h : Steps (EdgeJ (rules F (sk u))) (shadow u) z n) :
    ∃ v, sk u = sk v ∧ shadow v = z ∧ Steps (LegalMove F) u v n := by
  induction n generalizing u with
  | zero => cases h; exact ⟨_,rfl,rfl,.nil _⟩
  | succ n ih =>
    cases h with
    | @cons _ mid _ _ e t =>
      obtain ⟨w,m,rfl⟩ := lift_move e.2.2
      have hw : Good F w := by unfold Good; rw [← m.sk_eq]; exact e.2.1
      rw [m.sk_eq] at t
      obtain ⟨v,hs,hz,path⟩ := ih t
      exact ⟨v,m.sk_eq.trans hs,hz,.cons ⟨e.1,hw,m⟩ path⟩

/-- Lifting a projected path recovers the specified endpoint, with the same
length and the same slot rules at every intermediate vertex. -/
theorem lift (hs : sk u = sk v)
    (h : Steps (EdgeJ (rules F (sk u))) (shadow u) (shadow v) n) :
    Steps (LegalMove F) u v n := by
  obtain ⟨w,sw,eq,t⟩ := lift_exists h
  rwa [recover (sw.symm.trans hs) eq] at t

/-- A legal species path projects to a legal path for the fixed initial
skeleton, preserving all step counts. -/
theorem project (h : Steps (LegalMove F) u v n) :
    sk u = sk v ∧ Steps (EdgeJ (rules F (sk u))) (shadow u) (shadow v) n := by
  induction h with
  | nil => exact ⟨rfl,.nil _⟩
  | @cons u w v n e _ ih =>
    obtain ⟨a,b,m⟩ := e
    refine ⟨m.sk_eq.trans ih.1,.cons ⟨a,?_,m.project⟩ ?_⟩
    · rw [m.sk_eq]; exact b
    · rw [m.sk_eq]; exact ih.2

/-- A swap of two particles projects to equality. Every other swap
projects to a swap of distinct letters. -/
theorem project_swap (h : Swap u v) :
    shadow u = shadow v ∨ Swap (shadow u) (shadow v) := by
  obtain ⟨a,b,p,q,_⟩ := h
  by_cases e : mark p = mark q
  · left; simp [shadow,e]
  · right
    simpa [shadow] using Swap.mk (shadow a) (shadow b) (mark p) (mark q) e

/-- Projection never increases the length of an unrestricted path.
No hypothesis fixes the skeleton of intermediate vertices. -/
theorem contract (h : Steps Swap u v n) :
    ∃ k, k ≤ n ∧ Walk (shadow u) (shadow v) k := by
  induction h with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | cons e _ ih =>
    obtain ⟨k,le,path⟩ := ih
    rcases project_swap e with eq|step
    · rw [eq]; exact ⟨k,by omega,path⟩
    · exact ⟨k+1,by omega,.cons step path⟩

/-- The three slide invariants. The projection is used only to read gaps.
The first condition compares the full species lists. -/
def Match (F : Restrictions P) (u v : Seq P) :=
  sk u = sk v ∧ Bands (rules F (sk u)) (shadow u) (shadow v) ∧
    Totals (Tight (rules F (sk u)) (shadow u)) (shadow u) (shadow v)

/-- The number of slides predicted by the prefix discrepancies. -/
def lengthBound (u v : Seq P) := discrepancy (shadow u) (shadow v)

/-- The explicit sum of absolute differences uses exactly m interior
prefixes for m particles. -/
theorem formula (u v : Seq P) :
    lengthBound u v = ∑ i ∈ Finset.range (sk u).length,
      (∑ j ∈ Finset.range (i+1),
        ((gz (shadow u) j : ℤ) - (gz (shadow v) j : ℤ))).natAbs := by
  unfold lengthBound discrepancy
  rw [cost_sum,sk_shadow,List.length_replicate]

/-- The lower bound applies to every unrestricted word path. -/
theorem lower (h : Steps Swap u v n) : lengthBound u v ≤ n := by
  obtain ⟨k,le,path⟩ := contract h
  exact (PrefixDistance.lower path _).trans le

/-- Matching the invariants constructs a shortest legal slide path. -/
theorem realize (a : Good F u) (b : Good F v) (m : Match F u v) :
    Steps (LegalMove F) u v (lengthBound u v) := by
  obtain ⟨s,band,totals⟩ := m
  apply lift s
  exact shortest a (by rw [s]; exact b) (by rw [sk_shadow,sk_shadow,s]) band totals

/-- Paper I 2.2, reachability for arbitrary ordered species constraints. -/
theorem slide_iff (a : Good F u) (b : Good F v) :
    Relation.ReflTransGen (LegalMove F) u v ↔ Match F u v := by
  constructor
  · intro h
    obtain ⟨_,p⟩ := steps_of_reach h
    obtain ⟨s,t⟩ := project p
    exact ⟨s,(necessary a t).2⟩
  · exact fun h => (realize a b h).reach

/-- Paper I 2.2, metric assertion. The displayed common length is
attained in each graph and is a lower bound even with arbitrary swaps. -/
theorem isometry (a : Good F u) (b : Good F v)
    (h : Relation.ReflTransGen (LegalMove F) u v) :
    let d := lengthBound u v
    Steps (LegalMove F) u v d ∧ Steps (Edge (Good F)) u v d ∧ Steps Swap u v d ∧
      (∀ k, Steps (Edge (Good F)) u v k → d ≤ k) ∧ ∀ k, Steps Swap u v k → d ≤ k := by
  have p := realize a b ((slide_iff a b).mp h)
  have e : Steps (Edge (Good F)) u v (lengthBound u v) :=
    p.mono fun _ _ f => ⟨f.1,f.2.1,f.2.2.swap⟩
  exact ⟨p,e,e.mono (fun _ _ f => f.2.2),fun _ t => lower (t.mono (fun _ _ f => f.2.2)),
    fun _ t => lower t⟩

end Species
