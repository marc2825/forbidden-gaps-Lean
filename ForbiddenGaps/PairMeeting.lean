import ForbiddenGaps.PairInside

/-!
# Making consecutive fillers meet

Send one unit across intervening slots in whichever direction is
available. A free nonempty endpoint can both lend and receive.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- A positive unrestricted gap can lend a unit. -/
theorem lender (h : a.free F) (p : 0 < a.z) : ∃ b : Gap, a = b.up ∧ b.ok F := by
  rcases a with ⟨P,Q,_|n⟩
  · contradiction
  · exact ⟨g P Q n,rfl,h _⟩
/-- Moving one unit to the left puts the pair in the first gap. -/
theorem meet_left (g : Good F (l ++ a :: (s ++ b :: r))) (k : 0 < a.z)
    (x : ok F a.up) (y : ∃ d, b = d.up ∧ ok F d) (m : ∀ c ∈ s, flex F c) :
    Meet F (l ++ a :: (s ++ b :: r)) (load l + a.z) := by
  obtain ⟨d,rfl,y⟩ := y
  simp only [good_cons,good_cat] at g
  have p := ((transfer g.2.1 x y g.2.2.2.1 g.2.2.1 m).post g.2.2.2.2).pre g.1
  simp only [List.cons_append,List.append_assoc] at p
  exact ⟨_,p.full,_,_,_,rfl,by omega,by simp [up]⟩
/-- Moving one unit to the right puts the pair in the second gap. -/
theorem meet_right (g : Good F (l ++ a :: (s ++ b :: r))) (h : load s = 0) (k : 0 < b.z)
    (x : ∃ d, a = d.up ∧ ok F d) (y : ok F b.up) (m : ∀ c ∈ s, flex F c) :
    Meet F (l ++ a :: (s ++ b :: r)) (load l + a.z) := by
  obtain ⟨d,rfl,x⟩ := x
  simp only [good_cons,good_cat] at g
  have p := ((transfer x g.2.1 g.2.2.2.1 y g.2.2.1 m).back.post g.2.2.2.2).pre g.1
  simp only [List.cons_append,List.append_assoc] at p
  exact ⟨_,p.full,l ++ d :: s,b.up,r,by simp,by simp [load,up,h],by simp [load,up,h]; omega⟩
/-- Regular rows have at most one constrained endpoint in any split. -/
theorem Regular.endpoint (h : Regular A (l ++ a :: (s ++ b :: r))) :
    a.free (one A) ∨ b.free (one A) := by
  by_cases f : Bond a
  · right
    apply nonbond
    intro t
    have u := h.1
    unfold Bond at f t
    rw [bonds_cat,bonds,if_pos f,bonds_cat,bonds,if_pos t] at u
    omega
  exact .inl (nonbond f A)
/-- Every consecutive pair can meet in a regular component. -/
theorem Regular.meet (h : Regular A w) (g : Good (one A) w) (p : 0 < k) (q : k < load w) :
    Meet (one A) w k := by
  rcases locate p q with t | ⟨l,a,s,b,r,rfl,rfl,e,n,f⟩
  · exact ⟨_,.stay g,t⟩
  have m : ∀ c ∈ s, flex (one A) c := fun c y => h.2 c (by simp [y])
  rcases h.endpoint with d | d
  · rcases h.2 b (by simp) with t | t
    · exact meet_right g n f (lender d e) t m
    exact meet_left g e (d _) t m
  · rcases h.2 a (by simp) with t | t
    · exact meet_left g e t (lender d f) m
    exact meet_right g n f t (d _) m

/-- In a jam the only obstruction to meeting is a block delimiter. -/
theorem Jam.meet (h : Jam A w) (g : Good (one A) w) (p : 0 < k) (q : k < load w)
    (t : ¬ Cut A w k) : Meet (one A) w k := by
  rcases locate p q with m | ⟨l,a,s,b,r,rfl,rfl,e,n,f⟩
  · exact ⟨_,.stay g,m⟩
  have x : ¬ Bond a := fun z => t ⟨_,_,_,rfl,h.2.1 a (by simp) z,.inr rfl⟩
  have y : ¬ Bond b := fun z =>
    t ⟨l ++ a :: s,b,r,by simp,h.2.1 b (by simp) z,.inl (by simp [load,n])⟩
  refine meet_left g e (nonbond x A _) (lender (nonbond y A) f) ?_
  intro c m
  apply Gap.free.flexible
  apply nonbond
  intro u
  have pos := (h.2.1 c (by simp [m]) u).2.1
  have := zero_slot n m
  omega

/-- Exact base-graph characterization of adjacent filler exchanges,
for arbitrary forbidden sets that omit zero. -/
theorem meet_iff (z : A 0) (g : Good (one A) w) (h : Linked none w)
    (p : 0 < k) (q : k < load w) : Meet (one A) w k ↔ ¬ Barrier A w k := by
  constructor
  · rintro ⟨v,s,i⟩ b
    exact (s.barrier b).2.outside i
  · intro b
    rcases alternative z g h with j | ⟨u,s,t⟩
    · exact j.meet g p q (fun c => b ⟨j,c⟩)
    · exact (t.meet s.ends.2 p (s.total ▸ q)).prepend s

end TwoRules
