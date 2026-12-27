import ForbiddenGaps.WalkFactors

/-!
# Moving a distinguished marker to the left end

Cross one letter at a time. When crossing a particle would expose a
prohibited gap, move the vacancies past an endpoint with a free outer
side. The induction keeps a separate trailing run of vacancies, whose
length may increase when the left endpoint has no incoming arc.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- On any arc, at least one exterior side has no incident arc in
the direction that could constrain the receiving gap. -/
theorem free_side {p q : P} (h : ¬ Three C) (c : C p q) :
    (∀ r, ¬ C r p) ∨ (∀ s, ¬ C q s) := by
  by_cases i : ∃ r, C r p
  · obtain ⟨r,f⟩ := i
    exact .inr (fun s g => h ⟨r,p,q,s,f,c,g⟩)
  · exact .inl (fun r f => i ⟨r,f⟩)

/-- Pass a marker to the left across an entire vacancy run. -/
theorem roll (ha : Legal C A a) (hb : Legal C A b) (k : Nat) :
    Path C A ((a ++ holes k) ++ x :: b) (a ++ x :: (holes k ++ b)) := by
  induction k generalizing b with
  | zero => simpa [holes] using Path.stay ((cut a b).mpr ⟨ha,hb⟩)
  | succ k ih =>
    have right : Legal C A (o :: b) := add_left 1 hb
    have s : Path C A ((a ++ holes (k+1)) ++ x :: b)
        ((a ++ holes k) ++ x :: o :: b) := by
      refine .edge ((cut _ _).mpr ⟨add_right _ ha,hb⟩)
        ((cut _ _).mpr ⟨add_right _ ha,right⟩) ?_
      exact exchange_iff.mpr ⟨a ++ holes k,b,o,x,by simp,
        by simp [holes,List.replicate_succ'],rfl⟩
    simpa [holes,List.replicate_succ'] using s.join (ih right)

/-- Swap one letter and a marker if the resulting two sides are legal.
For equal letters this is the constant path. -/
theorem pass {t : Letter P} (ha : Legal C A (a ++ [t])) (hb : Legal C A (t :: b)) :
    Path C A ((a ++ [t]) ++ x :: b) (a ++ x :: t :: b) := by
  have ok : Legal C A (a ++ x :: t :: b) := (cut _ _).mpr ⟨ha.left,hb⟩
  by_cases e : t = x
  · subst t
    simpa using Path.stay ok
  · exact .edge ((cut _ _).mpr ⟨ha,hb.tail⟩) ok
      (exchange_iff.mpr ⟨a,b,t,x,e,by simp,rfl⟩)

/-- A particle without incoming arcs can move after the entire vacancy run. -/
theorem rightward {p : P} (safe : ∀ r, ¬ C r p) (ha : Legal C A a) (k : Nat) :
    Path C A ((a ++ [atom p]) ++ holes k) ((a ++ holes k) ++ [atom p]) := by
  have ok (y : Word P) (e : ([atom p] ++ holes k).Perm y) :
      Legal C A (a ++ y ++ []) := by
    rw [List.append_nil]
    apply suffix_free ha
    intro r s m
    have eq : s = p := by simpa [holes] using e.mem_iff.mpr m
    exact eq.symm ▸ safe r
  simpa using reorder (a := a) (b := []) (v := [atom p] ++ holes k)
    (w := holes k ++ [atom p]) List.perm_append_comm ok

/-- A particle without outgoing arcs can move before the entire vacancy run. -/
theorem leftward {q : P} (safe : ∀ s, ¬ C q s) (hb : Legal C A b) (k : Nat) :
    Path C A (holes k ++ atom q :: b) (atom q :: (holes k ++ b)) := by
  have ok (y : Word P) (e : (holes k ++ [atom q]).Perm y) :
      Legal C A ([] ++ y ++ b) := by
    rw [List.nil_append]
    apply prefix_free hb
    intro r s m
    have eq : r = q := by simpa [holes] using e.mem_iff.mpr m
    exact eq.symm ▸ safe s
  simpa using reorder (a := []) (b := b) (v := holes k ++ [atom q])
    (w := [atom q] ++ holes k) List.perm_append_comm ok

/-- A new adjacent pair imposes only its contact condition. -/
theorem contact (z : Zero C A) (p q : P) (h : Legal C A (atom q :: b)) :
    Legal C A (atom p :: atom q :: b) := by
  refine (legal_cons _ _).mpr ⟨?_,h⟩
  intro r s _ c _
  exact z r s c

/-- At a constrained pair separated by a marker, transfer all vacancies
to a free exterior side and then pass the marker across the left particle. -/
theorem bypass {p q : P} (z : Zero C A) (h : ¬ Three C) (c : C p q)
    (ha : Legal C A (a ++ [atom p])) (hb : Legal C A (atom q :: b)) (k : Nat) :
    ∃ j v, Path C A ((a ++ [atom p]) ++ x :: (holes k ++ atom q :: b))
      ((a ++ holes j) ++ x :: v) := by
  rcases free_side h c with left | right
  · have shift := (roll ha hb k).back
    have move := (rightward left ha.left k).onLeft hb
    exact ⟨k,_,shift.join (move.join (pass move.ends.2.left (contact z p q hb)))⟩
  · have move := leftward right hb.tail k
    have path := (move.onRight ha).join (pass ha (contact z p q move.ends.2))
    exact ⟨0,_,by simpa [holes] using path⟩

/-- In every case the marker gets past the last letter of the prefix,
possibly leaving additional vacancies on its left. -/
theorem expose {t : Letter P} (z : Zero C A) (h : ¬ Three C)
    (ha : Legal C A (a ++ [t])) (hb : Legal C A b) :
    ∃ j v, Path C A ((a ++ [t]) ++ x :: b) ((a ++ holes j) ++ x :: v) := by
  by_cases link : ∃ p q, atom p = t ∧ C p q ∧ front b = some q
  · obtain ⟨p,q,rfl,c,f⟩ := link
    obtain ⟨v,e⟩ := (entry q (lead b) b).mpr ⟨f,rfl⟩
    generalize lead b = k at e
    have eq : holes k ++ atom q :: v = b := by simpa using e
    clear e
    subst b
    exact bypass z h c ha (Legal.right (a := holes k) (b := atom q :: v) hb) k
  · have ok : Legal C A (t :: b) := (legal_cons _ _).mpr
      ⟨fun p q e c f => False.elim (link ⟨p,q,e,c,f⟩),hb⟩
    exact ⟨0,t :: b,by simpa [holes] using pass ha ok⟩

/-- Induct on the prefix before the extra vacancy run. Its length
decreases even when the number of transferred vacancies is large. -/
theorem bring_aux (z : Zero C A) (h : ¬ Three C) (a : Word P) :
    ∀ (k : Nat) (b : Word P), Legal C A ((a ++ holes k) ++ x :: b) →
      ∃ v, Path C A ((a ++ holes k) ++ x :: b) (x :: v) := by
  induction a using from_right with
  | empty =>
    intro k b ok
    obtain ⟨_,hb⟩ := (cut _ _).mp ok
    exact ⟨_,roll empty_ok hb k⟩
  | snoc a t ih =>
    intro k b ok
    obtain ⟨ha,hb⟩ := (cut _ _).mp ok
    have move := roll ha.left hb k
    obtain ⟨j,u,m⟩ := expose z h ha.left (add_left k hb)
    obtain ⟨v,n⟩ := ih j u m.ends.2
    exact ⟨v,move.join (m.join n)⟩

/-- A legal word containing at least one marker reaches a word starting
with a marker. No restrictions on the other markers are needed. -/
theorem bring (z : Zero C A) (h : ¬ Three C) (ok : Legal C A w) (m : x ∈ w) :
    ∃ v, Path C A w (x :: v) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  simpa [holes] using bring_aux z h a 0 b (by simpa [holes] using ok)

end NeutralWalk
