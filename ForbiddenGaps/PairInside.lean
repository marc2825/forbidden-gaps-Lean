import ForbiddenGaps.PairRegular

/-!
# Consecutive fillers and their gap coordinates

The index k denotes the cut after the kth filler. For an interior
index, the two fillers are in the same slot or in successive nonempty
slots separated by zero or more empty gaps.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- One slot holds both fillers adjacent to the index k. -/
def Inside (w : Row) (k : Nat) :=
  ∃ l a r, w = l ++ a :: r ∧ load l < k ∧ k < load l + a.z
/-- The two fillers can be made adjacent in the base graph. -/
def Meet (F : Rules) (w : Row) (k : Nat) :=
  ∃ v, Route F w v ∧ Inside v k
/-- Prepend a path to a meeting. -/
theorem Meet.prepend (m : Meet F u k) (p : Route F w u) : Meet F w k := by
  obtain ⟨v,q,h⟩ := m
  exact ⟨v,p.join q,h⟩
/-- A split between complete slots is never inside a slot. -/
theorem not_inside (l r : Row) : ¬ Inside (l ++ r) (load l) := by
  rintro ⟨s,a,t,e,p,q⟩
  rcases List.append_eq_append_iff.mp e with ⟨u,rfl,_⟩ | ⟨u,rfl,h⟩
  · simp only [load_cat] at p; omega
  · cases u with
    | nil => simp at p
    | cons b u =>
      simp at h
      simp [load,h.1] at q
      omega
/-- No hard-slot delimiter is strictly inside a gap. -/
theorem Cut.outside (t : Cut A w k) : ¬ Inside w k := by
  obtain ⟨l,a,r,rfl,_,e⟩ := t
  rcases e with rfl | rfl
  · exact not_inside _ _
  · simpa [load] using not_inside (l ++ [a]) r
/-- Find the first nonempty slot. -/
theorem first_load (p : 0 < load w) : ∃ s a t, w = s ++ a :: t ∧ load s = 0 ∧ 0 < a.z := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : a.z = 0
    · simp [load,h] at p
      obtain ⟨l,b,r,rfl,g,t⟩ := ih p
      exact ⟨a :: l,b,r,rfl,by simp [load,h,g],t⟩
    exact ⟨[],a,w,rfl,rfl,Nat.pos_of_ne_zero h⟩
/-- Locate any consecutive pair by order among the fillers. -/
theorem locate (p : 0 < k) (q : k < load w) :
    Inside w k ∨ ∃ l a s b r, w = l ++ a :: (s ++ b :: r) ∧
      k = load l + a.z ∧ 0 < a.z ∧ load s = 0 ∧ 0 < b.z := by
  induction w generalizing k with
  | nil => simp [load] at q
  | cons a w ih =>
    rw [load] at q
    by_cases g : k < a.z
    · exact .inl ⟨[],a,w,rfl,p,by simpa [load]⟩
    by_cases t : k = a.z
    · obtain ⟨s,b,r,rfl,e,u⟩ := first_load (w := w) (by omega)
      exact .inr ⟨[],a,s,b,r,rfl,by simpa [load],by omega,e,u⟩
    rcases ih (k := k-a.z) (by omega) (by omega) with
      ⟨l,b,r,rfl,h,d⟩ | ⟨l,b,s,c,r,rfl,h,m,d,u⟩
    · exact .inl ⟨a :: l,b,r,rfl,by rw [load]; omega,by rw [load]; omega⟩
    exact .inr ⟨a :: l,b,s,c,r,rfl,by rw [load]; omega,m,d,u⟩

/-- In a zero-load fragment every gap is empty. -/
theorem zero_slot (h : load w = 0) (m : a ∈ w) : a.z = 0 := by
  obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
  simp [load] at h
  exact h.2.1

end TwoRules
