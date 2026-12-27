import ForbiddenGaps.PairOrder

/-!
# Counting one color in each chamber

Cuts are indexed by numbers of fillers. Repeated cuts represent empty
chambers and impose no additional condition. The exterior endpoints
are always included.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {α : Type} {X Y Z : List α} {C : Nat → Prop} {xs ys ts ls rs : List Bool}


/-- A chamber boundary can be either end of the list or a specified cut. -/
def Stop (C : Nat → Prop) (n k : Nat) := k = 0 ∨ k = n ∨ C k
/-- Count the second filler in positions i+1 through j. -/
def tally (xs : List Bool) (i j : Nat) := ((xs.take j).drop i).count true
/-- Equality of the second-color counts between consecutive distinct
stops. Empty chambers always have count zero. -/
def Chambers (C : Nat → Prop) (xs ys : List Bool) :=
  ∀ i j, i < j → j ≤ xs.length → Stop C xs.length i → Stop C xs.length j →
    (∀ k, i < k → k < j → ¬ C k) → tally xs i j = tally ys i j

/-- Every positive index has a closest earlier stop. -/
theorem previous (C : Nat → Prop) (n : Nat) (p : 0 < j) :
    ∃ i, i < j ∧ Stop C n i ∧ ∀ k, i < k → k < j → ¬ C k := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    by_cases e : Stop C n j
    · exact ⟨j,by omega,e,by intros; omega⟩
    have t : 0 < j := Nat.pos_of_ne_zero fun h => e (.inl h)
    obtain ⟨i,a,b,f⟩ := ih t
    refine ⟨i,by omega,b,?_⟩
    intro k u v d
    by_cases r : k = j
    · exact e (.inr (.inr (r ▸ d)))
    exact f k u (by omega) d

/-- Prefix counts add across a chamber. -/
theorem count_split (xs : List Bool) (h : i ≤ j) :
    (xs.take i).count true + tally xs i j = (xs.take j).count true := by
  have t := congrArg (List.count true) (List.take_append_drop i (xs.take j))
  simpa only [List.count_append,List.take_take,Nat.min_eq_left h] using t
/-- Consecutive chamber counts determine cumulative counts at all stops. -/
theorem Chambers.prefix_eq (h : Chambers C xs ys) (b : j ≤ xs.length) (e : Stop C xs.length j) :
    (xs.take j).count true = (ys.take j).count true := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases t : j = 0
    · simp [t]
    obtain ⟨i,a,c,m⟩ := previous C xs.length (Nat.pos_of_ne_zero t)
    rw [← count_split xs (Nat.le_of_lt a),← count_split ys (Nat.le_of_lt a),ih i a (by omega) c,h i j a b c e m]

/-- On a two-letter alphabet the two counts sum to the length. -/
theorem both_counts (xs : List Bool) : xs.count false + xs.count true = xs.length := by
  induction xs with
  | nil => rfl
  | cons x s ih => cases x <;> simp <;> omega
/-- With equal length a single color count determines the multiset. -/
theorem perm_of_true (l : xs.length = ys.length) (t : xs.count true = ys.count true) :
    xs.Perm ys := by
  apply List.perm_iff_count.mpr
  rintro (_|_)
  · have := both_counts xs
    have := both_counts ys
    omega
  exact t

/-- Any permitted reordering preserves all chamber counts. -/
theorem Reorder.chambers (h : Reorder C xs ys) : Chambers C xs ys := by
  have f (k : Nat) (e : Stop C xs.length k) :
      (xs.take k).count true = (ys.take k).count true := by
    rcases e with rfl | rfl | t
    · rfl
    · rw [List.take_length,h.perm.length_eq,List.take_length]
      exact h.perm.count_eq true
    · exact (h.at_cut t).count_eq _
  intro i j p _ a b _
  have u := count_split xs (Nat.le_of_lt p)
  rw [f i a,f j b] at u
  have v := count_split ys (Nat.le_of_lt p)
  omega

/-- For two colors the chamber test is sufficient as well. -/
theorem Chambers.reorder (h : Chambers C xs ys) (p : xs.Perm ys) : Reorder C xs ys := by
  apply reorder_of_cuts p
  intro k t
  by_cases b : k ≤ xs.length
  · exact perm_of_true (by simp [p.length_eq]) (h.prefix_eq b (.inr (.inr t)))
  rw [List.take_of_length_le (by omega : xs.length ≤ k),
    List.take_of_length_le (by have := p.length_eq; omega : ys.length ≤ k)]
  exact p

end TwoRules
