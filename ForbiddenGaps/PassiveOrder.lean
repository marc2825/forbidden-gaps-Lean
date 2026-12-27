import ForbiddenGaps.PhaseReverse

/-!
# After the vacancy phase all R and vacancy labels are correctly interleaved
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

variable {r : ℕ → ℕ → Prop}

/-- If every non-vacancy in a suffix comes after a fixed label, local
ordering at vacancies suffices to bound the entire suffix. -/
theorem extend_vacancies (tr : ∀ a b d, r a b → r b d → r a d)
    (q : Quiet c r o (y::xs)) (h : r x y)
    (non : ∀ z ∈ xs, c z ≠ o → r x z) : ∀ z ∈ xs, r x z := by
  induction xs generalizing y with
  | nil => simp
  | cons z zs ih =>
    have a : r x z := by
      by_cases k : c z = o
      · exact tr _ _ _ h (q [] _ _ _ rfl (.inr k))
      · exact non _ (by simp) k
    exact List.forall_mem_cons.mpr ⟨a,ih q.tail a (fun u m => non u (by simp [m]))⟩

/-- A guarded R comes before all later vacancies in target order once
there is no adjacent inversion involving a vacancy. -/
theorem passive_forward (tr : ∀ a b d, r a b → r b d → r a d)
    (s : Within c r xs) (q : Quiet c r o xs) (g : Guard c r xs) :
    xs.Pairwise (fun x y => c x = R → c y = o → r x y) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp s
    refine List.pairwise_cons.mpr ⟨?_,ih b q.tail g.2⟩
    intro y m hx hy
    rcases g.1 hx with k|k
    · exact k y m hy
    have non : ∀ z ∈ xs, c z ≠ o → r x z := by
      intro z hz ne
      cases f : c z with
      | L => exact k z hz f
      | R => exact a z hz (hx.trans f.symm)
      | o => contradiction
    cases xs with
    | nil => contradiction
    | cons z zs =>
      have h : r x z := by
        by_cases e : c z = o
        · exact q [] x z zs rfl (.inr e)
        · exact non z (by simp) e
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      · exact extend_vacancies tr q.tail h (fun u j => non u (by simp [j])) y m

/-- Combine the two mixed comparisons with order among equal letters. -/
theorem merge_passive (s : Stable c xs)
    (a : xs.Pairwise (fun x y => c x = R → c y = o → x ≤ y))
    (b : xs.Pairwise (fun x y => c y = R → c x = o → y ≥ x)) :
    xs.Pairwise (fun x y => c x ≠ L → c y ≠ L → x ≤ y) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨s,t⟩ := List.pairwise_cons.mp s
    obtain ⟨a,d⟩ := List.pairwise_cons.mp a
    obtain ⟨b,e⟩ := List.pairwise_cons.mp b
    refine List.pairwise_cons.mpr ⟨?_,ih t d e⟩
    intro y m hx hy
    by_cases eq : c x = c y
    · exact s y m eq
    cases u : c x <;> cases v : c y <;> simp_all

/-- The first two phases sort all pairs not involving L, in both directions. -/
theorem passive (s : Stable c xs) (a : Quiet c (· ≤ ·) R xs)
    (p : Phase c o xs ys n) (b : Quiet c (· ≤ ·) o ys) :
    ys.Pairwise (fun x y => c x ≠ L → c y ≠ L → x ≤ y) := by
  have t := (p.data s).2.1
  have tr : ∀ x y z : ℕ, x ≥ y → y ≥ z → x ≥ z := fun _ _ _ f g => g.trans f
  have le : ∀ x y z : ℕ, x ≤ y → y ≤ z → x ≤ z := fun _ _ _ f g => f.trans g
  have f := guard_of_quiet le s a
  have g := guard_of_quiet tr (rev_within s) (rev_quiet a)
  have left := passive_forward le t b (p.guard f)
  have right := passive_forward tr (rev_within t) (rev_quiet b) (p.back g)
  rw [List.pairwise_reverse] at right
  exact merge_passive t left right

end Passage
