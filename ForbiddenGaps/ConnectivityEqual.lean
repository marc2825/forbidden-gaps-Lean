import ForbiddenGaps.EqCount
import ForbiddenGaps.EqMinimum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Equal end letters in Paper I

Identify the executable Pascal recurrence with the library's binomial
coefficient. For the ternary variant the nontrapped set is inhabited,
and is an entire component whenever one of the regularity conditions holds.
-/
namespace PaperI
open EqualEnds
variable {k m p q e : ℕ} {A : ℕ → Prop}

/-- The Pascal recursion used by the binary proof is the usual binomial. -/
theorem choose_eq (n i : ℕ) : EqualEnds.choose n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [EqualEnds.choose,ih,ih,Nat.choose_succ_succ]

/-- A list of consecutive ranks visits each term of the finite sum once. -/
theorem sum_eq (f : ℕ → ℕ) (t : ℕ) :
    ((List.range t).map f).sum = ∑ i ∈ Finset.range t, f i := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- Proposition 6.2 with m particles, including the single-particle case,
in the finite-sum notation of the paper. -/
theorem proposition_6_2 (h : 2 ≤ k) (pos : 1 ≤ m) (q : ℕ) :
    ComponentCount k (m-1) q
      (∑ j ∈ Finset.range (min (m-1) (q/(k+1)) + 1), (m-1).choose j) ∧
      m-1+1 = m := by
  have t := binary_count h (m-1) q
  rw [sum_eq] at t
  rw [show EqualEnds.choose (m-1) = Nat.choose (m-1) from funext (choose_eq _)] at t
  exact ⟨t,by omega⟩

/-- Every positive marker count admits a nontrapped representative.
The representative is obtained by decoding the home row. -/
theorem nontrapped (z : A 0) (pos : 0 < e) (p q : ℕ) :
    ∃ w, Vertex A p q e w ∧ ¬ WordTrap A w := by
  obtain ⟨h,mob⟩ := home_ok z pos p q
  obtain ⟨_,s,_⟩ := mob
  refine ⟨_,realize h s.ends.1,?_⟩
  rw [trap_code,decode h.1]
  exact fun t => t.2 (home_ok z pos p q).2

/-- Proposition 6.6, first assertion as a nonempty component at fixed
content. Closure and connectivity hold on the original words. -/
theorem proposition_6_6 (z : A 0) (pos : 0 < e) (reg : 2 ≤ e ∨ A 1 ∨ p ≤ 2)
    (q : ℕ) :
    ∃ u, Vertex A p q e u ∧ ¬ WordTrap A u ∧
      ∀ v, Vertex A p q e v → (Reach A u v ↔ ¬ WordTrap A v) := by
  obtain ⟨u,g,ok⟩ := nontrapped z pos p q
  refine ⟨u,g,ok,?_⟩
  intro v hv
  exact ⟨fun path trap => ok (trap.closed path.back).2, mobile_words z reg g hv ok⟩

end PaperI
