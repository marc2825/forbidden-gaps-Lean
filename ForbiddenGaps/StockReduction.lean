import ForbiddenGaps.StockLegs
import ForbiddenGaps.FewVacancies

/-!
# The outstanding inputs for Paper II, Theorem 4.7
-/
namespace Stocks
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Gaps Classification

/-- The inventory thresholds in Lemma 4.4. -/
def Supply (p : ℕ) (w : Word) :=
  2*p+25 ≤ w.count L ∧ 6*p+4 ≤ w.count o ∧ 2*p+25 ≤ w.count R

/-- The path assertion of Lemma 4.4, with an explicit linear constant.
The inventory calculation itself is the unconditional theorem counts. -/
def Access (K : Set ℕ) (p E : ℕ) := ∀ {u : Word}, Main K u → Supply p u →
  ∃ x, Budget K u (wrap p x) (E*u.length)

/-- The bounded-particle case still needed from the parking argument.
Small vacancy counts are handled separately without this hypothesis. -/
def Minority (K : Set ℕ) (p A : ℕ) := ∀ {u v : Word}, Main K u → Main K v →
  u.Perm v → (u.count L < 2*p+25 ∨ u.count R < 2*p+25) →
  distance (edges K) u v ≤ distance Swap u v + A*u.length

variable {A E C : ℕ}

/-- Paired end access can increase the ambient middle distance by no
more than the two access budgets together. -/
theorem middle_distance (q : u.Perm v) (x : Budget K u (wrap p a) i)
    (y : Budget K v (wrap p b) j) :
    a.Perm b ∧ distance Swap a b ≤ distance Swap u v + i + j := by
  have eq : a.Perm b := cancel ((x.perm.symm.trans q).trans y.perm)
  have t := triangle x.perm.symm (q.trans y.perm)
  have d := triangle q y.perm
  have e := isometry (F p) (sigma (F p)) eq
  change distance Swap (wrap p a) (wrap p b) = _ at e
  rw [e] at t
  have l := x.symm.lower
  have r := y.lower
  exact ⟨eq,by omega⟩

/-- The supplied case follows from end access and two projection
estimates, at an explicit cost of (4E + 4 + 3C) times the length. -/
theorem supplied (h0 : 0 ∉ K) (ends : Access K p E) (r : Leg K p C R)
    (z : Leg K p C o) (hu : Main K u) (hv : Main K v) (q : u.Perm v) (s : Supply p u) :
    distance (edges K) u v ≤ distance Swap u v + (4*E + 4 + 3*C)*u.length := by
  obtain ⟨a,x⟩ := ends hu s
  have g : Supply p v := by
    unfold Supply
    rw [← q.count_eq,← q.count_eq,← q.count_eq]
    exact s
  obtain ⟨b,y⟩ := ends hv g
  rw [← q.length_eq] at y
  obtain ⟨perm,t⟩ := middle_distance q x y
  have d := three_legs h0 r z perm (x.good hu.1) (y.good hv.1)
  rw [← x.perm.length_eq] at d
  have m := ((x.join d).join y.symm).bound
  have sz : a.count o ≤ u.length := by
    rw [x.perm.length_eq]
    have le := List.count_le_length (a := o) (l := a)
    simp only [wrap,List.length_append]
    omega
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4 E,Nat.mul_assoc 3 C]
  omega

/-- Explicit common constant for the four cases in the reduction. -/
def constant (p A E C : ℕ) := A + 42*(6*p+4) + (4*E+4+3*C)

/-- Conditional reduction of Theorem 4.7. The assumptions are named
separately and remain open. The small-vacancy branch uses no such input. -/
theorem reduction (h0 : 0 ∉ K) (small : Minority K p A) (ends : Access K p E)
    (r : Leg K p C R) (z : Leg K p C o) (hu : Main K u) (hv : Main K v) (q : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v + constant p A E C * u.length := by
  unfold constant
  rw [Nat.add_mul,Nat.add_mul A]
  by_cases holes : u.count o ≤ 6*p+4
  · have h := Few.bounded_vacancies h0 hu hv q holes
    omega
  by_cases few : u.count L < 2*p+25 ∨ u.count R < 2*p+25
  · have h := small hu hv q few
    omega
  have s : Supply p u := by unfold Supply; omega
  have h := supplied h0 ends r z hu hv q s
  omega

/-- Uniform quantifier order for Theorem 4.7. All input constants must
work uniformly in the additional allowed gaps. The resulting constant
is chosen before K, content, length and endpoints. -/
theorem uniform_reduction (p : ℕ) (hp : 2 ≤ p)
    (inputs : ∃ A E C : ℕ, ∀ K : Set ℕ, 2 ≤ p → 0 ∉ K → p ∉ K → p+1 ∉ K →
      Minority K p A ∧ Access K p E ∧ Leg K p C R ∧ Leg K p C o) :
    ∃ c : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + c*u.length := by
  obtain ⟨A,E,C,h⟩ := inputs
  refine ⟨constant p A E C,?_⟩
  intro K h0 g f u v hu hv q
  obtain ⟨small,ends,r,z⟩ := h K hp h0 g f
  exact reduction h0 small ends r z hu hv q

end Stocks
