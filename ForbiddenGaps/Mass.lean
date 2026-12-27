import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paper I, Theorem 1.5. This module checks the encoding and the numerical
aggregation, conditional on the combinatorial counts in the manuscript.
It does not identify the components of the word graph. -/
namespace Mass

/-- Positions indexed by i are the d rigid bonds. The bit selects a decrement. -/
def encode {d : ℕ} (z : Fin d → ℕ) (t : Fin d → Bool) : Fin d → ℕ :=
  fun i => if t i then z i - 1 else z i

/-- Selected gaps are precisely the forbidden output coordinates. -/
theorem recover {d : ℕ} {A : ℕ → Prop} {z : Fin d → ℕ} (t : Fin d → Bool)
    (h : ∀ i, A (z i) ∧ ¬ A (z i - 1)) (i : Fin d) :
    t i = true ↔ ¬ A (encode z t i) := by
  unfold encode
  cases t i <;> simp [(h i).1,(h i).2]

/-- The decremented coordinates recover both the gaps and the entire subset.
All other noninitial free coordinates are copied. The initial load is the
remaining mass, so it is unnecessary as input. -/
theorem injection {d : ℕ} {A : ℕ → Prop} {z w : Fin d → ℕ} {t u : Fin d → Bool}
    (hz : ∀ i, A (z i) ∧ ¬ A (z i - 1)) (hw : ∀ i, A (w i) ∧ ¬ A (w i - 1))
    (e : encode z t = encode w u) : z = w ∧ t = u := by
  have bits : t = u := by
    funext i
    have ht := recover t hz i
    rw [e, ← recover u hw i] at ht
    exact Bool.eq_iff_iff.mpr ht
  subst u
  refine ⟨?_, rfl⟩
  funext i
  have pos : ∀ j : ℕ, A j → ¬ A (j-1) → 0 < j := by
    intro j h hn
    cases j with
    | zero => exact False.elim (hn h)
    | succ => omega
  have p := pos _ (hz i).1 (hz i).2
  have q := pos _ (hw i).1 (hw i).2
  have r := congrFun e i
  simp only [encode] at r
  split at r <;> omega

/-- Every nontrivial binomial coefficient in row n is at least n. -/
theorem interior (n j : ℕ) (hj : 0 < j) (hn : j < n) : n ≤ n.choose j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases e : j = 1
    · simp [e]
    cases j with
    | zero => omega
    | succ j =>
      have h₁ := ih j (by omega) (by omega)
      have h₂ : 0 < n.choose (j+1) := Nat.choose_pos (by omega)
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one j]
      omega

/-- The numerical slack supplied by the binary subsets is sufficient. -/
theorem square (d : ℕ) (hd : 2 ≤ d) : d*d ≤ 2^d+1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases small : d < 4
    · have cases' : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases cases' with rfl|rfl|rfl <;> decide
    rw [pow_succ]
    have h := ih (by omega)
    nlinarith [Nat.mul_self_le_mul_self (show 4 ≤ d by omega)]

/-- Bound the deficit in the last skeleton multiplicity for every u ≥ d. -/
theorem deficit (d u : ℕ) (hd : 2 ≤ d) (hu : d ≤ u) :
    d*u ≤ 2^d + u.choose d := by
  induction u, hu using Nat.le_induction with
  | base => simpa using square d hd
  | succ u hu ih =>
    have step := interior u (d-1) (by omega) (by omega)
    have rec' : (u+1).choose d = u.choose (d-1) + u.choose d := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ d by omega)]
        using Nat.choose_succ_succ u (d-1)
    rw [rec',Nat.mul_succ]; omega

/-- Sum entries from 1 through n, inclusive. -/
def terms (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => terms v n + v (n+1)

def weighted (d u : ℕ) (W : ℕ → ℕ) (j : ℕ) := d.choose j * u.choose j * W j

/-- All terms strictly below d pay for their exceptional skeletons. -/
theorem middle {d u : ℕ} {E W : ℕ → ℕ} (hu : d ≤ u)
    (small : ∀ j, 1 ≤ j → j ≤ d → E j ≤ W j) (n : ℕ) (hn : n < d) :
    d*u*terms E n ≤ terms (weighted d u W) n := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,terms,Nat.mul_add]
    exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul
      (Nat.mul_le_mul (interior d _ (by omega) hn) (interior u (n+1) (by omega) (by omega)))
      (small _ (by omega) (by omega)))

/-- Theorem 1.5, counting implication. With d=min(a,c), u=max(a,c),
E_j exceptional counts, W_j per-skeleton counts, the inequalities
in the paper imply max(m,ac) E ≤ V, including the minority-one case. -/
theorem aggregate (d u : ℕ) (hd : 1 ≤ d) (hu : d ≤ u) (E W : ℕ → ℕ)
    (small : ∀ j, 1 ≤ j → j ≤ d → E j ≤ W j)
    (base : W 1 ≤ W 0) (inj : 2 ≤ d → 2^d * E d ≤ W 0) :
    max (d+u) (d*u) * terms E d ≤ W 0 + terms (weighted d u W) d := by
  by_cases one : d = 1
  · subst d
    have le := small 1 (by omega) (by omega)
    simp [terms,weighted]
    nlinarith [Nat.mul_le_mul_left u le]
  have h := small d hd le_rfl
  have h₁ := middle hu small (d-1) (by omega)
  have h₂ := Nat.mul_le_mul_right (E d) (deficit d u (by omega) hu)
  have h₃ := Nat.mul_le_mul_left (u.choose d) h
  have h₄ := inj (by omega)
  have eq : ∀ v, terms v d = terms v (d-1) + v d := by
    intro v; cases d with
    | zero => omega
    | succ => rfl
  have dm : d+u ≤ d*u := by have := Nat.mul_le_mul_right u (show 2 ≤ d by omega); omega
  rw [max_eq_right dm,eq E,eq (weighted d u W),Nat.mul_add]
  rw [Nat.add_mul] at h₂
  simp only [weighted,Nat.choose_self,one_mul] at *
  omega
end Mass
