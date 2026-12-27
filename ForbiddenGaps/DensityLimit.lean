import ForbiddenGaps.DensityBounds

/-!
# A criterion for arbitrary sequences of contents, Paper I, Corollary 4.1

A nonnegative fraction tends to zero if for every natural k it is
eventually at most 1/k (positive denominators are checked separately).
Both implications use explicit changes of scale, uniformly over the
content. There is no assumption that m converges or stays bounded.
-/
namespace Counting
variable {K : Set ℕ} {a b c V E k m : ℕ}

/-- Counting one size of subsets never exceeds the entire power set. -/
theorem choose_power (m a : ℕ) : m.choose a ≤ 2^m := by
  induction m generalizing a with
  | zero => cases a <;> simp
  | succ m ih =>
    cases a with
    | zero =>
      rw [Nat.choose_zero_right]
      exact Nat.pow_pos (by decide)
    | succ a =>
      rw [Nat.choose_succ_succ,Nat.pow_succ]
      have := ih a
      have := ih a.succ
      omega

/-- A sufficiently small outside fraction forces small high-gap density
relative to m. The scale depends only on k, even across changes of content. -/
theorem density_from_mass (p : Population K a b c V E)
    (small : (2^k*k^k+1)*E ≤ V) :
    k*(high K b).card ≤ (b+1)*(a+c) := by
  let m := a+c
  let r := (high K b).card
  have card : r ≤ b+1 := high_card K b
  have pos : 1 ≤ m := p.left.trans (Nat.le_add_right _ _)
  by_cases le : k ≤ m
  · rw [Nat.mul_comm k]; exact Nat.mul_le_mul card le
  by_contra e
  change ¬ k*r ≤ (b+1)*m at e
  have vpos := p.positive
  have kr : b+1 ≤ k*r := le_trans (Nat.le_mul_of_pos_right _ pos) (by omega)
  have rp : 0 < r := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at kr; omega
  have kp : 0 < k := by omega
  have pow : (b+1)^m ≤ k^k*r^m := by
    have g := Nat.pow_le_pow_left kr m
    rw [Nat.mul_pow] at g
    exact g.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right kp (by omega)))
  have bin : m.choose a ≤ 2^k :=
    (choose_power m a).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lo : V ≤ (2^k*k^k)*E := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r^m from Nat.pow_pos rp)
    calc
      _ ≤ m.choose a*(b+1)^m*E := (density_bounds p).2.2.1
      _ ≤ 2^k*(k^k*r^m)*E := Nat.mul_le_mul_right _ (Nat.mul_le_mul bin pow)
      _ = _ := by ring
  rw [Nat.add_mul,one_mul] at small
  have ez : E = 0 := by omega
  rw [ez,mul_zero] at lo
  omega

/-- Conversely, a uniformly small scaled density bounds the outside fraction.
For large m the global mass theorem provides the required estimate. -/
theorem mass_from_density (p : Population K a b c V E) (h0 : 0 ∉ K)
    (small : k^4*(high K b).card ≤ (b+1)*(a+c)) : k*E ≤ V := by
  let m := a+c
  let d := min a c
  let r := (high K b).card
  have pos : 1 ≤ m := p.left.trans (Nat.le_add_right _ _)
  by_cases le : k ≤ m
  · exact (Nat.mul_le_mul_right E le).trans (p.mass_le h0)
  have dm : d ≤ m := (min_le_left _ _).trans (Nat.le_add_right _ _)
  have mk : m ≤ k := by omega
  have coeff : k*d*m*r ≤ b+1 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = (k*d*m*m)*r := by ring
      _ ≤ (k*k*k*k)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left k (dm.trans mk)) mk) mk)
      _ = k^4*r := by ring
      _ ≤ (b+1)*m := small
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b+1 by omega)
  calc
    _ = k*((b+1)*E) := by ring
    _ ≤ k*(d*m*r*V) := Nat.mul_le_mul_left _ (density_bounds p).2.2.2
    _ = k*d*m*r*V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ coeff

/-- The reciprocal-integer definition of convergence to zero for fractions.
Scale zero imposes no restriction. -/
def Vanishes (x y : ℕ → ℕ) :=
  (∀ i, 0 < y i) ∧ ∀ k : ℕ, ∃ N : ℕ, ∀ i ≥ N, k*x i ≤ y i

/-- Paper I, Corollary 4.1, the equivalence E/V → 0 iff delta_b/m → 0 for
arbitrary sequences of actual contents with a and c positive. -/
theorem mass_criterion (h0 : 0 ∉ K) {A B C V E : ℕ → ℕ}
    (p : ∀ i, Population K (A i) (B i) (C i) (V i) (E i)) :
    Vanishes E V ↔ Vanishes (fun i => (high K (B i)).card)
      (fun i => (B i+1)*(A i+C i)) := by
  constructor
  · intro h
    refine ⟨fun i => Nat.mul_pos (Nat.succ_pos _) ((p i).left.trans (Nat.le_add_right _ _)),
      fun k => ?_⟩
    obtain ⟨N,g⟩ := h.2 (2^k*k^k+1)
    exact ⟨N,fun i le => density_from_mass (p i) (g i le)⟩
  · intro h
    refine ⟨fun i => (p i).positive,fun k => ?_⟩
    obtain ⟨N,g⟩ := h.2 (k^4)
    exact ⟨N,fun i le => mass_from_density (p i) h0 (g i le)⟩

end Counting
