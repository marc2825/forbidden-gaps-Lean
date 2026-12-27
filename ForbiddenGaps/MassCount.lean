import ForbiddenGaps.Mass
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Paper I, Theorem 1.5: the cardinality step `2^d E_d ≤ W_0`

Section 4.1, case d ≥ 2. Decrease each chosen bond gap by one and transfer the
released vacancies to the initial gap. Recover the choice by testing the d bond
positions only. Free positions, including the initial gap, need not be allowed.

The existing module `ForbiddenGaps.Mass` proves the recovery (`Mass.injection`) and the
numerical aggregation (`Mass.aggregate`) with `2^d E_d ≤ W_0` as a *hypothesis*. Here we
derive that hypothesis from finite sets:

* gap vectors are functions `Fin (m+1) → ℕ`, and `W_0` is the number of those with sum
  `b`, i.e. the cardinality of `Finset.Nat.antidiagonalTuple (m+1) b`;
  `card_antidiagonalTuple` shows `W_0 = C(b+m, m)` as in the paper;
* the `d` bonds are arbitrary distinct positions `τ k ≠ 0` (in a jam they are the
  `p + 2k + 1 for zero-based k and p initial particles`); a word counted by `E_d` is represented by its gap vector, and the only
  property used is `z(τ k) ∈ A` and `z(τ k) - 1 ∉ A` (`ℓ ∈ Iso(A)` with `ℓ ≥ 1`);
* `release τ z S` is the operation of the paper; it preserves the sum (`sum_release`) and
  is injective on pairs (`release_injOn`), hence `card_bound : 2^d |E| ≤ W_0`;
* `aggregate_card` is `Mass.aggregate` with the hypothesis `inj` replaced by this
  derivation. In the paper this application requires d ≥ 2. For d = 1 use
  Mass.aggregate directly, since the top exceptional class may include walls.

What remains informal for Theorem 1.5 is the identification of `E_j`, `W_j`, `F_j` with
numbers of words in the components given by Theorem 1.1, and the sharpness example.
-/

namespace MassCount

open Finset

variable {m d b : ℕ}

/-- The paper's operation: decrease the gap at each selected bond `τ k` (`k ∈ S`) by one
and add the `|S|` released vacancies to `z_0`. -/
def release (τ : Fin d → Fin (m + 1)) (z : Fin (m + 1) → ℕ) (S : Finset (Fin d)) :
    Fin (m + 1) → ℕ :=
  fun i => if i = 0 then z i + S.card else if i ∈ S.image τ then z i - 1 else z i

/-- An allowed gap at the start of a band: `ℓ ∈ A` and `ℓ - 1 ∉ A` (which forces `ℓ ≥ 1`). -/
theorem pos_of_iso {A : ℕ → Prop} {l : ℕ} (h : A l ∧ ¬ A (l - 1)) : 1 ≤ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact absurd h.1 h.2
  · exact hl

/-- **Sum preservation.** If every selected gap is at least one, `release` preserves the
total number of vacancies. -/
theorem sum_release (τ : Fin d → Fin (m + 1)) (hτ : Function.Injective τ)
    (h0 : ∀ k, τ k ≠ 0) (z : Fin (m + 1) → ℕ) (S : Finset (Fin d))
    (hz : ∀ k ∈ S, 1 ≤ z (τ k)) : ∑ i, release τ z S i = ∑ i, z i := by
  have hcard : (S.image τ).card = S.card := Finset.card_image_of_injective S hτ
  have h0T : (0 : Fin (m + 1)) ∉ S.image τ := by
    rw [Finset.mem_image]
    rintro ⟨k, -, e⟩
    exact h0 k e
  have pt : ∀ i, release τ z S i + (if i ∈ S.image τ then 1 else 0) =
      z i + (if i = 0 then S.card else 0) := by
    intro i
    unfold release
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, if_neg h0T, if_pos rfl, Nat.add_zero]
    · by_cases hiT : i ∈ S.image τ
      · have : 1 ≤ z i := by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiT
          exact hz k hk
        rw [if_neg hi, if_pos hiT, if_pos hiT, if_neg hi]
        omega
      · rw [if_neg hi, if_neg hiT, if_neg hiT, if_neg hi]
  have hsum := Finset.sum_congr rfl
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (m + 1)))) => pt i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, if_true, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hcard] at hsum
  omega

/-- **Injectivity.** On pairs (gap vector with allowed gaps starting bands at all `τ k`, subset),
`release` is injective: the subset is read off as the positions `τ k` whose new gap is not
allowed, and then the gap vector is recovered. -/
theorem release_injOn (A : ℕ → Prop) (τ : Fin d → Fin (m + 1)) (hτ : Function.Injective τ)
    (h0 : ∀ k, τ k ≠ 0) (E : Finset (Fin (m + 1) → ℕ))
    (hE : ∀ z ∈ E, ∀ k, A (z (τ k)) ∧ ¬ A (z (τ k) - 1)) :
    Set.InjOn (fun p : (Fin (m + 1) → ℕ) × Finset (Fin d) => release τ p.1 p.2)
      ↑(E ×ˢ (Finset.univ : Finset (Fin d)).powerset) := by
  rintro ⟨z, S⟩ hzS ⟨z', S'⟩ hzS' e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hzS hzS'
  have e' : release τ z S = release τ z' S' := e
  have hmem : ∀ (S : Finset (Fin d)) k, τ k ∈ S.image τ ↔ k ∈ S := by
    intro S k
    rw [Finset.mem_image]
    exact ⟨fun ⟨j, hj, ej⟩ => hτ ej ▸ hj, fun hk => ⟨k, hk, rfl⟩⟩
  -- `k ∈ S` iff the new gap at `τ k` is not allowed.
  have bit : ∀ (z : Fin (m + 1) → ℕ) (S : Finset (Fin d)), z ∈ E → ∀ k,
      (k ∈ S ↔ ¬ A (release τ z S (τ k))) := by
    intro z S hz k
    have hk' := hE z hz k
    unfold release
    rw [if_neg (h0 k)]
    by_cases hk : k ∈ S
    · rw [if_pos ((hmem S k).mpr hk)]
      exact ⟨fun _ => hk'.2, fun _ => hk⟩
    · rw [if_neg (fun h => hk ((hmem S k).mp h))]
      exact ⟨fun h => absurd h hk, fun h => absurd hk'.1 h⟩
  have hS : S = S' := by
    ext k
    rw [bit z S hzS.1 k, bit z' S' hzS'.1 k, e']
  subst hS
  refine Prod.ext ?_ rfl
  funext i
  have ei := congrFun e' i
  unfold release at ei
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi] at ei
    exact Nat.add_right_cancel ei
  · rw [if_neg hi, if_neg hi] at ei
    by_cases hiT : i ∈ S.image τ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hiT
      have p1 := pos_of_iso (hE z hzS.1 k)
      have p2 := pos_of_iso (hE z' hzS'.1 k)
      rw [if_pos hiT, if_pos hiT] at ei
      show z (τ k) = z' (τ k)
      omega
    · rw [if_neg hiT, if_neg hiT] at ei
      exact ei

/-- **The cardinality step of Theorem 1.5:** `2^d E_d ≤ W_0`, where `E` is any finite set of
gap vectors with sum `b` whose `d` bond gaps (at distinct positions `τ k ≠ 0`) are allowed
but their predecessors are forbidden, and `W_0` is the number of vectors in `ℕ^{m+1}` with sum `b`. -/
theorem card_bound (A : ℕ → Prop) (τ : Fin d → Fin (m + 1)) (hτ : Function.Injective τ)
    (h0 : ∀ k, τ k ≠ 0) (E : Finset (Fin (m + 1) → ℕ))
    (hE : ∀ z ∈ E, (∑ i, z i = b) ∧ ∀ k, A (z (τ k)) ∧ ¬ A (z (τ k) - 1)) :
    2 ^ d * E.card ≤ (Finset.Nat.antidiagonalTuple (m + 1) b).card := by
  have hprod : (E ×ˢ (Finset.univ : Finset (Fin d)).powerset).card = E.card * 2 ^ d := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  rw [Nat.mul_comm, ← hprod]
  refine Finset.card_le_card_of_injOn
    (fun p : (Fin (m + 1) → ℕ) × Finset (Fin d) => release τ p.1 p.2) ?_
    (release_injOn A τ hτ h0 E (fun z hz => (hE z hz).2))
  rintro ⟨z, S⟩ hzS
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hzS
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple]
  rw [sum_release τ hτ h0 z S (fun k _ => pos_of_iso ((hE z hzS.1).2 k))]
  exact (hE z hzS.1).1

/-- Stars and bars: `W_0 = C(b+m, m)`, the number of vectors in `ℕ^{m+1}` with sum `b`
(Paper I, Section 4.1, `W_0 = binom(b+m, m)`). -/
theorem card_antidiagonalTuple (m b : ℕ) :
    (Finset.Nat.antidiagonalTuple (m + 1) b).card = (b + m).choose m := by
  have e : {P : Fin (m + 1) → ℕ // P ∈ Finset.Nat.antidiagonalTuple (m + 1) b} ≃
      Sym (Fin (m + 1)) b :=
    (Equiv.subtypeEquivRight (fun P => Finset.Nat.mem_antidiagonalTuple)).trans
      (Sym.equivNatSumOfFintype (Fin (m + 1)) b).symm
  rw [← Fintype.card_coe, Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin,
    show m + 1 + b - 1 = b + m by omega, Nat.choose_symm_add]

/-- **Theorem 1.5, counting implication without the hypothesis `inj`.** This is
`Mass.aggregate` in which `2^d E_d ≤ W_0` is *derived* (`card_bound`) from a finite set of
gap vectors representing the words counted by `E_d`, with `W_0 = C(b+m, m)`. -/
theorem aggregate_card (dd u mm bb : ℕ) (hd : 1 ≤ dd) (hu : dd ≤ u) (E W : ℕ → ℕ)
    (small : ∀ j, 1 ≤ j → j ≤ dd → E j ≤ W j) (base : W 1 ≤ W 0)
    (hW0 : W 0 = (bb + mm).choose mm)
    (A : ℕ → Prop) (τ : Fin dd → Fin (mm + 1)) (hτ : Function.Injective τ)
    (h0 : ∀ k, τ k ≠ 0) (Ed : Finset (Fin (mm + 1) → ℕ)) (hEd : E dd = Ed.card)
    (hE : ∀ z ∈ Ed, (∑ i, z i = bb) ∧ ∀ k, A (z (τ k)) ∧ ¬ A (z (τ k) - 1)) :
    max (dd + u) (dd * u) * Mass.terms E dd ≤ W 0 + Mass.terms (Mass.weighted dd u W) dd :=
  Mass.aggregate dd u hd hu E W small base (fun _ => by
    rw [hEd, hW0, ← card_antidiagonalTuple]
    exact card_bound A τ hτ h0 Ed hE)

end MassCount
