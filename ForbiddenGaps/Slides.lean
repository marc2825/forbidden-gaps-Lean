import ForbiddenGaps.Zero
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Invariants of admissible slides: Paper I, Proposition 2.2 ("only if")

Paper I, Proposition 2.2: "`w'` can be reached from `w` by admissible slides if and only if
`w` and `w'` have the same skeleton, the same band at every bond, and the same sum of gaps
over every compartment." The proof of necessity: "A slide changes two adjacent gaps by one
in opposite directions. No bond can change bands, and neither affected index can be tight.
Thus both belong to one compartment, whose total load is preserved."

We formalize the necessity direction in the model of the introduction
(`P = {L, R}`, `C = {(L, R)}`, `A = ℕ \ K`). See ForbiddenGaps.SlideClasses
for the full criterion and isometry and ForbiddenGaps.Species for the
general model with arbitrary species and constrained pairs. Conventions:

* `gz w i` is `z_i` (`0` beyond the last index `m`), and `pre w t = z_0 + ⋯ + z_{t-1}`.
* `IsBond w i`: `x_i x_{i+1} = L R` (paper indices, `1 ≤ i ≤ m - 1`).
* `SameBand K a b`: every integer between `a` and `b` is allowed; for allowed `a, b` this
  says that `a` and `b` lie in the same band of `A`.
* `IsTight K w i`: a bond whose band is the singleton `{z_i}`.
* A compartment `[p, q]` starts at `0` or right after a tight bond and ends at `m` or
  right before a tight bond; `sum_Ico_slideReach` proves the invariance of `∑_{p ≤ i ≤ q} z_i`
  for every such interval (in particular for every compartment).

With `0 ∈ K` all edges are slides (`ForbiddenGaps.Zero`), which gives the "only if"
direction of Paper I, Proposition 6.1 (`zero_invariants`).
-/

namespace Slides

open Words Words.Letter Gaps Zero

/-- The gap `z_i` of `w` (zero beyond the last index). -/
def gz (w : Word) (i : ℕ) : ℕ := ((gaps w)[i]?).getD 0

/-- The prefix sum `z_0 + ⋯ + z_{t-1}`. -/
def pre (w : Word) (t : ℕ) : ℕ := ∑ i ∈ Finset.range t, gz w i

/-- Index `i` (paper convention, `1 ≤ i ≤ m-1`) is a bond: `x_i x_{i+1} = L R`. -/
def IsBond (w : Word) (i : ℕ) : Prop :=
  ∃ j, i = j + 1 ∧ (skeleton w)[j]? = some L ∧ (skeleton w)[j+1]? = some R

/-- `a` and `b` lie in one band of `A = ℕ \ K`: all integers between them are allowed. -/
def SameBand (K : Set ℕ) (a b : ℕ) : Prop := ∀ k, min a b ≤ k → k ≤ max a b → k ∉ K

/-- A tight bond: a bond whose band is `{z_i}`. -/
def IsTight (K : Set ℕ) (w : Word) (i : ℕ) : Prop :=
  IsBond w i ∧ gz w i ∉ K ∧ (gz w i = 0 ∨ gz w i - 1 ∈ K) ∧ gz w i + 1 ∈ K

/-- `g` is obtained from `f` by moving one unit from index `j` to index `j + 1`. -/
def Transfer (f g : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ i, f i + (if i = j + 1 then 1 else 0) = g i + (if i = j then 1 else 0)

variable {K : Set ℕ} {u v w w' w'' : Word}

/-! ## Gaps before and after a slide -/

/-- Increasing `z_0` by one, read entrywise. -/
theorem getElem?_bump (z : List ℕ) (hz : z ≠ []) (i : ℕ) :
    ((bump z)[i]?).getD 0 = (z[i]?).getD 0 + if i = 0 then 1 else 0 := by
  cases z with
  | nil => exact absurd rfl hz
  | cons a z => cases i <;> simp [bump]

/-- Appending a vacancy does not change the number of gaps. -/
theorem length_gaps_append_o (u : Word) : (gaps (u ++ [o])).length = (gaps u).length := by
  rw [length_gaps, length_gaps, skeleton_append]
  simp

/-- Appending a vacancy increases the last gap `z_m` by one. -/
theorem getElem?_gaps_append_o (u : Word) (i : ℕ) :
    ((gaps (u ++ [o]))[i]?).getD 0 =
      ((gaps u)[i]?).getD 0 + if i = (skeleton u).length then 1 else 0 := by
  induction u generalizing i with
  | nil => cases i <;> simp [bump]
  | cons a u ih =>
    cases a
    · cases i with
      | zero => simp
      | succ i => simpa using ih i
    · simp only [List.cons_append, gaps_o, skeleton_o]
      rw [getElem?_bump _ (gaps_ne_nil _), getElem?_bump _ (gaps_ne_nil _), ih]
      omega
    · cases i with
      | zero => simp
      | succ i => simpa using ih i

/-- **A slide in coordinates.** Moving a vacancy from just before the particle `x_{j+1}` to
just after it moves one unit from gap `j` to gap `j + 1`, where `j` is the number of
particles of `u`. -/
theorem transfer_slide (u v : Word) (p : Letter) (hp : p ≠ o) :
    Transfer (gz (u ++ o :: p :: v)) (gz (u ++ p :: o :: v)) (skeleton u).length := by
  intro i
  have e1 : gaps (u ++ o :: p :: v) = gaps (u ++ [o]) ++ gaps v := by
    rw [show u ++ o :: p :: v = (u ++ [o]) ++ p :: v by simp, gaps_append_particle _ _ _ hp]
  have e2 : gaps (u ++ p :: o :: v) = gaps u ++ bump (gaps v) := by
    rw [gaps_append_particle _ _ _ hp, gaps_o]
  have hn : (gaps u).length = (skeleton u).length + 1 := length_gaps u
  have hn' := length_gaps_append_o u
  simp only [gz, e1, e2]
  by_cases hi : i < (gaps u).length
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hi,
      getElem?_gaps_append_o]
    have : i ≠ (skeleton u).length + 1 := by omega
    simp [this]
  · push_neg at hi
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right hi,
      getElem?_bump _ (gaps_ne_nil v), hn', hn]
    have : i ≠ (skeleton u).length := by omega
    by_cases h' : i = (skeleton u).length + 1
    · subst h'; simp
    · have : i - ((skeleton u).length + 1) ≠ 0 := by omega
      simp [*]

/-- Every slide is a unit transfer between two adjacent gaps, in one of the two directions. -/
theorem transfer_of_slide (h : Slide w w') :
    ∃ j, Transfer (gz w) (gz w') j ∨ Transfer (gz w') (gz w) j := by
  obtain ⟨u, v, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨_, Or.inl (transfer_slide u v p hp)⟩
  · exact ⟨_, Or.inr (transfer_slide u v p hp)⟩

/-! ## Consequences of a transfer -/

section Transfer

variable {f g : ℕ → ℕ} {j : ℕ}

/-- Under a unit transfer every gap changes by at most one. -/
theorem Transfer.close (h : Transfer f g j) (i : ℕ) : f i ≤ g i + 1 ∧ g i ≤ f i + 1 := by
  have := h i
  split_ifs at this <;> omega

/-- Under a unit transfer from `j` to `j + 1` every other gap is unchanged. -/
theorem Transfer.eq_of_ne (h : Transfer f g j) {i : ℕ} (h1 : i ≠ j) (h2 : i ≠ j + 1) :
    f i = g i := by
  have := h i
  simp [h1, h2] at this
  exact this

/-- Under a unit transfer from `j` to `j + 1` the gap `z_j` loses one. -/
theorem Transfer.at_left (h : Transfer f g j) : f j = g j + 1 := by
  have := h j
  simpa using this

/-- Under a unit transfer from `j` to `j + 1` the gap `z_{j+1}` gains one. -/
theorem Transfer.at_right (h : Transfer f g j) : g (j + 1) = f (j + 1) + 1 := by
  have := h (j + 1)
  simp at this
  omega

/-- A transfer from `j` to `j + 1` changes no prefix sum except `z_0 + ⋯ + z_j`. -/
theorem Transfer.sum_range (h : Transfer f g j) {t : ℕ} (ht : t ≠ j + 1) :
    ∑ i ∈ Finset.range t, f i = ∑ i ∈ Finset.range t, g i := by
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.range t) => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq'] at hs
  simp only [Finset.mem_range] at hs
  split_ifs at hs <;> omega

end Transfer

/-! ## Bonds, bands and tight bonds -/

/-- In an admissible word every bond has an allowed gap. -/
theorem gz_not_mem (hw : Admissible K w) {i : ℕ} (hi : IsBond w i) : gz w i ∉ K := by
  obtain ⟨j, rfl, h1, h2⟩ := hi
  have := (admissible_iff_bonds K w).mp hw j h1 h2
  simpa [gz] using this

/-- An allowed value lies in its own band. -/
theorem SameBand.refl {a : ℕ} (ha : a ∉ K) : SameBand K a a := by
  intro k h1 h2
  have : k = a := by simp at h1 h2; omega
  rwa [this]

/-- Lying in the same band of `A` is transitive. -/
theorem SameBand.trans {a b c : ℕ} (h1 : SameBand K a b) (h2 : SameBand K b c) :
    SameBand K a c := by
  intro k hk1 hk2
  by_cases hb : min a b ≤ k ∧ k ≤ max a b
  · exact h1 k hb.1 hb.2
  · apply h2 k <;> simp only [min_le_iff, le_max_iff] at hk1 hk2 hb ⊢ <;> omega

/-- Two allowed values that differ by at most one lie in the same band. -/
theorem SameBand.of_close {a b : ℕ} (ha : a ∉ K) (hb : b ∉ K) (h : a ≤ b + 1 ∧ b ≤ a + 1) :
    SameBand K a b := by
  intro k h1 h2
  have : k = a ∨ k = b := by simp only [min_le_iff, le_max_iff] at h1 h2; omega
  rcases this with rfl | rfl <;> assumption

/-- The gap of a tight bond cannot change in an admissible slide. -/
theorem tight_fixed (hw' : Admissible K w') (hs : skeleton w = skeleton w') {j τ : ℕ}
    (ht : IsTight K w τ) (h : Transfer (gz w) (gz w') j ∨ Transfer (gz w') (gz w) j) :
    τ ≠ j ∧ τ ≠ j + 1 := by
  obtain ⟨hb, -, hlow, hhigh⟩ := ht
  have hb' : IsBond w' τ := by
    obtain ⟨i, e, h1, h2⟩ := hb
    exact ⟨i, e, hs ▸ h1, hs ▸ h2⟩
  have hn := gz_not_mem hw' hb'
  rcases h with h | h
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      have := h.at_left
      rcases hlow with h0 | h0
      · omega
      · exact hn (by rwa [show gz w' τ = gz w τ - 1 by omega])
    · subst e
      exact hn (by rw [h.at_right]; exact hhigh)
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      exact hn (by rw [h.at_left]; exact hhigh)
    · subst e
      have := h.at_right
      rcases hlow with h0 | h0
      · omega
      · exact hn (by rwa [show gz w' (j + 1) = gz w (j + 1) - 1 by omega])

/-! ## One admissible slide -/

/-- **One admissible slide** keeps the skeleton, keeps every bond in its band, and keeps
every tight gap and the prefix sum before every tight bond. -/
theorem slide_step (hw : Admissible K w) (hw' : Admissible K w') (h : Slide w w') :
    skeleton w = skeleton w' ∧ (∀ i, IsBond w i → SameBand K (gz w i) (gz w' i)) ∧
      (∀ τ, IsTight K w τ → gz w' τ = gz w τ ∧ pre w' τ = pre w τ) := by
  have hs := skeleton_slide h
  obtain ⟨j, hj⟩ := transfer_of_slide h
  refine ⟨hs, fun i hi => ?_, fun τ ht => ?_⟩
  · have hi' : IsBond w' i := by
      obtain ⟨k, e, h1, h2⟩ := hi
      exact ⟨k, e, hs ▸ h1, hs ▸ h2⟩
    refine SameBand.of_close (gz_not_mem hw hi) (gz_not_mem hw' hi') ?_
    rcases hj with hj | hj
    · exact hj.close i
    · exact (hj.close i).symm
  · obtain ⟨h1, h2⟩ := tight_fixed hw' hs ht hj
    rcases hj with hj | hj
    · exact ⟨(hj.eq_of_ne h1 h2).symm, (hj.sum_range (by omega)).symm⟩
    · exact ⟨hj.eq_of_ne h1 h2, hj.sum_range (by omega)⟩

/-- Bonds only depend on the skeleton. -/
theorem isBond_of_skeleton (hs : skeleton w = skeleton w') {i : ℕ} (h : IsBond w i) :
    IsBond w' i := by
  obtain ⟨k, e, h1, h2⟩ := h
  exact ⟨k, e, hs ▸ h1, hs ▸ h2⟩

/-- Tightness only depends on the skeleton and the gap. -/
theorem isTight_of_eq (hs : skeleton w = skeleton w') {τ : ℕ} (he : gz w' τ = gz w τ)
    (h : IsTight K w τ) : IsTight K w' τ := by
  obtain ⟨hb, h1, h2, h3⟩ := h
  exact ⟨isBond_of_skeleton hs hb, he ▸ h1, he ▸ h2, he ▸ h3⟩

/-! ## Paths of admissible slides -/

/-- **Invariants along a path of admissible slides** (from an admissible word). -/
theorem slideReach_invariants (hw : Admissible K w) (h : SlideReach K w w') :
    skeleton w = skeleton w' ∧ (∀ i, IsBond w i → SameBand K (gz w i) (gz w' i)) ∧
      (∀ τ, IsTight K w τ → gz w' τ = gz w τ ∧ pre w' τ = pre w τ) ∧
      w.count o = w'.count o := by
  induction h with
  | refl =>
    exact ⟨rfl, fun i hi => SameBand.refl (gz_not_mem hw hi), fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | tail _ e ih =>
    obtain ⟨hs, hband, htight, hcount⟩ := ih
    obtain ⟨he1, he2, hsl⟩ := e
    obtain ⟨hs', hband', htight'⟩ := slide_step he1 he2 hsl
    refine ⟨hs.trans hs', fun i hi => (hband i hi).trans (hband' i
      (isBond_of_skeleton hs hi)), fun τ ht => ?_, ?_⟩
    · obtain ⟨g1, p1⟩ := htight τ ht
      obtain ⟨g2, p2⟩ := htight' τ (isTight_of_eq hs g1 ht)
      exact ⟨g2.trans g1, p2.trans p1⟩
    · rw [hcount]
      exact (swap_iff.mpr (Or.inl hsl)).count_eq o

/-- Both ends of a path of admissible slides have the same tight bonds, hence the same
compartments (Paper I, Proposition 2.2: "matching bands fix the tight gaps and hence the
compartments"). -/
theorem tight_iff_slideReach (hw : Admissible K w) (h : SlideReach K w w') (τ : ℕ) :
    IsTight K w τ ↔ IsTight K w' τ := by
  constructor
  · intro ht
    obtain ⟨hs, -, htight, -⟩ := slideReach_invariants hw h
    exact isTight_of_eq hs (htight τ ht).1 ht
  · intro ht
    obtain ⟨hs, -, htight, -⟩ := slideReach_invariants (h.admissible hw) h.symm
    exact isTight_of_eq hs (htight τ ht).1 ht

/-- The total `z_0 + ⋯ + z_m` is the number of vacancies. -/
theorem pre_length (w : Word) : pre w ((skeleton w).length + 1) = w.count o := by
  rw [← sum_gaps, pre, ← length_gaps]
  unfold gz
  generalize gaps w = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ih,
      List.sum_cons]
    omega

/-- **Paper I, Proposition 2.2, necessity** (model of the introduction). If `w'` is reached
from the admissible word `w` by admissible slides, then `w` and `w'` have the same skeleton,
the same band at every bond, and the same sum of gaps `∑_{p ≤ i ≤ q} z_i` over every interval
`[p, q]` that begins at `0` or just after a tight bond and ends at `m` or just before a tight
bond (in particular over every compartment). -/
theorem sum_Ico_slideReach (hw : Admissible K w) (h : SlideReach K w w') :
    skeleton w = skeleton w' ∧ (∀ i, IsBond w i → SameBand K (gz w i) (gz w' i)) ∧
      ∀ p q, (p = 0 ∨ ∃ τ, p = τ + 1 ∧ IsTight K w τ) →
        (q = (skeleton w).length ∨ IsTight K w (q + 1)) →
        ∑ i ∈ Finset.Ico p (q + 1), gz w i = ∑ i ∈ Finset.Ico p (q + 1), gz w' i := by
  obtain ⟨hs, hband, htight, hcount⟩ := slideReach_invariants hw h
  refine ⟨hs, hband, fun p q hp hq => ?_⟩
  by_cases hpq : p ≤ q + 1
  · have hpre_p : pre w p = pre w' p := by
      rcases hp with rfl | ⟨τ, rfl, ht⟩
      · simp [pre]
      · obtain ⟨g1, p1⟩ := htight τ ht
        simp only [pre, Finset.sum_range_succ] at p1 ⊢
        rw [← p1, ← g1]
    have hpre_q : pre w (q + 1) = pre w' (q + 1) := by
      rcases hq with rfl | ht
      · rw [pre_length, hs, pre_length, hcount]
      · exact (htight _ ht).2.symm
    have e1 := Finset.sum_range_add_sum_Ico (gz w) hpq
    have e2 := Finset.sum_range_add_sum_Ico (gz w') hpq
    simp only [pre] at hpre_p hpre_q
    omega
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]

/-- **Paper I, Proposition 6.1, "only if"**. If `0 ∈ K`, two admissible words in the same
component of `G_K` have the same skeleton, the same band at every bond, and the same sum of
gaps over every compartment. -/
theorem zero_invariants (h0 : 0 ∈ K) (hw : Admissible K w) (h : Reach (Admissible K) w w') :
    skeleton w = skeleton w' ∧ (∀ i, IsBond w i → SameBand K (gz w i) (gz w' i)) ∧
      ∀ p q, (p = 0 ∨ ∃ τ, p = τ + 1 ∧ IsTight K w τ) →
        (q = (skeleton w).length ∨ IsTight K w (q + 1)) →
        ∑ i ∈ Finset.Ico p (q + 1), gz w i = ∑ i ∈ Finset.Ico p (q + 1), gz w' i :=
  sum_Ico_slideReach hw ((reach_iff_slideReach h0).mp h)

/-- If `0 ∈ K`, two admissible words in the same component of `G_K` have the same tight
bonds, hence the same compartments (used implicitly in Paper I, Proposition 6.1). -/
theorem zero_tight_iff (h0 : 0 ∈ K) (hw : Admissible K w) (h : Reach (Admissible K) w w')
    (τ : ℕ) : IsTight K w τ ↔ IsTight K w' τ :=
  tight_iff_slideReach hw ((reach_iff_slideReach h0).mp h) τ

end Slides
