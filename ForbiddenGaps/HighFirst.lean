import ForbiddenGaps.SlotBounds
import ForbiddenGaps.TotalPopulation

/-!
# The first LR gap of an exceptional skeleton (Paper I, Corollary 4.1)
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Reduction Finset
variable {K : Set ℕ} {a b c j n E : ℕ} {w : Word} {z : List ℕ}

/-- Allowed gaps through budget b outside the band containing zero.
The paper's delta_b is the cardinality divided by b+1. -/
noncomputable def high (K : Set ℕ) (b : ℕ) : Finset ℕ := by
  classical
  exact (range (b+1)).filter fun i => i ∉ K ∧ ¬ SameBand K i 0

/-- Read membership using the high-band criterion. -/
theorem mem_high {i : ℕ} : i ∈ high K b ↔ i ≤ b ∧ i ∉ K ∧ ¬ SameBand K i 0 := by
  classical
  simp [high,Nat.lt_succ_iff]

/-- The numerator of the high-gap density cannot exceed the denominator. -/
theorem high_card (K : Set ℕ) (b : ℕ) : (high K b).card ≤ b+1 := by
  rw [← card_range (b+1)]
  exact card_le_card fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_high.mp h).1)

/-- Each exceptional layer has a high gap at its first LR position. -/
theorem high_first (h : Exceptional K a b c j w) :
    Restricted (a+c) b (a-j+1) (high K b) (gaps w) := by
  have p := (outside_chain h.1).2
  have fit := (outside_chain h.1).1
  rw [h.2] at p fit
  have bond : IsBond w (a-j+1) := by
    rw [pattern_bonds p (Nat.succ_pos _)]
    exact ⟨le_rfl,p.1,by omega⟩
  have ad := h.1.1.2
  have upper := ShortTransfer.gap_bound (w := w) (bond_iff.mpr bond).2.1.le
  rw [h.1.1.1.2.1] at upper
  have stop := (blocked_iff ad).mpr h.1.cases
  exact ⟨h.1.1.1.parts,mem_high.mpr ⟨upper,gz_not_mem ad bond,
    fun low => stop.2.2 _ ⟨bond,low⟩⟩⟩

/-- Inject each exceptional layer into its set of high-first gap vectors. -/
theorem layer_upper (ha : 1 ≤ a) (hc : 1 ≤ c) (cnt : Sized (Exceptional K a b c j) n) :
    n ≤ amount (a+c) b (high K b) := by
  have e := cnt.image gaps (by
    intro u v x y g
    have z := decode_coords u
    rw [exceptional_skeleton x y,g,decode_coords] at z
    exact z.symm)
  have k := restricted_size (m := a+c) (i := a-j+1) (S := high K b)
    (by omega) (by omega) (fun _ x => (mem_high.mp x).1)
  apply e.mono k
  rintro z ⟨w,h,rfl⟩
  exact high_first h

/-- On a sorted skeleton a high gap suffices, even if it is isolated.
The word is terminal with no bond in the zero band. -/
theorem sorted_outside (ha : 1 ≤ a) (hc : 1 ≤ c)
    (r : Restricted (a+c) b a (high K b) z) :
    Outside K a b c (build a c 1 z) := by
  let w := build a c 1 z
  have fit : Fits a c 1 := ⟨le_rfl,ha,hc⟩
  have pat : Pattern w a a := by
    have p := build_chain fit r.1.1
    unfold Chain at p
    rwa [show a-1+1 = a by omega,show a+1-1 = a by omega] at p
  have only (i) : IsBond w i ↔ i = a := by rw [pattern_bonds pat ha]; omega
  have no (i) : ¬ Down w i := by rw [pattern_descents pat ha (by omega)]; omega
  have e : gz w a = entry z a := by
    rw [gz,show gaps w = z from (build_coords r.1.1 1).2]; rfl
  have good := (mem_high.mp r.2).2
  rw [← e] at good
  have ad : Admissible K w := legal fun i h => by rw [(only i).mp h]; exact good.1
  have stop : Blocked K w := by
    refine ⟨fun i h => (no i h).elim,⟨a,(only a).mpr rfl⟩,?_⟩
    rintro i ⟨bond,lo⟩
    rw [(only i).mp bond] at lo
    exact good.2 lo
  exact ⟨⟨build_content fit r.1,ad⟩,fun h => h.2 ((blocked_iff ad).mp stop)⟩

/-- The full high-gap simplex on the sorted skeleton contributes to E. -/
theorem outside_lower (ha : 1 ≤ a) (hc : 1 ≤ c) (cnt : Sized (Outside K a b c) E) :
    amount (a+c) b (high K b) ≤ E := by
  have k := restricted_size (m := a+c) (i := a) (S := high K b)
    (by omega) (by omega) (fun _ x => (mem_high.mp x).1)
  have e := k.image (build a c 1) (by
    intro x y hx hy eq
    have g := congrArg gaps eq
    rwa [(build_coords hx.1.1 1).2,(build_coords hy.1.1 1).2] at g)
  apply e.mono cnt
  rintro _ ⟨z,r,rfl⟩
  exact sorted_outside ha hc r

/-- Summing the d individual upper bounds controls the entire outside count. -/
theorem outside_upper (ha : 1 ≤ a) (hc : 1 ≤ c) (cnt : Sized (Outside K a b c) E) :
    E ≤ min a c * amount (a+c) b (high K b) := by
  obtain ⟨f,hf⟩ := exceptional_sizes K a b c
  rw [cnt.unique (outside_size hf)]
  suffices aux : ∀ k, Mass.terms f k ≤ k*amount (a+c) b (high K b) from aux _
  intro k
  induction k with
  | zero => simp [Mass.terms]
  | succ k ih =>
    rw [Mass.terms,Nat.succ_mul]
    exact Nat.add_le_add ih (layer_upper ha hc (hf _))

end Counting
