import ForbiddenGaps.Components

/-!
# Reading the parameters of Paper I, Section 1.2

These statements unpack the classification into the indices used in the
paper. Entry 2k of the interleaved tuple is ℓ_(k+1) and entry 2k+1 is
t_(k+1). Exterior totals use the actual gap sums of the word.
-/
namespace Classification
open Words Words.Letter Gaps Slides Zero Reduction Compartments Packing

variable {K : Set ℕ} {w : Word} {f l : ℕ} {B : Set ℕ}

/-- The unique wall bond occurs at index a. The skeleton has a L's
followed by c R's and the parameter really is its entire high band. -/
theorem wall_coordinates (h : Wall K B w) :
    IsBond w (w.count L) ∧ 0 ∉ B ∧ B = bandOf K (gz w (w.count L)) ∧
      skeleton w = copies L (w.count L) ++ copies R (w.count R) := by
  obtain ⟨flat,i,b,nt,z,rfl⟩ := h
  have p := wall_pattern flat b
  have e : w.count L = i := by simpa using pattern_count p
  rw [e]
  refine ⟨b,z,rfl,?_⟩
  have len := length_skeleton w
  apply List.ext_getElem?
  intro j
  by_cases h : j < (skeleton w).length
  · have arg := p.2.2 (j+1) (by omega) h
    by_cases lt : j < i
    · rw [(true_iff w j).mp (arg.mpr (.inl lt)),List.getElem?_append_left
        (by simpa [copies] using lt : j < (copies L i).length)]
      simp [copies,lt]
    · have bit : bits w (j+1) = false := by
        cases bx : bits w (j+1) with
        | false => rfl
        | true => have := arg.mp bx; omega
      rw [(false_iff h).mp bit,List.getElem?_append_right
        (by simp [copies]; omega : (copies L i).length ≤ j)]
      simp [copies,show j-i < w.count R by omega]
  · rw [List.getElem?_eq_none (by omega : (skeleton w).length ≤ j),
      List.getElem?_eq_none (by simp [copies]; omega :
        (copies L i ++ copies R (w.count R)).length ≤ j)]

/-- A frame fixes both outside particle counts and the h ordered bonds. -/
theorem Frame.counts (a : Frame K w f l) :
    let d := key w f l
    1 ≤ d.h ∧ w.count L = f-1 + d.h ∧ w.count R = (skeleton w).length-l-1 + d.h ∧
      l-f = 2*(d.h-1) := by
  have cnt := pattern_count a.pattern
  have eq := length_skeleton w
  have pos := (bond_iff.mpr a.start.1).1
  have lt := (bond_iff.mpr a.finish.1).2.1
  have le := a.order
  have span := a.span
  simp only [key] at span ⊢
  omega

/-- Every interleaved even entry is a positive isolated allowed gap,
at exactly the LR position specified by the paper. -/
theorem Frame.isolated (a : Frame K w f l) (k : ℕ) (hk : k < (key w f l).h) :
    let z := (key w f l).middle (2*k)
    IsBond w (f+2*k) ∧ z = gz w (f+2*k) ∧ 0 < z ∧ z ∉ K ∧ z-1 ∈ K ∧ z+1 ∈ K := by
  have span := a.span
  have hi : 2*k ≤ l-f := by omega
  obtain ⟨pos,⟨ti,_⟩|⟨_,odd⟩⟩ := a.middle (f+2*k) (by omega) (by omega)
  · simp only [key,if_pos hi]
    exact ⟨ti.1,trivial,pos,ti.2.1,ti.2.2.1.resolve_left (by omega),ti.2.2.2⟩
  · omega

/-- Every interleaved odd entry is a positive separator at an RL position. -/
theorem Frame.separators (a : Frame K w f l) (k : ℕ) (hk : k+1 < (key w f l).h) :
    let z := (key w f l).middle (2*k+1)
    Down w (f+(2*k+1)) ∧ z = gz w (f+(2*k+1)) ∧ 0 < z := by
  have span := a.span
  have hi : 2*k+1 ≤ l-f := by omega
  obtain ⟨pos,⟨_,even⟩|⟨di,_⟩⟩ := a.middle (f+(2*k+1)) (by omega) (by omega)
  · omega
  · simp only [key,if_pos hi]
    exact ⟨di,trivial,pos⟩

/-- The last field is the load after the final tight gap. The first
field r is the prefix load strictly before the first tight gap. -/
theorem Frame.exterior (a : Frame K w f l) :
    (key w f l).r = ∑ i ∈ Finset.range f, gz w i ∧
    (key w f l).s = ∑ i ∈ Finset.Ico (l+1) ((skeleton w).length+1), gz w i := by
  refine ⟨rfl,?_⟩
  have lt := (bond_iff.mpr a.finish.1).2.1
  have eq := Finset.sum_range_add_sum_Ico (gz w) (Nat.succ_le_succ lt.le)
  change w.count o - pre w (l+1) = _
  rw [← pre_length,pre,pre,← eq]
  exact Nat.add_sub_cancel_left _ _

end Classification
