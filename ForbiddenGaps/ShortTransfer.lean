import ForbiddenGaps.Obstruction

/-!
# Quantitative local transfers for Paper II, Lemma 3.1

A packet of t vacancies changes each separating prefix by t. At distance
at most two this costs at most 2t slides. The source may be a free slot
or a low LR bond, provided the entire gap can decrease to zero.
-/
namespace ShortTransfer
open Words Words.Letter Gaps Slides Zero PrefixDistance Compartments Reduction
open Transport Classification

variable {K : Set ℕ} {w : Word} {i j t : ℕ}

/-- The number of affected prefixes up to n is the distance between
the two indices after truncation at n. -/
theorem shifted_cost (w : Word) (i j t n : ℕ) :
    Loads.cost (profile w) (shifted w i j t) n =
      (min n (max i j) - min n (min i j)) * t := by
  induction n with
  | zero => simp [Loads.cost]
  | succ n ih =>
    rw [Loads.cost,ih]
    by_cases h : min i j ≤ n ∧ n < max i j
    · rw [show min (n+1) (max i j) - min (n+1) (min i j) =
          (min n (max i j) - min n (min i j))+1 by omega,Nat.succ_mul]
      congr 1
      unfold shifted
      split_ifs <;> omega
    · rw [show min (n+1) (max i j) - min (n+1) (min i j) =
          min n (max i j) - min n (min i j) by omega]
      have e : shifted w i j t (n+1) = profile w (n+1) := by
        unfold shifted; split_ifs <;> omega
      simp [e]

/-- A rendered transfer has exactly the expected optimal length.
No unlabeled matching formula is used. -/
theorem packet_cost (hi : i ≤ (skeleton w).length) (hj : j ≤ (skeleton w).length)
    (supply : t ≤ gz w i) :
    discrepancy w (target w i j t) = (max i j - min i j) * t := by
  have aux (n : ℕ) (le : n ≤ (skeleton w).length) :
      Loads.cost (profile w) (profile (target w i j t)) n =
        Loads.cost (profile w) (shifted w i j t) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Loads.cost,Loads.cost,ih (by omega),target,
        read_prefix _ (o_not_mem_skeleton w) _ (by simp [shifted,profile,pre])
          (by intro r _; rw [load_shift supply]; omega) _ (by omega)]
  rw [discrepancy,aux _ le_rfl,shifted_cost,min_eq_right (by omega : max i j ≤ (skeleton w).length),
     min_eq_right (by omega : min i j ≤ (skeleton w).length)]

/-- An individual gap cannot exceed the total vacancy count. -/
theorem gap_bound (hi : i ≤ (skeleton w).length) : gz w i ≤ w.count o := by
  rw [← pre_length,pre,← Finset.sum_range_add_sum_Ico (gz w) (Nat.succ_le_succ hi),
    Finset.sum_range_succ]
  omega

/-- Empty a slot into a free index at distance at most two, provided that
the source can be lowered to zero without leaving its band. -/
theorem empty (hw : Admissible K w) (hi : i ≤ (skeleton w).length)
    (hj : j ≤ (skeleton w).length) (ne : i ≠ j) (free : ¬ IsBond w j)
    (lo : IsBond w i → SameBand K (gz w i) 0)
    (same : Terminal.Same (IsTight K w) i j)
    (dist : max i j - min i j ≤ 2) :
    ∃ v n, Steps (SlideEdge K) w v n ∧ n ≤ 2 * w.count o ∧ gz v i = 0 := by
  let v := target w i j (gz w i)
  have src : gz v i = 0 := by
    unfold v; rw [gap_target hi hj le_rfl]; simp [moved,Ne.symm ne]
  have band : Bands (SlideClasses.rules K w) w v := by
    apply SlideClasses.bands_iff.mpr
    intro k b
    by_cases e : i = k
    · subst k; rw [src]; exact lo b
    have f : j ≠ k := fun eq => free (eq ▸ b)
    unfold v
    rw [gap_target hi hj le_rfl]
    simpa [moved,e,f] using SameBand.refl (gz_not_mem hw b)
  rw [← SlideClasses.tight_eq] at same
  have path := SlideClasses.lift
    (packet_of_bands (SlideClasses.legal_iff.mpr hw) hi hj same le_rfl band)
  exact ⟨v,_,path,by rw [packet_cost hi hj le_rfl]; exact Nat.mul_le_mul dist (gap_bound hi),src⟩

/-- The slot immediately before an LR bond is free. -/
theorem before (h : IsBond w i) : ¬ IsBond w (i-1) := by
  have a := (bond_iff.mpr h).2.2.1
  have pos := (bond_iff.mpr h).1
  intro b
  have c := (bond_iff.mpr b).2.2.2
  rw [Nat.sub_add_cancel pos,a] at c
  contradiction

/-- The slot immediately after an LR bond is free. -/
theorem after (h : IsBond w i) : ¬ IsBond w (i+1) := by
  have a := (bond_iff.mpr h).2.2.2
  intro b
  have c := (bond_iff.mpr b).2.2.1
  rw [a] at c
  contradiction

/-- A low bond can be exposed by transferring its gap one slot to the left. -/
theorem low_gap (hw : Admissible K w) (lo : Low K w i) :
    ∃ v n, Steps (SlideEdge K) w v n ∧ n ≤ 2 * w.count o ∧ gz v i = 0 := by
  by_cases z : gz w i = 0
  · exact ⟨w,0,.nil _,by omega,z⟩
  obtain ⟨b,l⟩ := lo
  obtain ⟨pos,lt,_⟩ := bond_iff.mpr b
  refine empty hw lt.le (j := i-1) (by omega) (by omega) (before b)
    (fun _ => l) ?_ (by omega)
  intro k lb ub tk
  have e : k = i ∨ k = i-1 := by omega
  rcases e with rfl|rfl
  · exact z (pinned tk.2 l)
  · exact before b tk.1

/-- If any other free index is in a descent's compartment, one is
available at distance at most two. -/
theorem nearby (d : Down w i) (hj : j ≤ (skeleton w).length) (ne : j ≠ i)
    (fj : ¬ IsBond w j) (same : Terminal.Same (IsTight K w) i j) :
    ∃ k, k ≤ (skeleton w).length ∧ i ≠ k ∧ ¬ IsBond w k ∧
      Terminal.Same (IsTight K w) i k ∧ max i k - min i k ≤ 2 := by
  obtain ⟨pos,lt,_⟩ := down_iff.mpr d
  have inside (k : ℕ) (a : min i j ≤ k) (b : k ≤ max i j) :
      Terminal.Same (IsTight K w) i k :=
    fun r hr lr => same r (by omega) (by omega)
  rcases lt_or_gt_of_ne ne with left|right
  · by_cases h : IsBond w (i-1)
    · have notj : j ≠ i-1 := by intro e; subst j; contradiction
      have f := before h
      rw [show i-1-1 = i-2 by omega] at f
      exact ⟨i-2,by omega,by omega,f,inside _ (by omega) (by omega),by omega⟩
    · exact ⟨i-1,by omega,by omega,h,inside _ (by omega) (by omega),by omega⟩
  · by_cases h : IsBond w (i+1)
    · have notj : j ≠ i+1 := by intro e; subst j; contradiction
      exact ⟨i+2,by omega,by omega,after h,inside _ (by omega) (by omega),by omega⟩
    · exact ⟨i+1,by omega,by omega,h,inside _ (by omega) (by omega),by omega⟩

end ShortTransfer
