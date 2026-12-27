import ForbiddenGaps.Species

/-!
# Moving vacancies across an arbitrary compartment

A packet of t vacancies moves from slot i to slot j. Its profile differs from
the initial one by t exactly at the separating prefixes. We allow either
order of the two slots, and can take t equal to the whole source load.
-/
namespace Transport
open Words Words.Letter Gaps Slides PrefixDistance Compartments

variable {J : Rules} {u v : Word} {i j k t : ℕ}

/-- A cumulative transfer, with no assumption about the order of i and j. -/
def shifted (u : Word) (i j t : ℕ) : Loads.Profile :=
  fun r => profile u r - (if i < r then (t : ℤ) else 0) + (if j < r then (t : ℤ) else 0)

/-- Net change of the individual gaps, in nonnegative coordinates. -/
def moved (u : Word) (i j t k : ℕ) :=
  gz u k - (if i = k then t else 0) + (if j = k then t else 0)

/-- Taking first differences of the shifted profile changes just the source
and destination gap. The supply condition prevents truncated subtraction. -/
theorem load_shift (supply : t ≤ gz u i) (j k : ℕ) :
    Loads.load (shifted u i j t) k = (moved u i j t k : ℤ) := by
  have a := load_profile u k
  unfold Loads.load at a ⊢
  unfold shifted moved
  by_cases h : i = k
  · subst k; split_ifs <;> omega
  · split_ifs <;> omega

/-- Rendering a nonnegative profile starting at zero returns exactly the
specified prefixes, including the total at m+1. -/
theorem read_prefix (s : Word) (hs : o ∉ s) (x : Loads.Profile)
    (hz : x 0 = 0) (nn : ∀ k, k ≤ s.length → 0 ≤ Loads.load x k)
    (r : ℕ) (hr : r ≤ s.length+1) : profile (render s x 0) r = x r := by
  induction r with
  | zero => simp [profile,pre,hz]
  | succ r ih =>
    have a := load_profile (render s x 0) r
    rw [gap_render _ hs _ _ _ (by omega),zero_add,Int.toNat_of_nonneg (nn r (by omega))] at a
    have := ih (by omega)
    unfold Loads.load at a
    omega

/-- The shifted word uses the same particles in the same order. -/
def target (u : Word) (i j t : ℕ) := render (skeleton u) (shifted u i j t) 0

/-- Its gaps are exactly the desired ones, including the zero extension. -/
theorem gap_target (hi : i ≤ (skeleton u).length) (hj : j ≤ (skeleton u).length)
    (supply : t ≤ gz u i) (k : ℕ) :
    gz (target u i j t) k = moved u i j t k := by
  unfold target
  by_cases hk : k ≤ (skeleton u).length
  · rw [gap_render _ (o_not_mem_skeleton u) _ _ _ hk,zero_add,load_shift supply,
      Int.toNat_natCast]
  · rw [gap_tail (by rw [skeleton_render _ (o_not_mem_skeleton u)]; omega)]
    simp [moved,show i ≠ k by omega,show j ≠ k by omega,gap_tail (lt_of_not_ge hk)]

/-- A prefix not separating the source and destination is unchanged. -/
theorem pre_target (supply : t ≤ gz u i) (hr : k ≤ (skeleton u).length+1)
    (same : i < k ↔ j < k) : pre u k = pre (target u i j t) k := by
  have e := read_prefix (skeleton u) (o_not_mem_skeleton u) (shifted u i j t)
    (by simp [shifted,profile,pre]) (by
      intro r _; rw [load_shift supply]; omega) k hr
  have eq : shifted u i j t k = profile u k := by
    unfold shifted
    split_ifs <;> omega
  rw [eq] at e
  unfold profile at e
  exact (Int.ofNat_inj.mp e).symm

/-- Any shifted word with matching bands and no intervening singleton
admits a shortest legal path. The transfer need not be between free slots. -/
theorem packet_of_bands (hu : Legal J u) (hi : i ≤ (skeleton u).length)
    (hj : j ≤ (skeleton u).length) (same : Terminal.Same (Tight J u) i j)
    (supply : t ≤ gz u i) (band : Bands J u (target u i j t)) :
    Steps (EdgeJ J) u (target u i j t) (discrepancy u (target u i j t)) := by
  have legal : Legal J (target u i j t) := fun k =>
    band k _ (min_le_right _ _) (le_max_right _ _)
  apply shortest hu legal (skeleton_render _ (o_not_mem_skeleton u) _ _).symm band
  apply totals_of_prefix
  · exact pre_target supply le_rfl (by omega)
  · intro k tk
    have outside : k < min i j ∨ max i j < k := by
      by_contra! h
      exact same k h.1 h.2 tk
    by_cases hk : k ≤ (skeleton u).length
    · exact ⟨pre_target supply (by omega) (by omega),pre_target supply (by omega) (by omega)⟩
    · have finish := pre_target (j := j) supply le_rfl
        (show i < (skeleton u).length+1 ↔ j < (skeleton u).length+1 by omega)
      have tail (w : Word) (r : ℕ) (h : (skeleton w).length < r) :
          pre w r = pre w ((skeleton w).length+1) := by
        rw [pre_length]
        exact Int.ofNat_inj.mp ((valid w).tail r h)
      have sk : skeleton (target u i j t) = skeleton u :=
        skeleton_render _ (o_not_mem_skeleton u) _ _
      have after (r : ℕ) (le : k ≤ r) : pre u r = pre (target u i j t) r := by
        rw [tail u r (by omega),tail (target u i j t) r (by rw [sk]; omega),sk,finish]
      exact ⟨after k le_rfl,after _ (by omega)⟩

/-- Two free slots in one compartment can exchange any feasible packet.
The common prefix bound is attained. -/
theorem packet (hu : Legal J u) (hi : i ≤ (skeleton u).length) (hj : j ≤ (skeleton u).length)
    (fi : J i = ∅) (fj : J j = ∅) (same : Terminal.Same (Tight J u) i j)
    (supply : t ≤ gz u i) :
    Steps (EdgeJ J) u (target u i j t) (discrepancy u (target u i j t)) := by
  have band : Bands J u (target u i j t) := by
    intro k
    rw [gap_target hi hj supply]
    by_cases e : i = k
    · subst k; rw [fi]; exact fun _ _ _ h => h
    by_cases f : j = k
    · subst k; rw [fj]; exact fun _ _ _ h => h
    simpa [moved,e,f] using SameBand.refl (hu k)
  exact packet_of_bands hu hi hj same supply band

/-- Corollary 2.3 in the general species model. Both endpoints have the
specified gap difference at every index. A free slot is one with no
restriction. This also allows a designated pair whose allowed set is all ℕ. -/
theorem species_transport {P : Type*} {F : Species.Restrictions P} {w : Species.Seq P}
    (hw : Species.Good F w) (hi : i ≤ (Species.sk w).length)
    (hj : j ≤ (Species.sk w).length) (ne : i ≠ j)
    (fi : Species.rules F (Species.sk w) i = ∅) (fj : Species.rules F (Species.sk w) j = ∅)
    (same : Terminal.Same (Tight (Species.rules F (Species.sk w)) (Species.shadow w)) i j)
    (supply : 1 ≤ gz (Species.shadow w) i) :
    ∃ v, Species.sk w = Species.sk v ∧ Relation.ReflTransGen (Species.LegalMove F) w v ∧
      gz (Species.shadow v) i = gz (Species.shadow w) i - 1 ∧
      gz (Species.shadow v) j = gz (Species.shadow w) j + 1 ∧
      ∀ k, k ≠ i → k ≠ j → gz (Species.shadow v) k = gz (Species.shadow w) k := by
  have len : (skeleton (Species.shadow w)).length = (Species.sk w).length := by
    rw [Species.sk_shadow,List.length_replicate]
  rw [← len] at hi hj
  obtain ⟨v,sk,sh,h⟩ := Species.lift_exists (packet hw hi hj fi fj same supply)
  refine ⟨v,sk,h.reach,?_⟩
  rw [sh]
  refine ⟨?_,?_,?_⟩
  · simp [gap_target hi hj supply,moved,Ne.symm ne]
  · simp [gap_target hi hj supply,moved,ne]
  · intro k ki kj
    simp [gap_target hi hj supply,moved,Ne.symm ki,Ne.symm kj]

/-- Clearing an entire free gap in the L/R model. This is the transport
used before eliminating a descent in Lemma 3.2. -/
theorem clear_gap {K : Set ℕ} (hu : Admissible K u)
    (hi : i ≤ (skeleton u).length) (hj : j ≤ (skeleton u).length)
    (ne : i ≠ j) (fi : ¬ IsBond u i) (fj : ¬ IsBond u j)
    (same : Terminal.Same (IsTight K u) i j) :
    ∃ v, Zero.SlideReach K u v ∧ gz v i = 0 := by
  have empty (k : ℕ) (free : ¬ IsBond u k) : SlideClasses.rules K u k = ∅ := by
    ext a; simp [SlideClasses.rules,free]
  rw [← SlideClasses.tight_eq] at same
  have h := packet (SlideClasses.legal_iff.mpr hu) hi hj (empty i fi) (empty j fj)
    same (t := gz u i) le_rfl
  refine ⟨_,(SlideClasses.lift h).reach,?_⟩
  rw [gap_target hi hj le_rfl]
  simp [moved,Ne.symm ne]

end Transport
