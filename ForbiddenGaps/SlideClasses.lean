import ForbiddenGaps.ShortestSlides

/-!
# Slide classes of L, o, R words

Paper II, Proposition 2.2 and Paper I, Propositions 2.2 (L/R case) and 6.1.
Use the same Admissible, SlideEdge and Reach as in the original word model.
The lower bound tests all swaps, including those visiting other skeletons.
-/
namespace SlideClasses
open Words Words.Letter Gaps Slides Zero PrefixDistance Compartments

variable {K : Set ℕ} {u v w : Word} {i n : ℕ}

/-- A slot uses K precisely when the skeleton has LR at that index. -/
def rules (K : Set ℕ) (u : Word) : Rules := fun i => {k | IsBond u i ∧ k ∈ K}

/-- The actual criterion in the two papers, with no implicit equal-prefix
conditions and no assumption that 0 is allowed. -/
def Match (K : Set ℕ) (u v : Word) :=
  skeleton u = skeleton v ∧ (∀ i, IsBond u i → SameBand K (gz u i) (gz v i)) ∧
    Totals (IsTight K u) u v

/-- The fixed slot rules depend only on the skeleton. -/
theorem rules_eq (K : Set ℕ) (h : skeleton u = skeleton v) : rules K u = rules K v := by
  unfold rules IsBond
  rw [h]

/-- Legality for the slot rules is exactly forbidden-factor avoidance. -/
theorem legal_iff : Legal (rules K u) u ↔ Admissible K u := by
  constructor
  · intro h
    apply (admissible_iff_bonds _ _).mpr
    intro j l r bad
    apply h (j+1)
    refine ⟨⟨j,rfl,l,r⟩,?_⟩
    simpa [gz] using bad
  · exact fun h i p => gz_not_mem h p.1 p.2

/-- The two definitions of singleton bonds agree at every index. -/
theorem tight_eq (K : Set ℕ) (u : Word) : Tight (rules K u) u = IsTight K u := by
  funext i
  apply propext
  simp only [Tight,Isolated,rules,Set.mem_setOf_eq,IsTight]
  by_cases h : IsBond u i <;> simp [h]

/-- The same-band test on all slots reduces to a test on bonds alone. -/
theorem bands_iff : Bands (rules K u) u v ↔
    ∀ i, IsBond u i → SameBand K (gz u i) (gz v i) := by
  constructor
  · exact fun h i hi k lo up bad => h i k lo up ⟨hi,bad⟩
  · exact fun h i k lo up bad => h i bad.1 k lo up bad.2

/-- Reinterpret a path with the starting skeleton's rules as a path
of ordinary admissible slides. -/
theorem lift (h : Steps (EdgeJ (rules K u)) u v n) : Steps (SlideEdge K) u v n := by
  induction n generalizing u with
  | zero => cases h; exact .nil _
  | succ n ih =>
    cases h with
    | @cons _ w _ _ e t =>
      obtain ⟨a,b,s⟩ := e
      rw [rules_eq K (skeleton_slide s)] at t b
      exact .cons ⟨legal_iff.mp a,legal_iff.mp b,s⟩ (ih t)

/-- The compartment and band conditions produce a path attaining the
unrestricted prefix discrepancy, with all intermediate words admissible. -/
theorem realize (hu : Admissible K u) (hv : Admissible K v) (m : Match K u v) :
    Steps (SlideEdge K) u v (discrepancy u v) := by
  obtain ⟨hs,hb,ht⟩ := m
  apply lift
  apply shortest (legal_iff.mpr hu) _ hs (bands_iff.mpr hb)
  · rw [tight_eq]; exact ht
  · rw [rules_eq K hs]; exact legal_iff.mpr hv

/-- Paper II, Proposition 2.2, and the L/R instance of I 2.2.
The three invariants suffice even without a separate content hypothesis. -/
theorem slide_iff (hu : Admissible K u) (hv : Admissible K v) :
    SlideReach K u v ↔ Match K u v := by
  constructor
  · intro path
    obtain ⟨hs,hb,ht,hc⟩ := slideReach_invariants hu path
    refine ⟨hs,hb,totals_of_prefix ?_ ?_⟩
    · rw [pre_length,hs,pre_length,hc]
    · intro i ti
      obtain ⟨eq,hp⟩ := ht i ti
      refine ⟨hp.symm,?_⟩
      simp only [pre,Finset.sum_range_succ] at hp ⊢
      rw [hp,eq]
  · exact fun m => (realize hu hv m).reach

/-- Any admissible slide path is a path in the full induced graph. -/
theorem as_edges (h : Steps (SlideEdge K) u v n) :
    Steps (Edge (Admissible K)) u v n :=
  h.mono fun _ _ e => ⟨e.1,e.2.1,swap_iff.mpr (.inl e.2.2)⟩

/-- Counting unrestricted swaps by Steps gives the original Walk relation. -/
theorem as_walk (h : Steps Swap u v n) : Walk u v n := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

/-- Isometry expressed by common attainment and minimality at exactly d
edges in the slide, induced and unrestricted graphs. -/
def Optimal (K : Set ℕ) (u v : Word) (d : ℕ) :=
  Steps (SlideEdge K) u v d ∧ Steps (Edge (Admissible K)) u v d ∧ Steps Swap u v d ∧
    (∀ n, Steps (Edge (Admissible K)) u v n → d ≤ n) ∧
    ∀ n, Steps Swap u v n → d ≤ n

/-- Paper II 2.2, distance assertion. Even a path allowed to use
inadmissible words and flips cannot do better. -/
theorem isometry (hu : Admissible K u) (path : SlideReach K u v) :
    Optimal K u v (discrepancy u v) := by
  have hv := path.admissible hu
  have h := realize hu hv ((slide_iff hu hv).mp path)
  have e := as_edges h
  have lb : ∀ n, Steps Swap u v n → discrepancy u v ≤ n :=
    fun _ p => PrefixDistance.lower (as_walk p) _
  exact ⟨h,e,e.mono (fun _ _ f => f.2.2),fun _ p => lb _ (p.mono (fun _ _ f => f.2.2)),lb⟩

/-- Paper I 6.1. For 0 forbidden, component membership has exactly
the three slide invariants and every component is isometric. -/
theorem zero_components (hz : 0 ∈ K) (hu : Admissible K u) (hv : Admissible K v) :
    (Reach (Admissible K) u v ↔ Match K u v) ∧
    (Reach (Admissible K) u v → Optimal K u v (discrepancy u v)) :=
  ⟨(reach_iff_slideReach hz).trans (slide_iff hu hv),
    fun h => isometry hu ((reach_iff_slideReach hz).mp h)⟩

end SlideClasses
