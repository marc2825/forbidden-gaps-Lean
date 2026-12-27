import ForbiddenGaps.ComponentCount

/-!
# Components as sets, Paper I

The same reachability predicate and fixed-content predicate are used
both in the classification and in the subsequent enumerations.
-/
namespace PaperI
open Words Words.Letter Gaps Classification Counting Packing
variable {K : Set ℕ} {a b c : ℕ} {u v : Word} {x y : Classification.Name}

/-- The sorted word of the prescribed content lies in the residual family. -/
theorem sorted_main (h0 : 0 ∉ K) (a b c : ℕ) :
    copies o b ++ copies L a ++ copies R c ∈ namedSet K a b c .main := by
  obtain ⟨w,h,_⟩ := main_exists h0 a b c
  have eq : normal w = copies o b ++ copies L a ++ copies R c := by
    rw [normal,h.1,h.2.1,h.2.2]
  rw [← eq]
  refine ⟨?_,standard_main h0 w⟩
  unfold Content
  rw [← (normal_perm w).count_eq,← (normal_perm w).count_eq,← (normal_perm w).count_eq]
  exact h

/-- Every nonempty parameter family is an actual connected component. -/
theorem is_component (h0 : 0 ∉ K) (r : Realized K a b c x) :
    IsComponent K a b c (namedSet K a b c x) := by
  obtain ⟨u,cu,hu⟩ := r
  refine ⟨u,cu,class_good hu,?_⟩
  intro v
  constructor
  · rintro ⟨cv,hv⟩
    exact ⟨cv,class_good hv,(component h0 (class_good hu) (class_good hv) (cu.perm cv) hu).mpr hv⟩
  · rintro ⟨cv,g,p⟩
    exact ⟨cv,(component h0 (class_good hu) g (cu.perm cv) hu).mp p⟩

/-- Distinct parameters never denote the same inhabited subset. -/
theorem distinguish (r : Realized K a b c x)
    (eq : namedSet K a b c x = namedSet K a b c y) : x = y := by
  obtain ⟨u,cu,h⟩ := r
  have hit : u ∈ namedSet K a b c x := ⟨cu,h⟩
  rw [eq] at hit
  exact name_unique h hit.2

/-- Theorem 1.1 as a classification of sets of vertices, with unique
parameters and the explicit standard word even for empty content. -/
theorem theorem_1_1 (h0 : 0 ∉ K) (a b c : ℕ) :
    copies o b ++ copies L a ++ copies R c ∈ namedSet K a b c .main ∧
    ∀ S, IsComponent K a b c S ↔
      ∃! x, Realized K a b c x ∧ S = namedSet K a b c x := by
  refine ⟨sorted_main h0 a b c,fun S => ?_⟩
  constructor
  · rintro ⟨u,cu,hu,r⟩
    obtain ⟨x,h,_⟩ := unique_class hu
    have eq : S = namedSet K a b c x := by
      ext v
      rw [r]
      constructor
      · rintro ⟨cv,g,p⟩
        exact ⟨cv,(component h0 hu g (cu.perm cv) h).mp p⟩
      · rintro ⟨cv,hv⟩
        exact ⟨cv,class_good hv,(component h0 hu (class_good hv) (cu.perm cv) h).mpr hv⟩
    refine ⟨x,⟨⟨u,cu,h⟩,eq⟩,?_⟩
    intro y hy
    exact distinguish hy.1 (hy.2.symm.trans eq)
  · rintro ⟨x,⟨r,rfl⟩,_⟩
    exact is_component h0 r

/-- The graph assertion of Lemma 3.1. No flip is even present as an
adjacent particle pair in a nonempty exceptional component. -/
theorem lemma_3_1 (h0 : 0 ∉ K) (r : Realized K a b c x) (ne : x ≠ .main) :
    IsComponent K a b c (namedSet K a b c x) ∧
    ∀ u ∈ namedSet K a b c x, ∀ v, ¬ Words.Flip u v := by
  refine ⟨is_component h0 r,?_⟩
  rintro u ⟨_,h⟩ v
  apply no_flip (class_good h)
  apply (blocked_iff (class_good h)).mpr
  cases x with
  | main => exact (ne rfl).elim
  | wall B => exact .inl ⟨B,h.2⟩
  | jam k => exact .inr ⟨k,h.2⟩

/-- Lemma 3.4 follows from the main-component construction for every
admissible word outside the two exceptional families, terminal or not. -/
theorem lemma_3_4 (h0 : 0 ∉ K) (ad : Admissible K u)
    (wall : ∀ B, ¬ Wall K B u) (jam : ∀ d, ¬ Jam K d u) :
    Reach (Admissible K) u (normal u) := by
  refine (main_iff h0 ad).mp ⟨ad,?_⟩
  rintro (⟨B,h⟩|⟨d,h⟩)
  · exact wall B h
  · exact jam d h

end PaperI
