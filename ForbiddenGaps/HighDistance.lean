import ForbiddenGaps.VacancyRun
import ForbiddenGaps.Exceptional

/-!
# The exact high-band distance for two L particles (Paper II 5.1(c))
-/
namespace TwoLeft
open Words Words.Letter Gaps Slides Classification Compartments Counting
open TwoRight (pad)
variable {K : Set ℕ} {s v q : ℕ}

/-- The local hypothesis Cut is equivalent to the zero band being [0,s]. -/
theorem cut_iff : Cut K s ↔ bandOf K 0 = {k | k ≤ s} := by
  constructor
  · rintro ⟨ok,bad⟩
    ext k
    change SameBand K 0 k ↔ k ≤ s
    refine ⟨fun h => ?_,fun le i _ hi => ok i (by omega)⟩
    by_contra e
    exact h (s+1) (by omega) (by omega) bad
  · intro eq
    have mem (i : ℕ) : SameBand K 0 i ↔ i ≤ s := by
      change i ∈ bandOf K 0 ↔ _
      rw [eq]; rfl
    have ok : ∀ i ≤ s, i ∉ K := fun i le => (mem i).mpr le i (by omega) (by omega)
    refine ⟨ok,?_⟩
    by_contra e
    have p : SameBand K 0 (s+1) := by
      intro k _ hi
      by_cases h : k ≤ s
      · exact ok k h
      · rw [show k = s+1 by omega]; exact e
    have := (mem _).mp p
    omega

/-- Construct the full legal route. The q flips of the second L in each
direction are separated by v-s slides of the first L. -/
theorem legal_path (cut : Cut K s) (high : s < v) (free : v ∉ K) (q : ℕ) :
    Steps (Edge (Admissible K)) (start v q) (finish v q) ((v+3)*q+2*(v-s)) := by
  have h0 := cut.1 0 (Nat.zero_le _)
  have h1 := (across_second h0 free 0 q).reverse (fun _ _ e => e.symm)
  have h2 := shift_first h0 high q
  have h3 := across_second h0 (cut.1 s le_rfl) (v-s) q
  have h4 := low_rectangle cut (v-s) q
  have h5 := flip_first h0 (v-s) q s
  have h6 := free_rectangle K (v-s) q s
  have h7 := restore K (v-s) q s
  rw [Nat.sub_add_cancel high.le] at h7
  have p := (((((h1.join h2).join h3).join h4).join h5).join h6).join h7
  have cost : q+(v-s)+q+q*s+q+q*(v-s)+(v-s) = (v+3)*q+2*(v-s) := by
    calc
      _ = q*((v-s)+s)+3*q+2*(v-s) := by ring
      _ = _ := by rw [Nat.sub_add_cancel high.le]; ring
  rw [cost] at p
  exact p

/-- In the ambient graph the R particles can cross the vacancies first. -/
theorem ambient_path (v q : ℕ) :
    Steps Swap (start v q) (finish v q) ((v+1)*q) := by
  have h : ∀ w : Word, Admissible ∅ w := fun _ _ e => e.elim
  have a := rectangle (K := ∅) [L] [L] v q (fun _ _ _ _ _ _ => h _)
  have b := flip_first (K := ∅) (by simp) 0 q v
  have p := (a.join b).mono (F := Swap) (fun _ _ e => e.2.2)
  rw [show q*v+q = (v+1)*q by ring] at p
  exact p

/-- Both endpoints belong to the prescribed content. -/
theorem counts (v q : ℕ) : Content 2 v q (start v q) ∧ Content 2 v q (finish v q) := by
  simp [Content,start,finish,rights,pad,List.count_replicate]

/-- A leading R precludes both walls and jams. -/
theorem leading_R {t : Word} (h : Admissible K (R::t)) : Main K (R::t) := by
  by_contra e
  let w := R::t
  have x : Outside K (w.count L) (w.count o) (w.count R) w :=
    ⟨⟨⟨rfl,rfl,rfl⟩,h⟩,e⟩
  have p := (outside_chain x).2
  have le : 1 ≤ (skeleton w).length := by simp [w,skeleton]
  have b := (p.2.2 1 le_rfl le).mpr (.inl (Nat.succ_pos _))
  simp [Reduction.bits,w,skeleton] at b

/-- Membership of the two endpoints in the main component. -/
theorem main_pair (cut : Cut K s) (high : s < v) (free : v ∉ K) (hq : 1 ≤ q) :
    Main K (start v q) ∧ Main K (finish v q) := by
  have hv : Main K (finish v q) := by
    cases q with
    | zero => omega
    | succ q =>
      rw [finish,rights_succ]
      apply leading_R
      simp [admissible_cons]
  have p : Reach (Admissible K) (finish v q) (start v q) :=
    Reach.symm (legal_path cut high free q).reach
  exact ⟨(component (x := .main) (cut.1 0 (by omega)) hv.1 (p.prop hv.1)
    p.perm hv).mp p,hv⟩

/-- Paper II, Proposition 5.1(c), on the actual fixed-content graph. It also
gives the ambient distance and the difference from the ambient diameter B. -/
theorem high_pair_distances (band : bandOf K 0 = {k | k ≤ s})
    (high : s < v) (free : v ∉ K) (hq : 1 ≤ q) :
    Main K (start v q) ∧ Main K (finish v q) ∧
    OneRight.Exact (Edge (Admissible K)) (start v q) (finish v q) ((v+3)*q+2*(v-s)) ∧
    OneRight.Exact Swap (start v q) (finish v q) ((v+1)*q) ∧
    (v+3)*q+2*(v-s)+2*s = 2*v+v*q+q*2+q := by
  have cut := cut_iff.mpr band
  obtain ⟨a,b⟩ := main_pair cut high free hq
  refine ⟨a,b,⟨legal_path cut high free q,fun _ => lower cut high hq⟩,
    ⟨ambient_path v q, fun _ => ambient_lower⟩,?_⟩
  rw [Nat.add_mul]
  omega

end TwoLeft
