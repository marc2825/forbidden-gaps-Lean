import ForbiddenGaps.CleanRight
import ForbiddenGaps.MarkedDistance

/-!
# Packed checkpoints for the three transport legs, Paper II §§4 and C
-/
namespace Cleaning
open Words Words.Letter Gaps Packing Sweep Compartments Symmetry Metrics Passage
open TwoRight (pad pad_succ pad_last pad_zero)
variable {K : Set ℕ} {a b p u v w : Word} {i j k : ℕ}

open Slides Zero

/-- Properties of a cleaned endpoint. A names the only particle species
whose position relative to vacancies can change during this cleaning. -/
structure Checkpoint (A : Letter) (u v : Word) : Prop where
  perm : u.Perm v
  packed : Admissible Scan.positive v
  sk : skeleton u = skeleton v
  fixed : erase A u = erase A v
  cost : distance Swap u v ≤ u.count o

/-- Uniform right cleaning yields the right checkpoint. -/
theorem Right.checkpoint (h : Right u v) : Checkpoint R u v :=
  ⟨h.ambient.1,h.packed,h.sk,h.fixed,h.ambient.2⟩

/-- Reflect right cleaning to build a left checkpoint. -/
theorem clean_L (u : Word) : ∃ v, Checkpoint L u v := by
  obtain ⟨v,h⟩ := clean_R (sigma u)
  have p := (h.path unrestricted [] (fun _ k => k.elim)).mirror
  simp only [List.nil_append,sigma_sigma,count_sigma_o] at p
  obtain ⟨i,le,s⟩ := p.path
  refine ⟨sigma v,p.perm,admissible_sigma.mpr h.packed,?_,?_,
    ((Passage.shortest p.perm).2 _ (s.mono (fun _ _ e => e.2.2))).trans le⟩
  · simpa only [skeleton_sigma,sigma_sigma] using congrArg sigma h.sk
  · simpa only [← erase_mirror,sigma_sigma] using congrArg sigma h.fixed

/-- Packed endpoints with a common skeleton satisfy the full slide criterion
as soon as gaps zero and one are allowed. -/
theorem packed_match (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (a : Admissible Scan.positive u) (b : Admissible Scan.positive v)
    (p : u.Perm v) (sk : skeleton u = skeleton v) : SlideClasses.Match K u v := by
  refine ⟨sk,?_,totals_of_prefix ?_ ?_⟩
  · intro i bond
    rw [Scan.packed_iff.mp a i bond,Scan.packed_iff.mp b i (isBond_of_skeleton sk bond)]
    exact SameBand.refl h0
  · rw [pre_length,sk,pre_length,p.count_eq]
  · rintro i ⟨bond,_,_,hi⟩
    rw [Scan.packed_iff.mp a i bond] at hi
    exact (h1 hi).elim

/-- Every packed middle leg is realized by legal slides at exactly the
ambient distance, uniformly over all remaining forbidden gaps. -/
theorem middle_exact (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (a : Admissible Scan.positive u) (b : Admissible Scan.positive v)
    (p : u.Perm v) (sk : skeleton u = skeleton v) :
    Steps (SlideEdge K) u v (distance Swap u v) := by
  rw [profile_exact sk (p.count_eq o)]
  exact SlideClasses.realize (low_good (Scan.packed_low h0 a))
    (low_good (Scan.packed_low h0 b)) (packed_match h0 h1 a b p sk)

end Cleaning
