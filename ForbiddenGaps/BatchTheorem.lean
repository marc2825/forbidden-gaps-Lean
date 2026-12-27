import ForbiddenGaps.BatchSchedule

/-!
# Paper II, Lemma C.2, with at most four extra slides per vacancy
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

open Symmetry

/-- The canonical R cleaning and the single-pass schedule give an
auxiliary path with flip budget f and slide budget D-f+4b. -/
theorem route_R (p : u.Perm v) (e : erase R u = erase R v) :
    Route star (clean u) (clean v) (distance Swap u v - Passage.binary o u v +
      4*u.count o) (Passage.binary o u v) := by
  have h := schedule [] e (p.count_eq R)
  unfold Can at h
  rw [List.nil_append,List.nil_append,← binary_sum row_roles p,
      ← binary_sum height_roles p] at h
  have z : Passage.binary R u v = 0 := by
    rw [Passage.binary,e]
    exact Nat.eq_zero_of_le_zero ((shortest (List.Perm.refl _)).2 _ (.nil _))
  have bound : fee [] (erase R u) ≤ 4*u.count o := by
    rw [fee,keep_count (show o ≠ R by decide)]
    simp [trail]
  rw [split_distance p,z]
  exact h.weaken (by omega) le_rfl

/-- Left cleaning C_L is the reflected right cleaning. -/
def leftClean (u : Word) : Word := sigma (clean (sigma u))

/-- The reflected schedule preserves both budgets exactly. -/
theorem route_L (p : u.Perm v) (e : erase L u = erase L v) :
    Route star (leftClean u) (leftClean v) (distance Swap u v - Passage.binary o u v +
      4*u.count o) (Passage.binary o u v) := by
  have d := (route_R (reflect_perm p) (by rw [mirror_L,mirror_L,e])).mirror
  rwa [reflect_distance p,reflect_flips p,count_sigma_o] at d

/-- The moving species determines the canonical checkpoint. -/
def checkpoint (x : Letter) (u : Word) := if x = R then clean u else leftClean u

/-- Lemma C.2 in both directions. The flip count is exact and the
length bound D+4b implies D+8b, even with empty species or no vacancies. -/
theorem batch_counts (p : u.Perm v) (ne : x ≠ o) (eq : erase x u = erase x v) :
    ∃ i, Counted star (checkpoint x u) (checkpoint x v) i (Passage.binary o u v) ∧
      i + Passage.binary o u v ≤ distance Swap u v + 4*u.count o := by
  have route : Route star (checkpoint x u) (checkpoint x v)
      (distance Swap u v - Passage.binary o u v + 4*u.count o) (Passage.binary o u v) := by
    cases x with
    | o => contradiction
    | R => exact route_R p eq
    | L => exact route_L p eq
  have sk (w : Word) : skeleton (checkpoint x w) = skeleton w := by
    cases x with
    | o => contradiction
    | R => exact (right w).sk.symm
    | L => exact (mirror_checkpoint (right (sigma w)).checkpoint).sk.symm
  obtain ⟨i,j,l,z,r⟩ := route.realize
  have low := r.lower
  rw [Passage.binary,erase_o,erase_o,sk,sk,← erase_o,← erase_o,← Passage.binary] at low
  have h := le_antisymm z low
  subst j
  have f := skeleton_le p
  exact ⟨i,r,by omega⟩

/-- Discharge the previously open input of the C.3 proofs. -/
theorem right_batch : RightBatch := by
  intro u v perm eq
  exact ⟨clean u,clean v,right u,right v,(route_R perm eq).weaken (by omega) le_rfl⟩

end Batch
