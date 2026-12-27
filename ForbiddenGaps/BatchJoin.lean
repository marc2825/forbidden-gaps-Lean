import ForbiddenGaps.BatchInterface

/-!
# Deducing the sharp flip count from one batch estimate, Paper II, C.3

The parameter batch is supplied by Batch.right_batch. The argument
here is independent of the implementation of that construction.
-/
namespace Cleaning
open Words Words.Letter Compartments Gaps Metrics Symmetry Sweep Passage
variable {K J : Set ℕ} {u v p q x y : Word}

/-- The ambient distance on the middle leg grows by at most two vacancy
counts when the right and left checkpoints replace its endpoints. -/
theorem middle_cost (perm : p.Perm q) (a : Checkpoint R p x) (b : Checkpoint L q y) :
    distance Swap x y ≤ distance Swap p q + 2*p.count o := by
  have i := triangle a.perm.symm (perm.trans b.perm)
  have j := triangle perm b.perm
  rw [← symmetric a.perm] at i
  have m := perm.count_eq o
  have l := a.cost
  have r := b.cost
  omega

/-- Assemble the two conditional legs and the exact middle slides in
an initial band. The total slide overhead is 9b + 2b + 9b. -/
theorem band_route (batch : RightBatch) (g : InitialInterval J)
    (a : Admissible J u) (b : Admissible J v) (perm : u.Perm v) :
    Route J u v (distance Swap u v - binary o u v + 20*u.count o) (binary o u v) := by
  obtain ⟨p,q,h⟩ := factor_routes perm
  obtain ⟨s,l⟩ := pass_invariants h.1
  obtain ⟨t,m⟩ := pass_invariants h.2.1
  obtain ⟨r,f⟩ := pass_invariants h.2.2.1
  obtain ⟨x,ex,left⟩ := right_leg batch g a s l
  obtain ⟨y,ey,right⟩ := left_leg batch g b r f
  rw [erase_o,erase_o] at m
  have sk := ex.sk.symm.trans (m.trans ey.sk)
  have xy := ex.perm.symm.trans (t.trans ey.perm)
  have mid := from_slides (middle_exact g.1 g.2.1 ex.packed ey.packed xy sk)
  have d := h.2.2.2
  have z := h.skeleton_sum
  have bound := middle_cost t ex ey
  have one := skeleton_le s
  have two := skeleton_le r
  have i := s.count_eq o
  have j := t.count_eq o
  exact ((left.join mid).join right).weaken (by omega) (by omega)

/-- Paper II C.3, conditional on the right part of Lemma C.2. For two
low endpoints the exact flip count and slide bound hold in the original graph. -/
theorem low_counts (batch : RightBatch) (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (a : LowWord K u) (b : LowWord K v) (p : u.Perm v) :
    ∃ i ≤ distance Swap u v - binary o u v + 20*u.count o,
      Counted K u v i (binary o u v) := by
  have d := band_route batch (low_interval h0 h1) (low_iff.mpr a) (low_iff.mpr b) p
  exact (d.relax (K := K) (fun e => low_good (low_iff.mp e))).tight

/-- In the auxiliary graph, only admissibility and common content must be
checked on the inputs, once the batch construction is available. -/
theorem star_counts (batch : RightBatch)
    (a : Admissible star u) (b : Admissible star v) (p : u.Perm v) :
    ∃ i ≤ distance Swap u v - binary o u v + 20*u.count o,
      Counted star u v i (binary o u v) :=
  (band_route batch star_interval a b p).tight

end Cleaning
