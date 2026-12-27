import ForbiddenGaps.BatchLegs

/-!
# Paper II, Theorem C.3, counts with twelve extra slides per vacancy
-/
namespace Batch
open Cleaning
open Words Words.Letter Compartments Gaps Metrics Symmetry Sweep Passage
variable {K J : Set ℕ} {u v p q x y : Word}

/-- The cleaned middle leg costs at most 2b extra. The two outer
legs cost at most 5b extra each, including the endpoint corrections. -/
theorem band_route (g : InitialInterval J)
    (a : Admissible J u) (b : Admissible J v) (perm : u.Perm v) :
    Route J u v (distance Swap u v - binary o u v + 12*u.count o) (binary o u v) := by
  obtain ⟨p,q,h⟩ := factor_routes perm
  obtain ⟨s,l⟩ := pass_invariants h.1
  obtain ⟨t,m⟩ := pass_invariants h.2.1
  obtain ⟨r,f⟩ := pass_invariants h.2.2.1
  have ex := (right p).checkpoint
  have ey := left q
  have start := begin_R g a s l
  have finish := end_L g b r f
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
  exact ((start.join mid).join finish).weaken (by omega) (by omega)

/-- Paper II C.3. For two low endpoints both counts hold in the original graph. -/
theorem low_counts (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (a : LowWord K u) (b : LowWord K v) (p : u.Perm v) :
    ∃ i ≤ distance Swap u v - binary o u v + 12*u.count o,
      Counted K u v i (binary o u v) := by
  have d := band_route (low_interval h0 h1) (low_iff.mpr a) (low_iff.mpr b) p
  exact (d.relax (K := K) (fun e => low_good (low_iff.mp e))).tight

/-- In the auxiliary graph, only admissibility and common content must be
checked on the inputs. The count of flips is exactly the skeleton distance. -/
theorem star_counts
    (a : Admissible star u) (b : Admissible star v) (p : u.Perm v) :
    ∃ i ≤ distance Swap u v - binary o u v + 12*u.count o,
      Counted star u v i (binary o u v) :=
  (band_route star_interval a b p).tight

end Batch
