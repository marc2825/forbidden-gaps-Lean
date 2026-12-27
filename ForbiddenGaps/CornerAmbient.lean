import ForbiddenGaps.CornerWork

/-!
# Exact ambient packing and changes of skeleton

The optimal unrestricted cost to any right-packed target is the sum
of the vacancy potential and the required particle exchanges.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- A permutation does not change the length of the packed representative. -/
theorem finish_length (w : Word) : (finish w).length = w.length := by
  have f := word_length (show Content (w.count L) (w.count o) (w.count R) w from
    ⟨rfl,rfl,rfl⟩)
  simp only [finish,List.length_append,length_skeleton,copies,List.length_replicate]
  omega

/-- Move every vacancy to the right in the unrestricted graph. -/
theorem pack_ambient (w : Word) : Ambient w (finish w) (ahead w) := by
  induction w with
  | nil => exact ⟨.refl _,(shortest (.refl _)).2 _ (.nil _)⟩
  | cons x w ih =>
    cases x with
    | L => simpa [finish,ahead] using ih.before [L]
    | R => simpa [finish,ahead] using ih.before [R]
    | o =>
      have h := (ih.before [o]).join ((Park.exchange [o] (skeleton w)).after
        (copies o (w.count o)))
      simpa [finish,ahead,copies,List.replicate_succ,Nat.add_comm] using h

/-- Ambient distance to the packed word in the original particle order. -/
theorem pack_distance (w : Word) : distance Swap w (finish w) = ahead w := by
  have t := pack_ambient w
  have f := progress_bound t.1
  rw [ahead_finish] at f
  exact Nat.le_antisymm t.2 (by omega)

/-- The cost of changing the packed particle order is exactly f. -/
theorem packed_distance (e : u.Perm v) :
    distance Swap (finish u) (finish v) = binary o u v := by
  rw [finish,finish,← e.count_eq,Stocks.append _ (same_particles e),
    binary,erase_o,erase_o]

/-- From any start to any right-packed target, pay exactly I plus f
in the unrestricted graph. -/
theorem arbitrary_finish (e : u.Perm v) :
    distance Swap u (finish v) = ahead u + binary o u v := by
  have a := (pack_ambient u).1
  have b := e.trans (pack_ambient v).1
  have low := progress_bound b
  rw [sk_finish,ahead_finish,zero_add] at low
  have high := triangle a (a.symm.trans b)
  rw [pack_distance,packed_distance e] at high
  exact Nat.le_antisymm high (by rwa [binary,erase_o,erase_o])

/-- Sorting packed particles realizes the ambient distance in the
constrained graph without any hypothesis on the positive lengths. -/
theorem packed_sort (h0 : 0 ∉ K) (e : u.Perm v) :
    Budget K (finish u) (finish v) (binary o u v) := by
  rw [finish,finish,← e.count_eq,binary,erase_o,erase_o]
  exact ⟨_,le_rfl,Few.sort h0 (o_not_mem_skeleton _) (shortest (same_particles e)).1 _⟩

/-- A packed word is main even when it contains only one particle species. -/
theorem finish_main (h0 : 0 ∉ K) (u : Word) : Main K (finish u) := by
  let a := u.count L
  let b := u.count o
  let c := u.count R
  let y := copies R c ++ copies L a
  have clean : o ∉ y := by simp [y,copies]
  have e : u.Perm (south a b c) := by
    have t := (corner_counts a b c).2
    exact List.perm_iff_count.mpr (fun x => by cases x; exact t.1.symm; exact t.2.1.symm; exact t.2.2.symm)
  have f : (skeleton u).Perm y := by
    have h := same_particles e
    change (skeleton u).Perm (skeleton (y ++ copies o b)) at h
    rwa [Few.trailing clean] at h
  have s : Reach (Admissible K) (finish u) (south a b c) :=
    (Few.sort h0 (o_not_mem_skeleton u) (shortest f).1 b).reach
  have g := south_main h0 a b c
  apply (main_iff h0 (packed_good h0 (o_not_mem_skeleton _) _)).mpr
  have t := (pack_ambient u).1.symm.trans e
  change Reach _ (finish u) (normal (finish u))
  rw [normal_eq t]
  exact s.trans ((main_iff h0 g.1).mp g)

end Corners
