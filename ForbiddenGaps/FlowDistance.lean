import ForbiddenGaps.FlowCut

/-!
# Sending a large vacancy pile through one cell, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- Count a pure vacancy pile without unfolding the word elsewhere. -/
theorem holes (n : ℕ) : (copies o n).count o = n := by simp [copies]

/-- For a pile at least as large as the target's vacancy demand,
unfill the source, transport the surplus, then fill the target.
These three ambient costs exhaust the whole distance. -/
theorem large_sum (sk : skeleton u = skeleton v) (g : v.count o = j)
    (e : u.count o = i) (d : ℕ) :
    distance Swap (copies o (d+j) ++ u) (v ++ copies o (d+i)) =
      distance Swap u (skeleton u ++ copies o i) +
      distance Swap (copies o j ++ skeleton u) v + (skeleton u).length*d := by
  have zero := List.count_eq_zero.mpr (o_not_mem_skeleton u)
  have f : (copies o (d+j) ++ u).count o = (v ++ copies o (d+i)).count o := by
    simp only [List.count_append,holes,g,e]; omega
  have a : u.count o = (skeleton u ++ copies o i).count o := by
    rw [List.count_append,zero,holes,e,zero_add]
  have b : (copies o j ++ skeleton u).count o = v.count o := by
    rw [List.count_append,zero,holes,g,Nat.add_zero]
  rw [distance_sum (by simp [skeleton_append,sk]) f,
      distance_sum (by simp [skeleton_append,clean]) a,
      distance_sum (by simp [skeleton_append,clean,sk]) b]
  simp only [skeleton_append,blanks,List.nil_append,clean]
  have m : (skeleton u).length*d = ∑ _i ∈ Finset.range (skeleton u).length, d := by simp
  rw [m,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have x := Finset.mem_range.mp hk
  have y : k < (skeleton v).length := by rwa [← sk]
  have z : k < (skeleton (skeleton u)).length := by rwa [clean]
  rw [pile _ x,early y,early z,pile _ z,flat x]
  have l := ht_le y
  unfold gap
  omega

/-- A pile with d vacancies moves right through the packed skeleton
with at most two extra flips per particle, even when d is very large. -/
theorem cross (h0 : 0 ∉ K) (w : Word) (j d i : ℕ) :
    Budget K (copies o (d+j) ++ (skeleton w ++ copies o i))
      ((copies o j ++ skeleton w) ++ copies o (d+i))
      ((skeleton w).length*d+2*(skeleton w).length) := by
  have left := (show Pile.Left K [] from ⟨admissible_nil,by decide⟩).pad j
  have right := (empty_right K).pad i
  have r := (Pile.route h0 left right (o_not_mem_skeleton w) d).symm
  have hj : copies o (d+j) = copies o j ++ copies o d := by
    rw [Nat.add_comm]; exact List.replicate_add j d o
  have hi : copies o (d+i) = copies o d ++ copies o i := List.replicate_add d i o
  simpa only [hj,hi,List.nil_append,List.append_nil,List.append_assoc] using cost r

end Vacancy
