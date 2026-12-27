import ForbiddenGaps.FlowCell

/-!
# Large-pile transport at bounded excess, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- Number of particles plus the number of vacancies equals length. -/
theorem length_eq (u : Word) : (skeleton u).length + u.count o = u.length := by
  have h : Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  rw [length_skeleton,word_length h]
  omega

/-- Allow for two extra flips per particle during pile transport. -/
def rate (p M : ℕ) := localRate p M + 2

/-- The sending cell contains at least as many incoming vacancies as
the target needs. Only the local source and target lengths enter
the excess, even when the incoming pile is arbitrarily large. -/
theorem large (rules : Rules K p) (a : Cell K M u) (b : Cell K M v)
    (sk : skeleton u = skeleton v) (d : ℕ) :
    Budget K (copies o (d+v.count o) ++ u) (v ++ copies o (d+u.count o))
      (distance Swap (copies o (d+v.count o) ++ u) (v ++ copies o (d+u.count o)) +
      rate p M*(u.length+v.length)) := by
  have z := List.count_eq_zero.mpr (o_not_mem_skeleton u)
  have flat := a.packed rules.zero
  have x := local_move rules a (flat.back (u.count o))
    (by simp [skeleton_append,clean]) (by simp [z])
  have y := local_move rules (flat.front (v.count o)) b
    (by simp [skeleton_append,clean,sk]) (by simp [z])
  have left := (show Pile.Left K [] from ⟨admissible_nil,by decide⟩).pad (d+v.count o)
  have right := (empty_right K).pad (d+u.count o)
  rw [List.append_nil] at right
  have h := ((x.left left).join (cross rules.zero u (v.count o) d (u.count o))).join
    (y.right right)
  simp only [List.nil_append] at h
  apply h.weaken
  have f : (copies o (v.count o) ++ skeleton u).length = v.length := by
    rw [List.length_append,sk,Nat.add_comm,← length_eq v]
    simp [copies]
  have l := length_eq u
  rw [f,large_sum sk rfl rfl,rate,Nat.add_mul (localRate p M),Nat.mul_add (localRate p M)]
  omega

/-- When the entire local window fits within the sum of cell
lengths, the minority theorem directly controls its excess. -/
theorem small (rules : Rules K p) (a : Cell K M u) (b : Cell K M v)
    (s : skeleton u = skeleton v) (h : u.count o = v.count o) (l : u.length ≤ N) :
    Budget K u v (distance Swap u v + rate p M*N) :=
  (local_move rules a b s h).weaken (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.le_add_right _ _) l) _)

/-- The incoming piles have sizes i and j at the two endpoints.
At most one of them is nonzero. The net surplus e exits to the right. -/
theorem step (rules : Rules K p) (a : Cell K M u) (b : Cell K M v)
    (sk : skeleton u = skeleton v) (one : i = 0 ∨ j = 0)
    (balance : i+u.count o = j+v.count o+e) :
    Budget K (copies o i ++ u) ((copies o j ++ v) ++ copies o e)
      (distance Swap (copies o i ++ u) ((copies o j ++ v) ++ copies o e) +
        rate p M*(u.length+v.length)) := by
  by_cases low : i ≤ v.count o
  · apply small rules (a.front i) ((b.front j).back e)
    · simp [skeleton_append,sk]
    · simp only [List.count_append,holes,balance]
    · have := List.count_le_length (a := o) (l := v)
      simp [copies]
      omega
  have none : j = 0 := by omega
  subst j
  have e₁ : i = i - v.count o + v.count o := by omega
  have e₂ : e = i - v.count o + u.count o := by omega
  have d := large rules a b sk (i - v.count o)
  rw [← e₁,← e₂] at d
  exact d

end Vacancy
