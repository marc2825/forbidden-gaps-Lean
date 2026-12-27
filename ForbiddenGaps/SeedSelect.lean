import ForbiddenGaps.SeedCost

/-!
# Moving selected letters to the front or back in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- Containment as multisets, with equal letters indistinguishable. -/
def Fits (d u : Word) := ∀ x : Letter, d.count x ≤ u.count x

/-- Bring a prescribed list to the front. Only selected letters move
past other letters, so the ambient cost is at most the product of lengths. -/
theorem extract {d : Word} (h : Fits d u) :
    ∃ v, Ambient u (d ++ v) (d.length*u.length) := by
  induction d generalizing u with
  | nil => exact ⟨u,.refl _,by rw [List.length_nil,Nat.zero_mul]; exact (shortest (.refl _)).2 _ (.nil _)⟩
  | cons x d ih =>
    have m : x ∈ u := List.count_pos_iff.mp (by have := h x; simp at this; omega)
    obtain ⟨a,b,rfl,_⟩ := last_occ m
    have e : Ambient (a ++ x :: b) (x :: (a ++ b)) a.length := by
      simpa using (pull a x).after b
    have f : Fits d (a ++ b) := by
      intro y
      have l := (h y).trans_eq (e.1.count_eq y)
      simp only [List.count_cons] at l
      omega
    obtain ⟨v,g⟩ := ih f
    refine ⟨v,(e.join (g.before [x])).weaken ?_⟩
    rw [List.length_cons,Nat.succ_mul]
    have l : (a ++ b).length ≤ (a ++ x :: b).length := by simp
    have := Nat.mul_le_mul_left d.length l
    have : a.length ≤ (a ++ x :: b).length := by simp
    omega

/-- Select up to four letters as the new beginning. -/
theorem front {d : Word} (h : Fits d u) (l : d.length ≤ 4) :
    ∃ v, Ambient u (d ++ v) (4*u.length) := by
  obtain ⟨v,e⟩ := extract h
  exact ⟨v,e.weaken (Nat.mul_le_mul_right _ l)⟩

/-- Select up to two letters as the new ending. -/
theorem back {d : Word} (h : Fits d u) (l : d.length ≤ 2) :
    ∃ v, Ambient u (v ++ d) (4*u.length) := by
  obtain ⟨v,e⟩ := extract h
  have le : v.length ≤ u.length := by rw [e.1.length_eq]; simp
  have m := Nat.mul_le_mul_right u.length l
  have f := Nat.mul_le_mul le l
  rw [Nat.mul_comm u.length 2] at f
  exact ⟨v,(e.join (exchange d v)).weaken (by omega)⟩

/-- Selecting every copy of a letter leaves none in the rest. -/
theorem spent {d : Word} {s : Letter} (h : u.Perm (d ++ v))
    (eq : u.count s = d.count s) : s ∉ v := by
  have e := h.count_eq s
  rw [List.count_append] at e
  exact List.count_eq_zero.mp (by omega)

end Seed

end Park
