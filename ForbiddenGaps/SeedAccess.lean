import ForbiddenGaps.SeedRepeat
import ForbiddenGaps.SeedRight

/-!
# Access to the left end in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- If the contact has a free right exterior and several L's to
its left, select just LLR as the new, shorter active part. -/
theorem truncate_run (r : Rules K p) (cx : Cut x) (ha : R ∉ a)
    (many : 2 ≤ a.count L) (f : first t ≠ some R)
    (g : Admissible K (x ++ a ++ L :: R :: t)) :
    ∃ b, Pay K p (x ++ a ++ L :: R :: t) (x ++ [L] ++ L :: R :: b) 1 := by
  have e : x ++ a ++ L :: R :: t = (x ++ (a ++ [L,R])) ++ t := by simp
  rw [e] at g ⊢
  have fit : Fits [L,L,R] (a ++ [L,R]) := by
    have m : L ∈ a := List.count_pos_iff.mp (by omega)
    intro y
    cases y <;> simp [m]
  obtain ⟨v,d⟩ := front fit (by decide)
  have no : R ∉ v := spent d.1 (by simp [List.count_eq_zero.mpr ha])
  have src := contact_main r.zero (suffix_good (prefix_good g)) ⟨a,[],rfl⟩
  have dst := contact_main r.zero
    ((Flip.admissible_LR [L] v).mpr ⟨left_good (by simp),r.zero,left_good no⟩) ⟨[L],v,rfl⟩
  have h := pay (local_move r src dst (.inr (by simp [List.count_eq_zero.mpr ha])) d)
  have fx : Pile.Left K x := ⟨prefix_good (prefix_good g),cx.free⟩
  have ft : Pile.Right K t := ⟨suffix_good g,f⟩
  exact ⟨v ++ t,by simpa using (h.left fx).right ft⟩

/-- Start at any literal contact. The leftmost case, the long-run
case, and the one-time truncation all have uniform budgets. -/
theorem from_pair (r : Rules K p) (g : Admissible K u) (h : Contact u)
    (l : 2 ≤ u.count L) (c : 2 ≤ u.count R) : Goal K p u 17 := by
  obtain ⟨a,t,rfl⟩ := h
  obtain ⟨x,z,rfl,cx,nz⟩ := separate a
  by_cases start : x = []
  · subst x
    exact (first_contact r nz g l c).weaken (by decide)
  by_cases many : 2 ≤ z.count L
  · by_cases f : first t = some R
    · exact (long_runs r nz many cx.free g f).weaken (by decide)
    obtain ⟨b,d⟩ := truncate_run r cx nz many f g
    rw [d.perm.count_eq L] at l
    exact d.thenGoal (short_merge r cx start (by decide) (d.good g) l)
  exact (short_merge r cx start (by omega) g l).weaken (by decide)

/-- Paper II, Lemma A.3. For every main word with two particles of
each species available, reach a word beginning with LLRR in at most
(864p+13752)n legal swaps, uniformly over all admissible gap sets. -/
theorem lemma_A_3 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K) (g : Main K u)
    (l : 2 ≤ u.count L) (c : 2 ≤ u.count R) :
    ∃ v, Budget K u ([L,L,R,R] ++ v) ((864*p+13752)*u.length) := by
  obtain ⟨w,h,d⟩ := seed_route h0 g ⟨by omega,by omega⟩
  have e := cost d
  have z : Pay K p u w 1 := by
    apply pay
    apply e.weaken
    have ho := List.count_le_length (a := o) (l := u)
    have hl := List.count_le_length (a := L) (l := u)
    have le := Nat.mul_le_mul_right u.length (show 3 ≤ price p by unfold price; omega)
    omega
  rw [z.perm.count_eq L] at l
  rw [z.perm.count_eq R] at c
  obtain ⟨v,b⟩ := z.thenGoal (from_pair ⟨h0,hp,hs⟩ (z.good g.1) h l c)
  unfold Pay at b
  rw [← Nat.mul_assoc,show (1+17)*price p = 864*p+13752 by unfold price; omega] at b
  exact ⟨v,b⟩

end Seed

end Park
