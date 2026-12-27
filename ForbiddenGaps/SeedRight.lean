import ForbiddenGaps.SeedEdge

/-!
# Merging with the second R at the absolute left edge in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- With no intervening L, the indicated R is the first particle. -/
theorem next_right (no : L ∉ b) : first (b ++ R :: t) = some R := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    cases x with
    | L => simp at no
    | R => rfl
    | o => exact ih (by simp_all)

/-- Move the only R to a contact at the right end of the window. -/
theorem end_pair (r : Rules K p) (g : Admissible K u) (m : Contact u) (n : u.count R = 1) :
    ∃ v, R ∉ v ∧ Pay K p u (v ++ [L,R]) 1 := by
  have l : 1 ≤ u.count L := by obtain ⟨a,b,rfl⟩ := m; simp; omega
  have fit : Fits [L,R] u := by intro x; cases x <;> simp [l,n]
  obtain ⟨v,d⟩ := back fit (by decide)
  have no : R ∉ v := by
    have := d.1.count_eq R
    simp [n] at this
    exact List.count_eq_zero.mp (by omega)
  have h := (Flip.admissible_LR v []).mpr ⟨left_good no,r.zero,admissible_nil⟩
  exact ⟨v,no,pay (local_move r (contact_main r.zero g m)
    (contact_main r.zero h ⟨v,[],rfl⟩) (.inr (by omega)) d)⟩

/-- When only one R is in the first part, stop before the last L
preceding the second R. A contact at the new cut allows the merge. -/
theorem merge_right (r : Rules K p) (ha : R ∉ a)
    (g : Admissible K (a ++ L :: R :: t)) (m : R ∈ t) (h : first t ≠ some R) :
    ∃ v b, R ∉ v ∧ first b = some R ∧ Pay K p (a ++ L :: R :: t) (v ++ L :: R :: b) 2 := by
  obtain ⟨b,u,no,rfl⟩ := Park.first_R m
  have ml : L ∈ b := by by_contra bad; exact h (next_right bad)
  obtain ⟨s,z,rfl,nz⟩ := last_occ ml
  have ns : R ∉ s := by simp at no; exact no.1
  let w := a ++ L :: R :: s
  let t := z ++ R :: u
  have e : a ++ L :: R :: ((s ++ L :: z) ++ R :: u) = w ++ L :: t := by simp [w,t]
  rw [e] at g ⊢
  obtain ⟨v,nv,d⟩ := end_pair r (prefix_good g) ⟨a,s,rfl⟩
    (by simp [w,List.count_eq_zero.mpr ha,List.count_eq_zero.mpr ns])
  have y : Pay K p (w ++ L :: t) ((v ++ [L]) ++ R :: L :: t) 1 := by
    simpa using d.right (after_L (suffix_good g))
  exact ⟨v ++ [L],t,by simp [nv],next_right nz,y.join (short p (up r (y.good g))
    (by decide) (by simp))⟩

/-- The contact is at the first R. The second R is obtained from
the right if needed. -/
theorem first_contact (r : Rules K p) (ha : R ∉ a) (g : Admissible K (a ++ L :: R :: t))
    (l : 2 ≤ (a ++ L :: R :: t).count L) (c : 2 ≤ (a ++ L :: R :: t).count R) :
    Goal K p (a ++ L :: R :: t) 12 := by
  by_cases h : first t = some R
  · exact (at_start r ha g h l).weaken (by decide)
  have m : R ∈ t := by
    by_contra bad
    simp [List.count_eq_zero.mpr ha,List.count_eq_zero.mpr bad] at c
  obtain ⟨v,b,nv,hb,d⟩ := merge_right r ha g m h
  rw [d.perm.count_eq L] at l
  exact d.thenGoal (at_start r nv (d.good g) hb l)

end Seed

end Park
