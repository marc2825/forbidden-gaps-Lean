import ForbiddenGaps.SweepSteps

/-!
# From a first contact to a descending block
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- Pack the left exterior of an ascending block against its first L. -/
theorem prepare_left (good : Admissible K (block a 1 q b)) :
    ∃ x k, 0 < k ∧ last x ≠ some L ∧
      Route K (block a 1 q b) (block x k q b) (a.count L * a.count o) 0 := by
  have eq : block a 1 q b = a ++ L :: (copies R q ++ b) := by simp [block,copies]
  rw [eq] at good ⊢
  obtain ⟨x,h,free,_,p⟩ := gather good
  have le := (gathered_counts p).1
  refine ⟨x,h+1,Nat.succ_pos _,free,?_⟩
  have r := p.weaken (Nat.mul_le_mul_right (a.count o) (show h ≤ a.count L by omega)) le_rfl
  simpa [block] using r

/-- The initial two runs are packed with at most m*b slides. The first
sort takes at most a*c flips. Both cuts are now free. -/
theorem prepare (h0 : 0 ∉ K) (good : Admissible K u) (seed : Contact u) :
    ∃ x y k q, 0 < k ∧ 0 < q ∧ first y ≠ some R ∧
      Route K u (desc x k q y) ((u.count L+u.count R)*u.count o) (u.count L*u.count R) := by
  obtain ⟨a,b,rfl⟩ := seed
  have eq : a ++ L :: R :: b = block a 1 1 b := by simp [block,copies]
  rw [eq] at good ⊢
  obtain ⟨x,k,hk,cx,p⟩ := prepare_left good
  have g := admissible_sigma.mpr (p.good good)
  rw [sigma_block] at g
  obtain ⟨z,q,hq,cz,r⟩ := prepare_left g
  have s := r.mirror
  rw [sigma_block,sigma_block,sigma_sigma,sigma_sigma,count_sigma_L,count_sigma_o] at s
  have cf : first (sigma z) ≠ some R := by
    rw [first_sigma]
    cases h : last z with
    | none => simp
    | some p => cases p <;> simp_all
  have v := p.join s
  have d := descend h0 cx cf (v.good good)
  refine ⟨x,sigma z,k,q,hk,hq,cf,(v.join d).weaken ?_ ?_⟩
  · rw [Nat.add_mul ((block a 1 1 b).count L)]
    simp [block,copies]
    apply Nat.add_le_add <;> apply Nat.mul_le_mul <;> omega
  · have l := v.perm.count_eq L
    have f := v.perm.count_eq R
    simp [block,copies,List.count_replicate] at l f ⊢
    apply Nat.mul_le_mul <;> omega

end Sweep
