import ForbiddenGaps.SweepSteps

/-!
# One full left sweep in Paper II 3.2

M, B and C bound the total particles, vacancies and right particles.
A vacancy moved behind the descending block will never be crossed
by that block again during this sweep.
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- Charge at most three runs across the block for every new L. -/
theorem flip_charge {h C : ℕ} (pos : 0 < h) (le : q ≤ C) :
    (h+2)*q ≤ 3*(h*C) := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) le

/-- A left sweep leaves no particles or vacancies on the left.
The output's right exterior is the old one prefixed by all evacuated vacancies. -/
theorem sweep {M B C : ℕ} (h0 : 0 ∉ K) (hk : 0 < k) (cb : first b ≠ some R)
    (good : Admissible K (desc a k q b))
    (m : k+q+a.count L+a.count R ≤ M) (z : a.count o ≤ B) (c : q+a.count R ≤ C) :
    Route K (desc a k q b)
      (desc [] (k+a.count L) (q+a.count R) (copies o (a.count o) ++ b))
      (M*a.count o + a.count L*B) (3*(a.count L*C)) := by
  induction n : a.count L + a.count R using Nat.strong_induction_on generalizing a k q b with
  | h n ih =>
    by_cases e : last a = some L
    · obtain ⟨x,h,pos,l,r,v,p⟩ := collect_left h0 hk cb good e
      have d := ih (x.count L + x.count R) (by omega) (by omega : 0 < k+h)
        cb (p.good good) (by omega) (by omega) (by omega) rfl
      rw [show k+h+x.count L = k+a.count L by omega,r,v] at d
      apply (p.join d).weaken
      · have := Nat.mul_le_mul_left h z
        rw [← l,Nat.add_mul]
        omega
      · have := flip_charge pos (by omega : q ≤ C)
        rw [← l,Nat.add_mul (x.count L) h C]
        omega
    by_cases f : last a = some R
    · obtain ⟨x,t,rfl⟩ := last_split f
      have p := collect_right cb good
      have free : first (copies o t ++ b) ≠ some R := by rw [first_pad]; exact cb
      simp [copies,List.count_replicate] at n m z c
      have d := ih (x.count L + x.count R) (by omega) hk free (p.good good)
        (by omega) (by omega) (by omega) rfl
      have u := p.join d
      rw [show q+1+x.count R = q+(x.count R+1) by omega] at u
      simp only [copies,List.count_append,List.count_cons,List.count_nil,List.count_replicate,
        List.replicate_add,List.append_assoc] at u ⊢
      simp at u ⊢
      apply u.weaken _ (by omega)
      have := Nat.mul_le_mul_right t (show k+q ≤ M by omega)
      rw [Nat.mul_add]
      omega
    have emp : last a = none := by
      have no : last a ≠ some o := first_ne_o
      cases g : last a with
      | none => rfl
      | some x => cases x <;> contradiction
    have eq := List.eq_replicate_of_mem (first_eq_none_iff.mp (last_eq_none_iff.mp emp))
    have hb := ((admissible_append _ _).mp good).2.1
    have p := travel (a := []) admissible_nil hb (by decide) cb k q a.length
    have u := p.weaken (Nat.mul_le_mul_right a.length (show k+q ≤ M by omega)) le_rfl
    rw [eq]
    simpa [desc,copies,List.count_replicate] using u

end Sweep
