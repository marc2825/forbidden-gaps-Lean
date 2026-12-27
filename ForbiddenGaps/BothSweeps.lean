import ForbiddenGaps.LeftSweep
import ForbiddenGaps.PrepareSweep

/-!
# Two sweeps and the final sort, Paper II 3.2

A sweep moves *all* vacancies in its exterior behind the block.
After reflection, the second sweep therefore leaves all vacancies
on the required side. No last separate translation is needed.
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- The content of a descending block with both exterior words. -/
theorem desc_counts (a b : Word) (k q : ℕ) :
    (desc a k q b).count L = k+a.count L+b.count L ∧
    (desc a k q b).count R = q+a.count R+b.count R ∧
    (desc a k q b).count o = a.count o+b.count o := by
  simp [desc,copies,List.count_replicate]
  omega

/-- The reflected second sweep ends with all vacancies at the front. -/
theorem second {A B C : ℕ} (h0 : 0 ∉ K) (hq : 0 < q)
    (good : Admissible K (desc [] k q b))
    (l : k+b.count L = A) (r : q+b.count R = C) (o' : b.count o = B) :
    Route K (desc [] k q b) (desc (copies o B) A C [])
      ((A+C)*B+b.count R*B) (3*(b.count R*A)) := by
  have g := admissible_sigma.mpr good
  rw [reflect_desc] at g
  have p := sweep (M := A+C) (B := B) (C := A) h0 hq (by simp [sigma]) g
    (by rw [count_sigma_L,count_sigma_R]; omega)
    (by rw [count_sigma_o,o']) (by rw [count_sigma_R]; omega)
  have d := p.mirror
  rw [reflect_desc,reflect_desc,sigma_sigma,sigma_sigma,count_sigma_L,count_sigma_R,count_sigma_o,l,r,o'] at d
  simpa [copies,sigma_replicate_o,sigma_append] using d

/-- The two sweeps together use at most 3mb slides and 6ac flips. -/
theorem both {A B C : ℕ} (h0 : 0 ∉ K) (hk : 0 < k) (hq : 0 < q) (cb : first b ≠ some R)
    (good : Admissible K (desc a k q b))
    (l : k+a.count L+b.count L = A) (r : q+a.count R+b.count R = C)
    (o' : a.count o+b.count o = B) :
    Route K (desc a k q b) (desc (copies o B) A C []) (3*((A+C)*B)) (6*(A*C)) := by
  have p := sweep (M := A+C) (B := B) (C := C) h0 hk cb good (by omega) (by omega) (by omega)
  have d := second (A := A) (B := B) (C := C) h0 (by omega) (p.good good)
    (by simpa [copies,List.count_replicate] using l)
    (by simpa [copies,List.count_replicate] using r)
    (by simpa [copies] using o')
  apply (p.join d).weaken
  · simp [copies,List.count_replicate]
    have g := Nat.mul_le_mul_left (A+C) (show a.count o ≤ B by omega)
    have f := Nat.mul_le_mul_right B (show a.count L+b.count R ≤ A+C by omega)
    rw [Nat.add_mul (a.count L)] at f
    omega
  · simp [copies,List.count_replicate]
    have x := Nat.mul_le_mul_right C (show a.count L ≤ A by omega)
    have y := Nat.mul_le_mul_right A (show b.count R ≤ C by omega)
    rw [Nat.mul_comm C A] at y
    omega

end Sweep
