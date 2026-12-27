import ForbiddenGaps.Gather
import ForbiddenGaps.SweepFlips

/-!
# Two possible extensions of a descending block
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- A descending block of q right and k left particles. -/
def desc (a : Word) (k q : ℕ) (b : Word) := a ++ copies R q ++ copies L k ++ b

/-- Take in a positive run of L particles by exposing one L at the front,
then restoring descending order once the new left cut is free. -/
theorem collect_left (h0 : 0 ∉ K) (hk : 0 < k) (cb : first b ≠ some R)
    (good : Admissible K (desc a k q b)) (e : last a = some L) :
    ∃ x h, 0 < h ∧ x.count L+h = a.count L ∧ x.count R = a.count R ∧ x.count o = a.count o ∧
      Route K (desc a k q b) (desc x (k+h) q b) (h*a.count o) ((h+2)*q) := by
  cases k with
  | zero => omega
  | succ k =>
    let z := copies L k ++ b
    have eq : desc a (k+1) q b = a ++ copies R q ++ L :: z := by
      simp [desc,z,copies,List.replicate_succ]
    have g := good
    rw [eq] at g
    have p := front h0 q (a := a) (b := z) g
    obtain ⟨x,h,cx,pos,r⟩ := gather (p.good g)
    obtain ⟨l,d,o'⟩ := gathered_counts r
    have cz : first z ≠ some R := by
      cases k <;> simp [z,copies,List.replicate_succ,cb]
    have ok : Admissible K (block x (h+1) q z) := by
      simpa [block] using r.good (p.good g)
    have s := descend h0 cx cz ok
    refine ⟨x,h,pos e,l,d,o',?_⟩
    rw [eq]
    have dest : desc x (k+1+h) q b = x ++ copies R q ++ copies L (h+1) ++ z := by
      rw [show k+1+h=h+1+k by omega]
      simp [desc,z,copies,List.replicate_add]
    rw [dest]
    simp only [block,List.append_assoc] at p r s ⊢
    apply ((p.join r).join s).weaken (by omega)
    simp only [Nat.add_mul,Nat.one_mul]
    omega

/-- A neighboring R is incorporated after translating the block left.
All t crossed vacancies are retired to the right exterior. -/
theorem collect_right (cb : first b ≠ some R)
    (good : Admissible K (desc (a ++ [R] ++ copies o t) k q b)) :
    Route K (desc (a ++ [R] ++ copies o t) k q b)
      (desc a k (q+1) (copies o t ++ b)) ((k+q)*t) 0 := by
  obtain ⟨x,hb,_⟩ := (admissible_append _ _).mp good
  have l := ((admissible_append _ _).mp ((admissible_append _ _).mp
    ((admissible_append _ _).mp x).1).1).1
  have p := travel l hb (by simp [last]) cb k q t
  simpa [desc,copies,List.replicate_succ] using p

/-- Reflection preserves descending order and swaps both counts. -/
theorem reflect_desc (a b : Word) (k q : ℕ) :
    sigma (desc a k q b) = desc (sigma b) q k (sigma a) := by
  simp [desc,sigma,copies,List.map_replicate]

end Sweep
