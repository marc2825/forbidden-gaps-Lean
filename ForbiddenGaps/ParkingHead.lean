import ForbiddenGaps.ParkingFinish
import ForbiddenGaps.ParkingCuts

/-!
# Bringing the first contact to the left edge, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- Gather succeeding R's at a literal contact. If the next particle
is R, the enlarged group has at least two right particles. -/
theorem gather_R (g : Admissible K (a ++ L :: R :: b)) :
    ∃ t q, Pile.Right K t ∧ 1 ≤ q ∧ (first b = some R → 2 ≤ q) ∧
      Budget K (a ++ L :: R :: b) (a ++ L :: (copies R q ++ t)) (q*b.count o) := by
  have d := admissible_sigma.mpr g
  rw [Scan.reflect_contact] at d
  obtain ⟨x,h,f,z,p⟩ := gather d
  have e := p.mirror
  rw [← Scan.reflect_contact,sigma_sigma,count_sigma_o] at e
  have t : Budget K (a ++ L :: R :: b) (a ++ L :: (copies R (h+1) ++ sigma x))
      (h*b.count o) := by
    simpa [copies,sigma,List.map_replicate,Function.comp_def] using cost e
  have fg : first (sigma x) ≠ some R := by
    rw [first_sigma]
    cases hx : last x with
    | none => simp
    | some y => cases y <;> simp_all
  have y : Admissible K (sigma x) := suffix_good (tail_good (suffix_good (t.good g)))
  refine ⟨sigma x,h+1,⟨y,fg⟩,by omega,?_,t.weaken (Nat.mul_le_mul_right _ (by omega))⟩
  intro hb
  have l := z (by simp [last_sigma,hb])
  omega

/-- A contact at the first R parks that R. If the next particle
is R, the same operation parks at least two. -/
theorem head (r : Rules K p) (ha : R ∉ a) (g : Admissible K (a ++ L :: R :: b))
    (sz : (a ++ L :: R :: b).length ≤ N) :
    ∃ t q, 1 ≤ q ∧ (first b = some R → 2 ≤ q) ∧
      Budget K (a ++ L :: R :: b) (copies R q ++ t) ((5*q+2*p+8)*N) := by
  obtain ⟨v,q,f,h,z,d⟩ := gather_R g
  obtain ⟨t,y⟩ := move_run r ha f (d.perm.length_eq ▸ sz)
  have bnd := List.count_le_length (a := o) (l := b)
  have u : b.count o ≤ N := by simp at sz; omega
  refine ⟨t,q,h,z,(d.join y).weaken ?_⟩
  have m := Nat.mul_le_mul_left q u
  have n := Nat.mul_le_mul_right N (show q+(4*q+2*p+8) ≤ 5*q+2*p+8 by omega)
  rw [Nat.add_mul] at n
  omega

end Park
