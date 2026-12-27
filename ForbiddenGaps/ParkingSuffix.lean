import ForbiddenGaps.ParkingHead

/-!
# A short window following the first R, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- After keeping the initial R fixed, a main suffix window with at
least one L can be sorted to expose a right run and an L helper. -/
theorem expose (h0 : 0 ∉ K) (g : Admissible K (a ++ R :: (u ++ b)))
    (f : Pile.Right K b) (main : Main K u) (pos : 0 < u.count L) :
    ∃ t, Pile.Right K t ∧
      Budget K (a ++ R :: (u ++ b)) (a ++ copies R (u.count R + 1) ++ L :: t)
        (15*(u.count L+u.count R)*u.length) := by
  have x : Pile.Left K (a ++ [R]) := by
    have y : Admissible K ((a ++ [R]) ++ (u ++ b)) := by simpa using g
    exact ⟨prefix_good y,by simp [last]⟩
  have d := ((to_sorted h0 main).right f).left x
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let t := copies L k ++ copies o (u.count o) ++ b
  have y : Pile.Right K t := by
    have z := f.pad (u.count o)
    refine ⟨by simpa [t] using z.add h0 (u := copies L k) (by simp [copies]),?_⟩
    cases k with
    | zero => exact z.2
    | succ k => simp [t,copies,List.replicate_succ]
  refine ⟨t,y,?_⟩
  unfold sorted south at d
  simp only [e,show copies L (k+1) = L :: copies L k from List.replicate_succ,
    show copies R (u.count R+1) = R :: copies R (u.count R) from List.replicate_succ,
    List.append_assoc,List.cons_append,List.nil_append,t] at d ⊢
  exact d

/-- If the witness contact lies after the first R, isolate a main
window, bring its helper L forward, then move the new packed group. -/
theorem behind (r : Rules K p) (ha : R ∉ a) (g : Admissible K (a ++ R :: b))
    (sz : (a ++ R :: b).length ≤ N) (count : (a ++ R :: b).count R ≤ c)
    (seed : Contact b) :
    ∃ t, Budget K (a ++ R :: b) (R :: t) ((35*c+2*p+24)*N) := by
  obtain ⟨u,b,rfl,f,s,z,h⟩ := cut_contact r.zero (tail_good (suffix_good g)) seed
  obtain ⟨v,y,d⟩ := expose r.zero g f s h
  have l := cost (Sweep.front r.zero (u.count R + 1) (d.good g))
  have m := d.join l
  obtain ⟨t,w⟩ := move_run r ha y (m.perm.length_eq ▸ sz)
  have le : u.count R + 1 ≤ c := by simp at count; omega
  have a1 : u.length ≤ N ∧ 1 ≤ N := by simp at sz; omega
  have a2 : 15*(u.count L+u.count R) ≤ 30*c+15 := by omega
  have lhs := Nat.mul_le_mul a2 a1.1
  have rhs := Nat.mul_le_mul_right N (show 4*(u.count R+1)+2*p+8 ≤ 4*c+2*p+8 by omega)
  have add := Nat.mul_le_mul le a1.2
  rw [Nat.mul_one] at add
  have total := (((d.join l).join w).weaken (j := (35*c+2*p+24)*N)
    (by
      rw [show 35*c+2*p+24 = (30*c+15)+c+(4*c+2*p+8)+1 by omega]
      simp only [Nat.add_mul] at lhs rhs ⊢
      omega))
  exact ⟨copies R (u.count R) ++ t,by simpa [copies,List.replicate_succ] using total⟩

end Park
