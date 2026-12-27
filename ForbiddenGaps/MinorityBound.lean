import ForbiddenGaps.ParkingIteration

/-!
# The bounded-minority estimate, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- Parking both words, joining their binary remainders and undoing
the second parking gives a bound with the actual R population. -/
theorem right_cost (r : Rules K p) (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    Budget K u v (distance Swap u v + 4*((6*p+95)*u.count R*u.length)) := by
  obtain ⟨a,h,x⟩ := parking r gu
  obtain ⟨b,_,y⟩ := parking r gv
  rw [← perm.count_eq,← perm.length_eq] at y
  have path := binary_join r.zero _ (parked K (u.count R))
    ((x.perm.symm.trans perm).trans y.perm) h
  have l := x.symm.lower
  have m := y.lower
  have t := triangle x.perm.symm (perm.trans y.perm)
  have s := triangle perm y.perm
  exact ((x.join path).join y.symm).weaken (by omega)

/-- Reflecting the right cost gives a linear bound in the smaller
population, with no need for an end-access lemma. -/
theorem minority_path (r : Rules K p) (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    Budget K u v
      (distance Swap u v + 4*((6*p+95)*min (u.count L) (u.count R)*u.length)) := by
  rcases le_total (u.count R) (u.count L) with l|l
  · rw [min_eq_right l]
    exact right_cost r gu gv perm
  rw [min_eq_left l]
  have d := (right_cost r (mirror_main gu) (mirror_main gv) (reflect_perm perm)).mirror
  rw [sigma_sigma,sigma_sigma,count_sigma_R,reflect_distance perm] at d
  simpa only [sigma,List.length_reverse,List.length_map] using d

/-- Paper II, Corollary A.4. The pair excess is at most (24p+380)rn.
This form also allows p=0 and gives exactness when one species is absent. -/
theorem corollary_A_4 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K)
    (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v +
      (24*p+380)*min (u.count L) (u.count R)*u.length := by
  have d := (minority_path ⟨h0,hp,hs⟩ gu gv perm).bound
  rwa [← Nat.mul_assoc 4,← Nat.mul_assoc 4,show 4*(6*p+95) = 24*p+380 by omega] at d

/-- The improved linear estimate gives the absolute constant 51
in the normalization of Theorem A.2 for p at least one. -/
theorem coefficient (pos : 1 ≤ p) (c : ℕ) :
    (24*p+380)*c ≤ 51*(p+1)*(c+1)^2 := by
  have e : 24*p+380 ≤ 4*(51*(p+1)) := by omega
  have z : 4*c ≤ (c+1)^2 := by
    cases c with
    | zero => decide
    | succ c => nlinarith
  exact (Nat.mul_le_mul_right c e).trans (by
    rw [Nat.mul_comm 4 (51*(p+1)),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ z)

/-- Paper II, Theorem A.2, uniform distance estimate, with the
original minority and word length, including empty words. -/
theorem theorem_A_2 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K) (pos : 1 ≤ p)
    (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v +
      51*(p+1)*(min (u.count L) (u.count R)+1)^2 * u.length :=
  (corollary_A_4 h0 hp hs gu gv perm).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (coefficient pos _)) _)

/-- The first input to the reduction of Theorem 4.7 in version 0.8.0
is now discharged for all rules allowing 0, p, and p+1. -/
theorem minority (r : Rules K p) :
    Stocks.Minority K p ((24*p+380)*(2*p+24)) := by
  intro u v gu gv perm few
  apply (corollary_A_4 r.zero r.middle r.high gu gv perm).trans
  have z : min (u.count L) (u.count R) ≤ 2*p+24 := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ z)) _

/-- Uniform reduction of Theorem 4.7 with three remaining inputs.
There is no hypothesis here on small populations. -/
theorem reduce_4_7 (p : ℕ) (hp : 2 ≤ p)
    (inputs : ∃ E C : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      Access K p E ∧ Leg K p C R ∧ Leg K p C o) :
    ∃ d : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + d*u.length := by
  obtain ⟨E,C,h⟩ := inputs
  apply Stocks.uniform_reduction p hp
  refine ⟨(24*p+380)*(2*p+24),E,C,?_⟩
  intro K _ h0 g f
  exact ⟨minority ⟨h0,g,f⟩,h K h0 g f⟩

end Park
