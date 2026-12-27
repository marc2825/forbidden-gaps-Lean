import ForbiddenGaps.CornerSweep

/-!
# Paying once for each direction of access

Use Lemma A.3 to reach the seed. The combined change of vacancy
potential and skeleton distance is bounded by that single access cost.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- The initial LLRR changes to LRLR in one legal exchange. -/
theorem rekey (r : Rules K p) (g : Admissible K w) :
    Budget K ([L,L,R,R] ++ w) (seeded w) 1 := by
  have f := (key_right r.zero (key_right r.zero g).1).1
  exact (Seed.up (a := [L]) (b := R :: w) r f).symm

/-- Obtain the guard and contact from the main component when both
particle species have at least two occurrences. -/
theorem access (r : Rules K p) (g : Main K u) (l : 2 ≤ u.count L) (h : 2 ≤ u.count R) :
    ∃ w, Admissible K w ∧ Budget K u (seeded w) ((864*p+13753)*u.length) := by
  obtain ⟨w,b⟩ := Seed.lemma_A_3 r.zero r.middle r.high g l h
  have t := suffix_good (b.good g.1)
  refine ⟨w,t,(b.join (rekey r t)).weaken ?_⟩
  have e := List.count_le_length (l := u) (a := L)
  rw [show 864*p+13753 = (864*p+13752)+1 by omega,Nat.add_mul (864*p+13752) 1,one_mul]
  omega

/-- Transfer a packing bound from v to u, paying twice the access cost
including the correction to the input skeleton. -/
theorem transfer (h0 : 0 ∉ K) (e : Budget K u v i)
    (s : Budget K v (finish v) (ahead v+j)) :
    Budget K u (finish u) (ahead u + (2*i+j)) := by
  have h := progress_bound e.perm.symm
  have d := e.symm.lower
  have q := packed_sort h0 e.perm.symm
  rw [Passage.binary,erase_o,erase_o] at q
  exact ((e.join s).join q).weaken (by omega)

/-- A coefficient uniform over the allowed lengths other than 0, p and p+1. -/
def overhead (p : ℕ) := 1872*p + 29807

/-- The two access charges and the sweep give the explicit coefficient. -/
theorem overhead_eq (p : ℕ) :
    2*(864*p+13753)+(rate p+6) = overhead p := by
  unfold rate price overhead
  omega

/-- Full packing bound in the case where the seed exists. -/
theorem seeded_packing (r : Rules K p) (g : Main K u)
    (l : 2 ≤ u.count L) (h : 2 ≤ u.count R) :
    Budget K u (finish u) (ahead u + overhead p*u.length) := by
  obtain ⟨w,t,d⟩ := access r g l h
  have e := transfer r.zero d (with_seed r t)
  rw [← d.perm.length_eq,← Nat.mul_assoc,← Nat.add_mul,overhead_eq] at e
  exact e

/-- With at most one occurrence of a species use the bounded-minority
theorem directly, at the exact ambient packing cost. -/
theorem small_packing (r : Rules K p) (g : Main K u) (h : min (u.count L) (u.count R) ≤ 1) :
    Budget K u (finish u) (ahead u + (24*p+380)*u.length) := by
  have e := minority_path r g (finish_main r.zero u) (pack_ambient u).1
  rw [pack_distance,← Nat.mul_assoc 4,← Nat.mul_assoc 4,
    show 4*(6*p+95) = 24*p+380 by omega] at e
  exact e.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (by simpa using Nat.mul_le_mul_left (24*p+380) h)) _)

/-- Pack the original word to the right with its exact particle order,
uniformly over every main word, including empty and binary words. -/
theorem packing_right (r : Rules K p) (g : Main K u) :
    Budget K u (finish u) (ahead u + overhead p*u.length) := by
  by_cases s : min (u.count L) (u.count R) ≤ 1
  · exact (small_packing r g s).weaken (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by unfold overhead; omega : 24*p+380 ≤ overhead p)) _)
  exact seeded_packing r g (by omega) (by omega)

end Corners
