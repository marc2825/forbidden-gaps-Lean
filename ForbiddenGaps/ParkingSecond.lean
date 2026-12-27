import ForbiddenGaps.ParkingLoan

/-!
# Recovering two parked particles after a loan, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- A single step coefficient for parking at most c right particles.
Here p is the start of the assumed positive pair of gaps. -/
def rate (p c : ℕ) := 35*c + 6*p + 35

/-- Cost per additional R after the first, independent of group size. -/
def unitCost (p : ℕ) := 6*p+60

/-- Amortize a loan over all q new arrivals. The coefficient 60
also pays for sorting a short prefix when there is no loan. -/
theorem amortize (hq : 1 ≤ q) (p : ℕ) :
    1+(4*p+25)+1+(5*(q+1)+2*p+8) ≤ q*unitCost p := by
  have le := Nat.mul_le_mul_left p hq
  unfold unitCost
  nlinarith

/-- If two L's precede the next R, place the borrowed particle
between these helpers and flip it. Now the first contact has another R
as its next particle, so returning the loan makes strict progress. -/
theorem two_helpers (r : Rules K p) (no : R ∉ a) (many : 2 ≤ a.count L)
    (g : Admissible K (R :: (a ++ R :: b)))
    (sz : (R :: (a ++ R :: b)).length ≤ N) :
    ∃ t q, 1 ≤ q ∧ Budget K (R :: (a ++ R :: b)) (R :: (copies R q ++ t))
      (q*(unitCost p*N)) := by
  obtain ⟨u,i,j,h,rfl⟩ := helpers no many
  let z := copies o j ++ R :: b
  let x := u ++ copies o i
  have hx : R ∉ x := by simp [x,copies,h]
  have sg : Admissible K ((R :: u) ++ [L] ++ copies o i ++ L :: z) := by
    simpa [z] using g
  have first := cost (collect_one sg)
  have le : (x ++ [L,R]).length ≤ N ∧ i ≤ N ∧ 1 ≤ N := by
    simp [x,copies] at sz ⊢
    omega
  have fg : Pile.Right K (L :: z) := after_L (suffix_good sg)
  have second := (loan r hx le.1).right fg
  have d : Budget K (R :: (u ++ [L] ++ copies o i ++ [L] ++ copies o j ++ R :: b))
      (x ++ [L] ++ R :: L :: z) (i+0+(4*p+25)*N) := by
    simp only [x,List.append_assoc,List.cons_append,List.nil_append] at first second
    simpa [x,z] using first.join second
  have flip := edge (Flip.edge_RL_LR r.zero (d.good g))
  have y : Budget K (R :: (u ++ [L] ++ copies o i ++ [L] ++ copies o j ++ R :: b))
      ((x ++ [L]) ++ L :: R :: z) (i+0+(4*p+25)*N+1) := d.join flip
  have next : Words.first z = some R := by
    unfold z
    rw [first_pad]
    rfl
  obtain ⟨t,k,_,z,s⟩ := head r (a := x ++ [L]) (by simp [hx]) (y.good g)
    (y.perm.length_eq ▸ sz)
  have h2 := z next
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hq : 1 ≤ q := by omega
  rw [show copies R (q+1) = R :: copies R q from List.replicate_succ,List.cons_append] at s
  refine ⟨t,q,hq,(y.join s).weaken ?_⟩
  have l := Nat.mul_le_mul_right N (amortize hq p)
  rw [← Nat.mul_assoc q]
  simp only [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at l ⊢
  omega

/-- If fewer than two L's precede the next R, the first two R's lie
in a window of at most twice its R count in particles with a free right cut. The first
R makes this window main. -/
theorem short_prefix (r : Rules K p) (small : a.count L < 2)
    (g : Admissible K (R :: (a ++ R :: b)))
    (sz : (R :: (a ++ R :: b)).length ≤ N) :
    ∃ t q, 1 ≤ q ∧ Budget K (R :: (a ++ R :: b)) (R :: (copies R q ++ t))
      (q*(unitCost p*N)) := by
  obtain ⟨u,v,rfl,f,l,_⟩ := cut (tail_good (suffix_good (tail_good g)))
  let w := R :: (a ++ R :: u)
  have e : R :: (a ++ R :: (u ++ v)) = w ++ v := by simp [w]
  rw [e] at g sz ⊢
  have main : Main K w := TwoLeft.leading_R (prefix_good g)
  have d := (to_sorted r.zero main).right f
  have bound : w.count L ≤ w.count R ∧ 2 ≤ w.count R := by simp [w]; omega
  obtain ⟨q,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show w.count R ≠ 0 by omega)
  have cap : 15*(w.count L + w.count R) ≤ q*unitCost p := by
    unfold unitCost
    rw [Nat.mul_add q]
    omega
  have z := d.weaken (Nat.mul_le_mul cap (show w.length ≤ N by simp at sz; omega))
  unfold sorted south at z
  rw [eq,show copies R (q+1) = R :: copies R q from List.replicate_succ] at z
  simp only [List.append_assoc,List.cons_append,Nat.mul_assoc] at z
  exact ⟨_,q,by omega,z⟩

/-- A parked R lets a second R reach the left edge at a fixed
per-letter cost, even when the suffix alone is outside the main component. -/
theorem second (r : Rules K p) (g : Admissible K (R :: u)) (has : R ∈ u)
    (sz : (R :: u).length ≤ N) :
    ∃ t q, 1 ≤ q ∧ Budget K (R :: u) (R :: (copies R q ++ t)) (q*(unitCost p*N)) := by
  obtain ⟨a,b,no,rfl⟩ := first_R has
  by_cases many : 2 ≤ a.count L
  · exact two_helpers r no many g sz
  exact short_prefix r (by omega) g sz

end Park
