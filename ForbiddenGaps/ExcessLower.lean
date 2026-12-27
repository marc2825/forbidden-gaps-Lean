import ForbiddenGaps.Excess
import ForbiddenGaps.InitialBand

/-!
# Witness bounds for the two excesses in Paper II

The hypotheses stating the maxima contain attainment and universal
optimality. Their existence is proved independently in excess_exists.
-/
namespace Metrics
open Words Words.Letter Classification Counting
variable {K : Set ℕ} {a b q s v n : ℕ} {e δ : ℤ}

/-- A reachable pair with a known first content is a main pair when both
endpoints are main. -/
theorem of_exact {u w : Word} {c d : ℕ} (con : Content a b c u)
    (main : Main K u) (other : Main K w) (h : OneRight.Exact (edges K) u w d) :
    Pair K a b c (u,w) :=
  ⟨con,main,other,(show Reach (Admissible K) u w from h.1.reach).perm⟩

/-- Paper II, Proposition 5.1(c), the diameter excess bound and a direct
pair excess bound for every q, even when q is less than twice s. -/
theorem high_excess (band : bandOf K 0 = {k | k ≤ s}) (high : s < v) (free : v ∉ K)
    (hq : 1 ≤ q) (m : DiameterExcess K (q+v+2) e) (z : PairExcess K (q+v+2) δ) :
    (q : ℤ) - 2*s ≤ e ∧ (2*q+2*(v-s) : ℕ) ≤ δ := by
  obtain ⟨hu,hv,d,r,eq⟩ := TwoLeft.high_pair_distances band high free hq
  have p := of_exact (TwoLeft.counts v q).1 hu hv d
  have h0 := (TwoLeft.cut_iff.mpr band).1 0 (Nat.zero_le _)
  have len : 2+v+q = q+v+2 := by omega
  have l := m.witness h0 p len d
  have k := z.witness p len d r
  unfold B at l
  rw [Nat.add_mul] at l k
  rw [Nat.add_mul v 1 q,one_mul] at k
  omega

/-- Paper II 5.1(a) gives the lower bounds needed for separated allowed gaps. -/
theorem separated_excess (h0 : 0 ∉ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sep : ∀ i, i < b → i ∉ K → i+1 ∈ K) (m : DiameterExcess K (a+b+1) e)
    (z : PairExcess K (a+b+1) δ) :
    ((a*(b+1) : ℕ) : ℤ) - b ≤ e ∧ 2*((a*(b+1) : ℕ) : ℤ) - 2*b ≤ δ := by
  obtain ⟨hu,hv,d,r⟩ := OneRight.one_right_distances a b ha hb h0 sep
  have con : Content a b 1 (OneRight.startWord a b) := by
    simp [OneRight.startWord,Content,Packing.copies,List.count_replicate]
  have h := of_exact con hu hv d
  have l := m.witness h0 h rfl d
  have k := z.witness h rfl d r
  unfold B at l
  rw [Nat.mul_assoc 2 a,Nat.mul_succ a b] at l k
  rw [Nat.mul_succ a b]
  omega

/-- If A=[0,s] with s≥1, the three-particle family forces a linear pair excess. -/
theorem interval_lower (init : TwoRight.Initial K s) (hs : 1 ≤ s)
    (z : PairExcess K (n+s+3) δ) : (2*n : ℕ) ≤ δ := by
  obtain ⟨hu,hv⟩ := TwoRight.main_endpoints init n
  obtain ⟨d,r,_⟩ := TwoRight.two_right_distances init hs n
  have con : Content 1 (n+s) 2 (TwoRight.source n s 0) := by
    simp [TwoRight.source,TwoRight.pad,Content,List.count_replicate]
  have k := z.witness (of_exact con hu hv d) (by omega : 1+(n+s)+2=n+s+3) d r
  omega

/-- In the absence of any consecutive pair, both maximum excesses are at
least n²/16 for every n ≥ 3. No asymptotic choice of contents is assumed. -/
theorem quadratic_lower (h0 : 0 ∉ K) (sep : ∀ i, i ∉ K → i+1 ∈ K)
    (hn : 3 ≤ n) (m : DiameterExcess K n e) (z : PairExcess K n δ) :
    ((n^2 : ℕ) : ℤ) ≤ 16*e ∧ ((n^2 : ℕ) : ℤ) ≤ 16*δ := by
  let b := (n-1)/2
  let a := n-b-1
  have len : a+b+1 = n := by unfold a b; omega
  have hb : 1 ≤ b := by unfold b; omega
  have le : b ≤ a := by unfold a b; omega
  have t := separated_excess h0 (hb.trans le) hb (fun i _ => sep i)
    (len.symm ▸ m) (len.symm ▸ z)
  have large := Nat.mul_le_mul_right (b+1) le
  rw [Nat.mul_succ b b] at large
  have hi : n^2 ≤ 16*(b*b) := by
    have nb : n ≤ 4*b := by unfold b; omega
    exact (Nat.pow_le_pow_left nb 2).trans_eq (by ring)
  omega

end Metrics
