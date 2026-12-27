import ForbiddenGaps.MinorityMax

/-!
# Both linear orders at bounded minority, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Counting
variable {m : ℕ} {D Δ : ℤ}

/-- If one is forbidden, the least allowed consecutive pair begins at
a positive b no greater than p. All smaller allowed gaps are separated. -/
theorem first_pair (r : Rules K p) (h1 : 1 ∈ K) :
    ∃ b, 1 ≤ b ∧ b ≤ p ∧ b ∉ K ∧ b+1 ∉ K ∧
      ∀ i, i < b → i ∉ K → i+1 ∈ K := by
  classical
  have ex : ∃ i : ℕ, i ∉ K ∧ i+1 ∉ K := ⟨p,r.middle,r.high⟩
  have s := Nat.find_spec ex
  have pos : 1 ≤ Nat.find ex := by
    by_contra h
    have z : Nat.find ex = 0 := by omega
    rw [z] at s
    exact s.2 h1
  refine ⟨Nat.find ex,pos,Nat.find_min' ex ⟨r.middle,r.high⟩,s.1,s.2,?_⟩
  intro i l hi
  by_contra bad
  exact (Nat.find_min ex l) ⟨hi,bad⟩

/-- The one-R pair of Proposition 5.1(a) belongs to every nontrivial
minority range and witnesses the stated diameter excess. -/
theorem witness {a b : ℕ} (h0 : 0 ∉ K) (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sep : ∀ i, i < b → i ∉ K → i+1 ∈ K) (w : RestrictedDiameter K m (a+b+1) D) :
    ((a*(b+1) : ℕ) : ℤ) - b ≤ D := by
  obtain ⟨hu,hv,d,_⟩ := OneRight.one_right_distances a b ha hb h0 sep
  have con : Content a b 1 (OneRight.startWord a b) := by
    simp [OneRight.startWord,Content,copies,List.count_replicate]
  have h := of_exact con hu hv d
  obtain ⟨k,diam⟩ := diameter_exists h0 a b 1
  have l := diam.2 _ h
  dsimp only at l
  rw [distance_eq d] at l
  have e : (k : ℤ) - B a b 1 ≤ D := w.2 ⟨a,b,1,k,rfl,by omega,by omega,diam,rfl⟩
  unfold B at e
  rw [Nat.mul_assoc 2 a] at l
  rw [Nat.mul_succ]
  rw [Nat.mul_succ a b] at l
  omega

/-- For every n at least p+4 the diameter excess is at least n.
The threshold leaves at least three L's in the witnessing content. -/
theorem lower (r : Rules K p) (h1 : 1 ∈ K) (hm : 1 ≤ m) (hn : p+4 ≤ n)
    (d : RestrictedDiameter K m n D) : (n : ℤ) ≤ D := by
  obtain ⟨b,hb,le,_,_,sep⟩ := first_pair r h1
  let a := n-b-1
  have ha : 3 ≤ a := by unfold a; omega
  have len : a+b+1 = n := by unfold a; omega
  have t := witness r.zero hm (show 1 ≤ a by omega) hb sep (len.symm ▸ d)
  have l := Nat.mul_le_mul_right b ha
  rw [Nat.mul_succ] at t
  omega

/-- Paper II, Theorem A.2, second assertion. Both restricted maxima
exist and are of order n, with explicit threshold and constants. -/
theorem minority_orders (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K) (h1 : 1 ∈ K)
    (hm : 1 ≤ m) (hn : p+4 ≤ n) :
    ∃ D Δ : ℤ, RestrictedDiameter K m n D ∧ RestrictedPair K m n Δ ∧
      (n : ℤ) ≤ D ∧ D ≤ Δ ∧ Δ ≤ (((24*p+380)*m*n : ℕ) : ℤ) := by
  have r : Rules K p := ⟨h0,hp,hs⟩
  obtain ⟨⟨D,d⟩,⟨Δ,q⟩⟩ := maxima h0 hm (show 2 ≤ n by omega)
  exact ⟨D,Δ,d,q,lower r h1 hm hn d,compare d q,upper r q⟩

end Park
