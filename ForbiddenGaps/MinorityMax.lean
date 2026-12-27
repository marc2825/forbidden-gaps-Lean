import ForbiddenGaps.MinorityBound

/-!
# Restricted maxima in the second assertion of Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Counting
variable {m : ℕ} {x : Word × Word} {D Δ : ℤ}

/-- Main pairs with the minority between one and m, inclusively. -/
def RangePair (K : Set ℕ) (m n : ℕ) (x : Word × Word) :=
  AtLength K n x ∧ 1 ≤ min (x.1.count L) (x.1.count R) ∧
    min (x.1.count L) (x.1.count R) ≤ m

/-- Maximum pair excess with the manuscript's minority restriction. -/
def RestrictedPair (K : Set ℕ) (m n : ℕ) (Δ : ℤ) :=
  Peak (RangePair K m n) (fun x => (distance (edges K) x.1 x.2 : ℤ) - distance Swap x.1 x.2) Δ

/-- Maximum diameter excess over the restricted contents. For each
content, the inner maximum is the full main-component diameter. -/
def RestrictedDiameter (K : Set ℕ) (m n : ℕ) (D : ℤ) :=
  IsGreatest {z | ∃ a b c d, a+b+c = n ∧ 1 ≤ min a c ∧ min a c ≤ m ∧
    Diameter K a b c d ∧ z = (d : ℤ) - B a b c} D

/-- Embed a fixed-content pair into the restricted domain. -/
theorem in_range {a b : ℕ} (h : Pair K a b c x) (len : a+b+c = n)
    (lo : 1 ≤ min a c) (hi : min a c ≤ m) : RangePair K m n x := by
  refine ⟨h.at_length len,?_⟩
  rw [h.1.1,h.1.2.2]
  exact ⟨lo,hi⟩

/-- The restricted domain is finite and nonempty from length two on. -/
theorem peak (h0 : 0 ∉ K) (hm : 1 ≤ m) (hn : 2 ≤ n) (f : Word × Word → ℤ) :
    ∃ e, Peak (RangePair K m n) f e := by
  obtain ⟨u,h⟩ := pair_exists h0 1 (n-2) 1
  apply peak_exists _ ⟨u,in_range h (by omega) (by decide) (by omega)⟩
  apply finite_pairs n
  intro p hp
  exact ⟨hp.1.1,hp.1.2.2.2.length_eq.symm.trans hp.1.1⟩

/-- Both restricted maxima are attained, including the outer maximum
over contents for the diameter statistic. -/
theorem maxima (h0 : 0 ∉ K) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (∃ D, RestrictedDiameter K m n D) ∧ (∃ Δ, RestrictedPair K m n Δ) := by
  refine ⟨?_,peak h0 hm hn _⟩
  let f := fun x : Word × Word => (distance (edges K) x.1 x.2 : ℤ) - baseline x
  obtain ⟨_,⟨p,hp,rfl⟩,hi⟩ := peak h0 hm hn f
  have bound (a b c d : ℕ) (len : a+b+c = n) (l : 1 ≤ min a c) (r : min a c ≤ m)
      (diam : Diameter K a b c d) : (d : ℤ) - B a b c ≤ f p := by
    obtain ⟨z,hz,rfl⟩ := diam.1
    have h := hi z (in_range hz len l r)
    unfold f at h ⊢
    rwa [baseline_eq hz] at h
  refine ⟨f p,?_,?_⟩
  · let a := p.1.count L
    let b := p.1.count o
    let c := p.1.count R
    have h : Pair K a b c p := ⟨⟨rfl,rfl,rfl⟩,hp.1.2⟩
    have len := (word_length h.1).symm.trans hp.1.1
    obtain ⟨d,diam⟩ := diameter_exists h0 a b c
    refine ⟨a,b,c,d,len,hp.2.1,hp.2.2,diam,le_antisymm ?_
      (bound _ _ _ _ len hp.2.1 hp.2.2 diam)⟩
    unfold f
    rw [baseline_eq h]
    have le : distance (edges K) p.1 p.2 ≤ d := diam.2 p h
    omega
  · rintro _ ⟨a,b,c,d,len,l,r,diam,rfl⟩
    exact bound _ _ _ _ len l r diam

/-- A content attaining the restricted diameter excess supplies a
candidate for the restricted pair excess. -/
theorem compare (d : RestrictedDiameter K m n D) (q : RestrictedPair K m n Δ) :
    D ≤ Δ := by
  obtain ⟨a,b,c,k,len,l,r,w,eq⟩ := d.1
  obtain ⟨p,h,rfl⟩ := w.1
  have hi := q.2 p (in_range h len l r)
  have le := ambient_le h.1 (content_step h.1 h.2.2.2)
  dsimp only at eq hi
  omega

/-- The restricted pair maximum is bounded by a linear function of n,
uniform in K and linear in m. -/
theorem upper (r : Rules K p) (q : RestrictedPair K m n Δ) :
    Δ ≤ (((24*p+380)*m*n : ℕ) : ℤ) := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := q.1
  obtain ⟨⟨len,hu,hv,perm⟩,_,hi⟩ := h
  have d := corollary_A_4 r.zero r.middle r.high hu hv perm
  dsimp only at hi len d ⊢
  rw [len] at d
  have e := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (24*p+380) hi)
  omega

end Park
