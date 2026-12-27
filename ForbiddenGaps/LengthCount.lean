import ForbiddenGaps.BandBounds

/-!
# Components at a fixed total word length (Paper I, Corollary 1.3(a))

This graph includes every content of length n. Reachability preserves the
three counts, so the ordinary double sum is an exact disjoint enumeration.
-/
namespace Counting
open Words Words.Letter Finset
variable {K : Set ℕ} {a b c i j k n : ℕ} {S : Set Word}

/-- The fixed-content formula, with the missing-species case included. -/
noncomputable def number (K : Set ℕ) (a b c : ℕ) :=
  if a*c = 0 then 1 else 1 + beta K b + ∑ j ∈ range (min a c), jamCoeff K j b

/-- The coefficient c_n defined as a triangular sum over contents. -/
noncomputable def total (K : Set ℕ) (n : ℕ) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), number K a b (n-a-b)

/-- The graph on all admissible words of length n, with no restriction on content. -/
def LengthComponent (K : Set ℕ) (n : ℕ) (S : Set Word) :=
  ∃ u, u.length = n ∧ Admissible K u ∧
    ∀ v, v ∈ S ↔ v.length = n ∧ Admissible K v ∧ Reach (Admissible K) u v

/-- All three-letter words have length equal to the sum of the populations. -/
theorem three_counts (w : Word) : w.count L + w.count o + w.count R = w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

/-- All branches of the component formula count the same graph definition. -/
theorem number_correct (h0 : 0 ∉ K) (a b c : ℕ) :
    Sized (IsComponent K a b c) (number K a b c) := by
  rw [number]
  split_ifs with z
  · exact count_absent h0 z b
  · have nz : ¬ (a = 0 ∨ c = 0) := fun h => z (Nat.mul_eq_zero.mpr h)
    exact count_components h0 (by omega) (by omega) b

/-- A nonempty component determines all three population counts uniquely. -/
theorem same_content (p : IsComponent K a b c S) (q : IsComponent K i j k S) :
    a = i ∧ b = j ∧ c = k := by
  obtain ⟨u,cu,hu,e⟩ := p
  obtain ⟨v,_,_,f⟩ := q
  have mem := (e u).mpr ⟨cu,hu,Relation.ReflTransGen.refl⟩
  have ci := ((f u).mp mem).1
  unfold Content at cu ci
  omega

/-- The components of the length graph are the disjoint union over feasible contents. -/
theorem length_iff :
    LengthComponent K n S ↔
      ∃ a < n+1, ∃ b < n-a+1, IsComponent K a b (n-a-b) S := by
  constructor
  · rintro ⟨u,len,hu,h⟩
    have sizes := three_counts u
    refine ⟨u.count L,by omega,u.count o,by omega,u,⟨rfl,rfl,by omega⟩,hu,?_⟩
    intro v
    rw [h]
    constructor
    · rintro ⟨_,hv,p⟩
      refine ⟨?_,hv,p⟩
      unfold Content
      rw [← p.count_eq,← p.count_eq,← p.count_eq]
      omega
    · rintro ⟨_,hv,p⟩
      exact ⟨p.perm.length_eq.symm.trans len,hv,p⟩
  · rintro ⟨a,ha,b,hb,u,cu,hu,h⟩
    have sizes := three_counts u
    unfold Content at cu
    have len : u.length = n := by omega
    refine ⟨u,len,hu,fun v => ?_⟩
    rw [h]
    constructor
    · rintro ⟨_,hv,p⟩
      exact ⟨p.perm.length_eq.symm.trans len,hv,p⟩
    · rintro ⟨_,hv,p⟩
      refine ⟨?_,hv,p⟩
      unfold Content
      rw [← p.count_eq,← p.count_eq,← p.count_eq]
      exact cu

/-- The triangular sum counts actual components in the length graph. -/
theorem total_correct (h0 : 0 ∉ K) (n : ℕ) : Sized (LengthComponent K n) (total K n) := by
  unfold total
  have layers (a : ℕ) := Sized.range
    (fun b => IsComponent K a b (n-a-b)) (fun b => number K a b (n-a-b))
    (n := n-a+1) (fun b _ => number_correct h0 _ _ _)
    (fun _ _ _ x y => (same_content x y).2.1)
  have joined := Sized.range (fun a S => ∃ b < n-a+1, IsComponent K a b (n-a-b) S)
    (fun a => ∑ b ∈ range (n-a+1), number K a b (n-a-b)) (n := n+1)
    (fun a _ => layers a)
    (by rintro i j s ⟨_,_,p⟩ ⟨_,_,q⟩; exact (same_content p q).1)
  exact joined.congr (fun _ => length_iff.symm)

/-- Each term of the sum is linearly bounded by the vacancy budget plus one. -/
theorem linear (h0 : 0 ∉ K) (none : NoIso K) (a b c : ℕ) : number K a b c ≤ b+1 := by
  rw [number]
  split_ifs
  · omega
  · simp only [jam_zero none,sum_const_zero,add_zero]
    have := beta_le h0 b
    omega

/-- An explicit uniform upper bound for a finite sum of naturals. -/
theorem sum_bound (f : ℕ → ℕ) (h : ∀ i < n, f i ≤ k) : ∑ i ∈ range n, f i ≤ n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- Paper I, Corollary 1.3(a). The explicit bound c_n ≤ (n+1)^3 also holds at n=0. -/
theorem total_cubic (h0 : 0 ∉ K) (none : NoIso K) (n : ℕ) :
    total K n ≤ (n+1)^3 := by
  unfold total
  rw [show (n+1)^3 = (n+1)*((n+1)*(n+1)) by simp [pow_succ,Nat.mul_assoc]]
  apply sum_bound
  intro a _
  refine (sum_bound _ (k := n+1) ?_).trans
    (Nat.mul_le_mul_right (n+1) (show n-a+1 ≤ n+1 by omega))
  intro b hb
  exact (linear h0 none _ _ _).trans (by omega)

/-- A concrete big-O witness, with constant 8 and threshold 1. -/
theorem total_bigO (h0 : 0 ∉ K) (none : NoIso K) (hn : 1 ≤ n) :
    total K n ≤ 8*n^3 := by
  refine (total_cubic h0 none n).trans ?_
  rw [show (8:ℕ) = 2^3 by decide,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) 3

end Counting
