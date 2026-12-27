import ForbiddenGaps.DistanceCells
import ForbiddenGaps.DistanceLow
import ForbiddenGaps.BankUniform

/-!
# Paper II, the constants and the distance convention in Section 4

Access and transport use the respective full lengths in the manuscript.
The final bound also treats p=0 and p=1 via the low-gap theorem.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Stocks Passage Symmetry

/-- Lemma 4.4. Both end words together have the printed inventory.
The unused particles and vacancies are certified on the same witness
as the access path, whose coefficient depends only on p. -/
theorem lemma_4_4 (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K)
    (g : Main K u) (l : 2*p+25 ≤ u.count L) (b : 6*p+4 ≤ u.count o)
    (r : 2*p+25 ≤ u.count R) :
    Content (2*p+23) (6*p+4) (2*p+23) (F p ++ sigma (F p)) ∧
    ∃ z, Admissible K z ∧ 2 ≤ z.count L ∧ 2 ≤ z.count R ∧
      z.count o + (6*p+4) = u.count o ∧
      Budget K u (wrap p z) ((19683*p^2+237854*p+810391)*u.length) := by
  have d := Convoy.middle ⟨h0,mid,high⟩ g ⟨l,b,r⟩
  rw [Convoy.access_polynomial] at d
  exact ⟨by simpa [Content,wrap] using Stocks.counts p [],d⟩

/-- Lemma 4.6. Even at distance zero we retain an actual path in
addition to the bound for the graph metric. -/
theorem lemma_4_6 (hp : 2 ≤ p) (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K)
    (q : u.Perm v) (e : ∃ X : Letter, erase X u = erase X v)
    (g : Admissible K (wrap p u)) (h : Admissible K (wrap p v)) :
    Reach (Admissible K) (wrap p u) (wrap p v) ∧
    distance (edges K) (wrap p u) (wrap p v) ≤ distance Swap u v +
      (62136*p^2 + 538754*p + 904826)*(wrap p u).length := by
  have d := Bank.transport hp h0 mid high q e g h
  have cost := d.bound
  obtain ⟨_,_,s⟩ := d
  exact ⟨s.reach,cost⟩

/-- Theorem 4.7 with a common formula for C_p, also for witnesses
starting at zero or one. The coefficient is independent of K. -/
theorem theorem_4_7 (p : ℕ) (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K)
    (g : Main K u) (h : Main K v) (q : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v + 1352000*(p+1)^2*u.length := by
  by_cases hp : 2 ≤ p
  · exact Bank.quadratic_coefficient hp h0 mid high g h q
  have h1 : 1 ∉ K := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
    · exact high
    · exact mid
  have d := (theorem_C_3 h0 h1).2.2 u v g h q
  have e : 44 ≤ 1352000*(p+1)^2 := by
    have t : 1^2 ≤ (p+1)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact d.trans (Nat.add_le_add_left (Nat.mul_le_mul_right u.length e) _)

/-- The two positive-gap regimes share a single statement in signed
excess notation, with a zero lower bound witnessed by ambient minimality. -/
theorem pair_excess (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K)
    (pair : Pair K a b c (u,v)) :
    let e := (distance (edges K) u v : ℤ) - distance Swap u v
    0 ≤ e ∧ e ≤ ↑(1352000*(p+1)^2*(a+b+c) : ℕ) := by
  obtain ⟨con,g,h,q⟩ := pair
  have up := theorem_4_7 p h0 mid high g h q
  rw [word_length con] at up
  obtain ⟨x,y⟩ := pair_exact h0 g h q
  have low := y.2 _ (x.1.mono (fun _ _ e => e.2.2))
  dsimp only at up low ⊢
  omega

end PaperII
