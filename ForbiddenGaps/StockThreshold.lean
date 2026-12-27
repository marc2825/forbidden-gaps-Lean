import ForbiddenGaps.StockAccess

/-!
# Exact access thresholds and an explicit quadratic coefficient for Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- The access constant furnished by the two scans is quadratic
in p. This is an upper bound and carries no optimality claim. -/
theorem access_polynomial (p : ℕ) :
    accessRate p = 19683*p^2 + 237854*p + 810391 := by
  unfold accessRate toll pick charge fee
  ring

/-- The two prescribed ends alone already require the three
displayed quantities, regardless of any gap assumptions. -/
theorem necessary (h : Reach (Admissible K) u (wrap p v)) :
    2*p+23 ≤ u.count L ∧ 6*p+4 ≤ u.count o ∧ 2*p+23 ≤ u.count R := by
  obtain ⟨l,b,r⟩ := counts p v
  rw [h.count_eq L,h.count_eq o,h.count_eq R,l,b,r]
  omega

/-- Exact inventory criterion for reaching the two fixed ends from
a main word. The sufficiency proof includes the case of empty middle. -/
theorem access_iff (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K) (g : Main K u) :
    (∃ v, Reach (Admissible K) u (wrap p v)) ↔
    2*p+23 ≤ u.count L ∧ 6*p+4 ≤ u.count o ∧ 2*p+23 ≤ u.count R := by
  constructor
  · rintro ⟨v,f⟩
    exact necessary f
  rintro ⟨l,b,r⟩
  obtain ⟨v,_,_,d⟩ := access_exact ⟨h0,hp,hs⟩ g l b r
  exact ⟨v,d.reach⟩

/-- When all three demands are exact, the only possible output is
the concatenation FF′ with no intervening letters. -/
theorem exact_supply (rules : Rules K p) (g : Main K u)
    (con : Content (2*p+23) (6*p+4) (2*p+23) u) :
    Budget K u (F p ++ sigma (F p)) (accessRate p*u.length) := by
  have size := word_length con
  obtain ⟨l,b,r⟩ := con
  obtain ⟨v,d⟩ := access_exact rules g l.ge b.ge r.ge
  have len := d.perm.length_eq
  have target := (double rules.zero p).size
  simp only [wrap,List.length_append] at len target
  have emp : v = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [wrap,emp,List.append_nil] using d

end Convoy
