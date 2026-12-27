import ForbiddenGaps.StockChain
import ForbiddenGaps.StockScan

/-!
# Two scans for prescribed end words, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- Cost of h contact extractions, the joint scan of both ends
and the final scan of the reflected end alone. -/
def toll (p h M N : ℕ) := h*pick p + charge p M + charge p N

/-- Start with h contacts, collect the required vacancies and install
a prescribed front packet of h particles of each species. -/
theorem at_front (rules : Rules K p) (g : Main K u)
    (out : Packet K (h+2) (h+2) j z) (hl : h+2 ≤ u.count L)
    (hr : h+2 ≤ u.count R) (ho : j ≤ u.count o) :
    ∃ v, Budget K u (z ++ v) (((h+1)*pick p + charge p z.length)*u.length) := by
  obtain ⟨a,d⟩ := assemble (h := h) rules g hl hr
  rw [d.perm.count_eq o] at ho
  obtain ⟨v,f⟩ := sweep_left rules (chain_spec rules.zero (h+1)) out (Nat.zero_le _) ho
    (d.good g.1)
  rw [← d.perm.length_eq] at f
  rw [Nat.add_mul]
  exact ⟨v,d.join f⟩

/-- Keep the first end z fixed while sending the second end to
the right by reflection. The cost uses the original full length. -/
theorem separate_ends (rules : Rules K p) (left : Pile.Left K z)
    (pkt : Packet K (l+2) (r+1) j x) (g : Admissible K ((z ++ sigma x) ++ u)) :
    ∃ v, Budget K ((z ++ sigma x) ++ u) (z ++ v ++ sigma x)
      (charge p x.length*((z ++ sigma x) ++ u).length) := by
  rw [List.append_assoc] at g ⊢
  obtain ⟨v,d⟩ := sweep_right rules pkt (suffix_good g)
  refine ⟨v,?_⟩
  rw [List.append_assoc z v]
  exact (d.left left).weaken (Nat.mul_le_mul_left _ (by simp))

/-- General balanced access. The two ends z and σ(x) need h+2
particles of each species in total. The construction needs
no extra particles or vacancies. -/
theorem fixed (rules : Rules K p) (g : Main K u) (left : Pile.Left K z)
    (pkt : Packet K (l+2) (r+1) i x)
    (out : Packet K (h+2) (h+2) j (z ++ sigma x))
    (hl : h+2 ≤ u.count L) (hr : h+2 ≤ u.count R) (ho : j ≤ u.count o) :
    ∃ v, Budget K u (z ++ v ++ sigma x)
      (toll p (h+1) (z ++ sigma x).length x.length*u.length) := by
  obtain ⟨w,d⟩ := at_front rules g out hl hr ho
  obtain ⟨v,f⟩ := separate_ends rules left pkt (d.good g.1)
  rw [← d.perm.length_eq] at f
  rw [toll,Nat.add_mul]
  exact ⟨v,d.join f⟩

end Convoy
