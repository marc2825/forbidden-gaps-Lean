import ForbiddenGaps.EndStep

/-!
# Transport of an exposed LLRR in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- The final sweep of Lemma A.3. Once Q is available, a linear
number of legal swaps brings it to the left edge. The rate is uniform
in the rule and depends only on the allowed pair. -/
theorem carry (r : Rules K p) (g : Admissible K (a ++ Q)) :
    ∃ v, Budget K (a ++ Q) (Q ++ v) (sweepRate p*a.length) := by
  induction n : a.length using Nat.strong_induction_on generalizing a with
  | h n ih =>
    subst n
    by_cases pos : 0 < a.length
    · by_cases m : L ∈ a
      · obtain ⟨x,y,rfl,cut,yp,part⟩ := split_last m
        rw [List.append_assoc] at g
        obtain ⟨t,free,d⟩ := cross_part r yp part (suffix_good g)
        have left : Pile.Left K x := ⟨prefix_good g,cut⟩
        have move : Budget K (x ++ (y ++ Q)) ((x ++ Q) ++ t) (sweepRate p*y.length) := by
          simpa only [List.append_assoc] using d.left left
        obtain ⟨v,path⟩ := ih x.length (by simp [yp]) (a := x)
          (prefix_good (move.good g)) rfl
        refine ⟨v ++ t,?_⟩
        rw [List.length_append,Nat.mul_add,Nat.add_comm (sweepRate p*x.length)]
        simpa only [List.append_assoc] using move.join (path.right free)
      exact ⟨a,pure_cost r (.inl m) pos g⟩
    have e : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    exact ⟨[],by simpa using Budget.stay K Q⟩

/-- Transport an exposed Q at any free right cut. The entire suffix
beyond this cut is retained during the transport. -/
theorem carry_in_context (r : Rules K p) (g : Admissible K (a ++ Q ++ b))
    (cut : first b ≠ some R) :
    ∃ v, Budget K (a ++ Q ++ b) (Q ++ v ++ b) ((336*p+5348)*a.length) := by
  obtain ⟨v,h⟩ := carry r (prefix_good g)
  rw [show 336*p+5348 = sweepRate p by unfold sweepRate price; omega]
  exact ⟨v,h.right ⟨suffix_good g,cut⟩⟩

end Park
