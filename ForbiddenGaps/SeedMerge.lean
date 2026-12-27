import ForbiddenGaps.SeedBorrow

/-!
# One left merge at a short run, Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- A merge at a short left run costs two units. It increases the
number of preceding L's in the run, or reaches the absolute left edge. -/
theorem merge (r : Rules K p) (cx : Cut x) (ne : x ≠ []) (small : a.count L ≤ 1)
    (g : Admissible K (x ++ a ++ L :: R :: t)) :
    ∃ y z b, Cut y ∧ R ∉ z ∧ (y = [] ∨ a.count L < z.count L) ∧
      first b = some R ∧ Pay K p (x ++ a ++ L :: R :: t) (y ++ z ++ L :: R :: b) 2 := by
  obtain ⟨y,d,s,rfl,cut,nd,ns,gain⟩ := previous cx ne
  obtain ⟨v,w,rfl,nv,f⟩ := run t
  let u := (s ++ a) ++ L :: R :: v
  let pre := (y ++ d) ++ [R]
  have e : ((y ++ d) ++ R :: s) ++ a ++ L :: R :: (v ++ w) = pre ++ u ++ w := by
    simp [pre,u]
  rw [e] at g ⊢
  have fx : Pile.Left K pre := ⟨prefix_good (prefix_good g),by simp [pre,last]⟩
  have fw : Pile.Right K w := ⟨suffix_good g,f⟩
  have c : u.count L = a.count L + 1 := by
    simp [u,List.count_eq_zero.mpr ns,List.count_eq_zero.mpr nv]
  obtain ⟨q,h⟩ := take_pair r (suffix_good (prefix_good g)) ⟨s ++ a,v,rfl⟩ c small
  have h₁ : Pay K p (pre ++ u ++ w)
      ((y ++ d) ++ R :: (copies L (a.count L) ++ L :: R :: (q ++ w))) 1 := by
    simpa [pre] using (h.left fx).right fw
  have h₂ := pass_pair r small (h₁.good g)
  refine ⟨y,d ++ copies L (a.count L),R :: (q ++ w),cut,by simp [nd,copies],
    ?_,rfl,by simpa using h₁.join h₂⟩
  rcases gain with hy|m
  · exact .inl hy
  exact .inr (by simp [copies,m])

end Seed

end Park
