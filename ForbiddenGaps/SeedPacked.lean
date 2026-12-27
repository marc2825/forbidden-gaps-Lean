import ForbiddenGaps.SeedRuns

/-!
# Exposing Q when both runs are long, Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- The two reverse flips that expose Q are legal whenever the next
particle is either free or an adjacent R. -/
theorem open_block (r : Rules K p) (g : Admissible K (a ++ L :: L :: L :: R :: R :: t))
    (f : first t ≠ some R ∨ ∃ b, t = R :: b) :
    Goal K p (a ++ L :: L :: L :: R :: R :: t) 8 := by
  have ga : Admissible K a := prefix_good g
  have gt := tail_good (tail_good (tail_good (tail_good (tail_good (suffix_good g)))))
  have l : Admissible K (L :: t) := by
    rcases f with h | ⟨b,rfl⟩
    · exact (admissible_append [L] t).mpr
        ⟨left_good (by simp),gt,fun _ d => (h d).elim⟩
    exact (Flip.admissible_LR [] b).mpr ⟨admissible_nil,r.zero,tail_good gt⟩
  have d : Admissible K ((a ++ Q) ++ L :: t) := by
    rw [List.append_assoc]
    exact (admissible_append _ _).mpr ⟨ga,(q_main r l).1,fun _ e => by simp [Q] at e⟩
  have one := up (a := a ++ [L,L,R]) (b := t) r (by simpa [Q] using d)
  have two := up (a := a ++ [L,L]) (b := R :: t) r (by simpa using one.good (by simpa [Q] using d))
  have rev : Budget K ((a ++ Q) ++ L :: t) (a ++ L :: L :: L :: R :: R :: t) 2 := by
    simp only [List.append_assoc,List.cons_append,List.nil_append,Q] at one two ⊢
    exact one.join two
  exact (short p rev.symm le_rfl (by simp)).thenGoal (exposed r d (by simp))

/-- Gather the last two L's before the contact without displacing
the contact itself. The entire right side is fixed. -/
theorem gather_left (r : Rules K p) (ha : R ∉ a) (many : 2 ≤ a.count L)
    (fx : last x ≠ some L) (g : Admissible K (x ++ a ++ L :: R :: t)) :
    ∃ v, Pay K p (x ++ a ++ L :: R :: t) (v ++ L :: L :: L :: R :: t) 1 := by
  have fit : Fits [L,L] a := by intro z; cases z <;> simp; omega
  obtain ⟨v,d⟩ := back fit (by decide)
  have y := ((binary_pay r (.inr ha) d).left ⟨prefix_good (prefix_good g),fx⟩).right
    (after_L (suffix_good g))
  exact ⟨x ++ v,by simpa using y⟩

/-- With three L's in the left run and two R's in the right run,
two gatherings and two flips expose Q with a free right cut. -/
theorem long_runs (r : Rules K p) (ha : R ∉ a) (many : 2 ≤ a.count L)
    (fx : last x ≠ some L) (g : Admissible K (x ++ a ++ L :: R :: t))
    (h : first t = some R) : Goal K p (x ++ a ++ L :: R :: t) 10 := by
  obtain ⟨v,d⟩ := gather_left r ha many fx g
  have e : Admissible K ((v ++ [L,L,L,R]) ++ t) := by simpa using d.good g
  obtain ⟨z,f,w⟩ := gather_right r (suffix_good e) h
  have cut : Pile.Left K (v ++ [L,L,L,R]) := ⟨prefix_good e,by rw [last_append]; simp [last]⟩
  have y : Pay K p (v ++ L :: L :: L :: R :: t) (v ++ L :: L :: L :: R :: R :: z) 1 := by
    simpa using w.left cut
  exact (d.join y).thenGoal (open_block r ((d.join y).good g) f)

end Seed

end Park
