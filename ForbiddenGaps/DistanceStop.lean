import ForbiddenGaps.DistanceItinerary

/-!
# Paper II, Lemma A.1 with a prescribed stopping prefix

The same vertex itinerary carries both the exact extra cost and the
stopped bound. The part of the path after the stopping time has no
height constraint.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Copies
variable {x y z : Mark} {l r f ρ : ℕ} {xs ys : List Mark}

/-- Concatenate two prescribed itineraries at their common mark. -/
theorem Labeled.append (t : Labeled K x xs y l r f) (w : Labeled K y ys z a b c) :
    Labeled K x (xs ++ ys) z (l+a) (r+b) (f+c) := by
  induction t with
  | nil => simpa
  | slide g e s _ ih =>
    simpa only [List.cons_append,Nat.add_right_comm _ _ a] using
      Labeled.slide g e s (ih w)
  | flip g e s _ ih =>
    simpa only [List.cons_append,Nat.add_right_comm _ _ b,Nat.add_right_comm _ _ c] using
      Labeled.flip g e s (ih w)

/-- All marks keep the same ordinal throughout the itinerary. -/
theorem Labeled.stable (t : Labeled K x xs y l r f) :
    ordinal x = ordinal y ∧ ∀ z ∈ xs, ordinal x = ordinal z := by
  induction t with
  | nil => exact ⟨rfl,by simp⟩
  | slide _ e _ _ ih | flip _ e _ _ ih =>
    have d := PaperII.stable e
    refine ⟨d.trans ih.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact d
    exact d.trans (ih.2 z h)

/-- The same vertex sequence, segmented at its flips. Only the last
segment can stop inside a longer geodesic. The endpoints suffice for
the height test by the intermediate-height theorem. -/
inductive Prefix (K : Set ℕ) (p : ℕ) : Mark → List Mark → Mark → ℕ → ℕ → ℕ → Prop
  | stop {x y : Mark} {xs : List Mark} {l : ℕ} (t : Labeled K x xs y l 0 0)
      (s : ShortPrefix K x.word y.word xs.length)
      (a : x.height ≤ p) (b : y.height ≤ p) : Prefix K p x xs y l 0 0
  | next {x y z w : Mark} {xs ys : List Mark} {l i a b f : ℕ}
      (t : Labeled K x xs y l 0 0)
      (s : ∀ n, Steps (Zero.SlideEdge K) x.word y.word n → xs.length ≤ n)
      (hx : x.height ≤ p) (hy : y.height ≤ p)
      (e : Move y z i) (h : Words.Flip y.word z.word)
      (r : Prefix K p z ys w a b f) : Prefix K p x (xs ++ z :: ys) w (l+a) (b+i) (f+1)

/-- Both the formal stop certificate and the full marked trace
describe this very list of vertices with the same four counts. -/
theorem Prefix.evidence (t : Prefix K p x xs y l r f) :
    Labeled K x xs y l r f ∧ Stopped K p x y xs.length l r f := by
  induction t with
  | stop t s a b => exact ⟨t,.finish t.trail s a b⟩
  | next t s a b e h _ ih =>
    have g := Words.Reach.prop t.trail.steps.reach t.trail.start
    refine ⟨?_,?_⟩
    · simpa using t.append (Labeled.flip g e h ih.1)
    · rw [List.length_append,List.length_cons]
      exact .next t.trail (ShortPrefix.full s) a b e h ih.2

/-- Lemma A.1, stopped form. The same lift that visits each required
word in order has the exact cost and the uniform upper bound. -/
theorem lemma_A_1_stopped (t : Prefix K p x xs y l r f) (hf : f ≤ m) (ρ : ℕ) :
    Visits K (x.expand ρ) (xs.map (fun z => z.expand ρ)) (y.expand ρ)
      (xs.length + ρ*(l+r)) ∧ ρ*(l+r) ≤ ρ*((m+1)*p+m) :=
  ⟨t.evidence.1.lift ρ,(Copies.lemma_A_1_stop t.evidence.2 hf ρ).2⟩

end PaperII
