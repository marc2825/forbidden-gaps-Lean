import ForbiddenGaps.DistanceOccurrence

/-!
# Lifting a prescribed path, Paper II, Lemma A.1

The vertex list is an input to the lifting theorem. Each expanded
vertex occurs in order, even on a path that revisits the same word.
No assumption of shortest paths is made in the first assertion.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Copies
variable {x y z : Mark} {l r f ρ : ℕ} {xs : List Mark} {ws : List Word}

/-- Every step of the specified word list is legal, including the
initial vertex when the list of subsequent vertices is empty. -/
inductive Walk (K : Set ℕ) : Word → List Word → Prop
  | nil (u : Word) (h : Admissible K u) : Walk K u []
  | cons {u v : Word} {l : List Word} (e : edges K u v)
      (t : Walk K v l) : Walk K u (v :: l)

/-- The successive marked words with counters for the slides and
flips involving this occurrence and for all flips. -/
inductive Labeled (K : Set ℕ) : Mark → List Mark → Mark → ℕ → ℕ → ℕ → Prop
  | nil (x : Mark) (h : Admissible K x.word) : Labeled K x [] x 0 0 0
  | slide {x y z : Mark} {xs : List Mark} {i l r f : ℕ} (g : Admissible K x.word)
      (e : Move x y i) (s : Slide x.word y.word) (t : Labeled K y xs z l r f) :
      Labeled K x (y :: xs) z (l+i) r f
  | flip {x y z : Mark} {xs : List Mark} {i l r f : ℕ} (g : Admissible K x.word)
      (e : Move x y i) (s : Words.Flip x.word y.word) (t : Labeled K y xs z l r f) :
      Labeled K x (y :: xs) z l (r+i) (f+1)

/-- Fix the successive unmarked vertices before selecting the copies.
Tracking preserves that exact list, without shortening or rerouting. -/
theorem label_walk (w : Walk K x.word ws) :
    ∃ xs y l r f, xs.map Mark.word = ws ∧ Labeled K x xs y l r f := by
  generalize e : x.word = u at w
  induction w generalizing x with
  | nil _ g =>
    subst_vars
    exact ⟨[],x,0,0,0,rfl,.nil x g⟩
  | cons h _ ih =>
    subst_vars
    obtain ⟨y,i,t,eq⟩ := track x h.2.2
    obtain ⟨ys,z,l,r,f,m,a⟩ := ih eq
    rcases swap_iff.mp t.swap with s | s
    · exact ⟨y :: ys,z,_,_,_,by simp [m,eq],.slide h.1 t s a⟩
    · exact ⟨y :: ys,z,_,_,_,by simp [m,eq],.flip h.1 t s a⟩

/-- Forget the internal list without changing any counter. -/
theorem Labeled.trail (h : Labeled K x xs y l r f) : Trail K x y xs.length l r f := by
  induction h with
  | nil _ g => exact .nil _ g
  | slide g e s _ ih => exact .slide g e s ih
  | flip g e s _ ih => exact .flip g e s ih

/-- A path visiting specified vertices in order. Each successive
piece has positive length, and their sum gives the entire length. -/
inductive Visits (K : Set ℕ) : Word → List Word → Word → ℕ → Prop
  | nil (u : Word) (g : Admissible K u) : Visits K u [] u 0
  | cons {u v w : Word} {ws : List Word} {i n : ℕ} (pos : 0 < i)
      (piece : Steps (edges K) u v i) (tail : Visits K v ws w n) :
      Visits K u (v :: ws) w (i+n)

/-- Concatenating the pieces yields a legal path of the recorded length. -/
theorem Visits.steps (h : Visits K u ws v n) : Steps (edges K) u v n := by
  induction h with
  | nil => exact .nil _
  | cons _ p _ ih => exact p.join ih

/-- The lifted path visits every expanded vertex in the prescribed
order. The cost records swaps, including the intermediate vertices
when another letter passes through the copies. -/
theorem Labeled.lift (h : Labeled K x xs y l r f) (ρ : ℕ) :
    Visits K (x.expand ρ) (xs.map (fun z => z.expand ρ)) (y.expand ρ)
      (xs.length + ρ*(l+r)) := by
  induction h with
  | nil x g =>
    simp only [List.map_nil,List.length_nil,Nat.add_zero,Nat.mul_zero]
    exact .nil _ (Mark.good g ρ)
  | slide g e _ t ih | flip g e _ t ih =>
    have piece := e.expand g t.trail.start ρ
    have h := Visits.cons (by omega) piece ih
    simp only [List.map_cons,List.length_cons,Nat.mul_add] at h ⊢
    convert h using 1
    omega

/-- Lemma A.1 for a specified vertex sequence. The exact length and
the entire itinerary are certified simultaneously. -/
theorem lemma_A_1 (w : Walk K x.word ws) (ρ : ℕ) :
    ∃ xs y l r f, xs.map Mark.word = ws ∧ Labeled K x xs y l r f ∧
      Visits K (x.expand ρ) (xs.map (fun z => z.expand ρ)) (y.expand ρ)
        (ws.length + ρ*(l+r)) := by
  obtain ⟨xs,y,l,r,f,h,t⟩ := label_walk w
  exact ⟨xs,y,l,r,f,h,t,by rw [← h,List.length_map]; exact t.lift ρ⟩

end PaperII
