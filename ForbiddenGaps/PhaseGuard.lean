import ForbiddenGaps.ActivePhase

/-!
# What survives the first phase

When no adjacent inversion involves R, each R is in the correct order
relative to all following vacancies or all following Ls. The alternative
can depend on the occurrence. Every later inversion removal preserves it.
An order parameter lets the same proof cover preceding occurrences.
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

variable {r : ℕ → ℕ → Prop}

/-- The labels of equal letters are ordered by r. -/
def Within (c : ℕ → Letter) (r : ℕ → ℕ → Prop) (xs : List ℕ) :=
  xs.Pairwise (fun x y => c x = c y → r x y)

/-- All later occurrences of the specified letter are ordered after x. -/
def Later (c : ℕ → Letter) (r : ℕ → ℕ → Prop) (x : ℕ) (B : Letter) (xs : List ℕ) :=
  ∀ y ∈ xs, c y = B → r x y

/-- At every R, either all later vacancies or all later Ls respect the order. -/
def Guard (c : ℕ → Letter) (r : ℕ → ℕ → Prop) : List ℕ → Prop
  | [] => True
  | x :: xs => (c x = R → Later c r x o xs ∨ Later c r x L xs) ∧ Guard c r xs

/-- Quietness passes to a suffix with the first letter removed. -/
theorem Quiet.tail (h : Quiet c r A (x::xs)) : Quiet c r A xs :=
  fun p _ _ _ e => h (x::p) _ _ _ (by rw [e]; rfl)

/-- When the next label is ordered after x, extend the bound on a later letter. -/
theorem Later.extend (tr : ∀ a b d, r a b → r b d → r a d)
    (e : r x y) (h : Later c r y B xs) : Later c r x B (y::xs) := by
  intro z hz eq
  rcases List.mem_cons.mp hz with rfl|m
  · exact e
  · exact tr _ _ _ e (h z m eq)

/-- The first later non-R determines which side of the alternative holds. -/
theorem guard_of_quiet (tr : ∀ a b d, r a b → r b d → r a d)
    (s : Within c r xs) (q : Quiet c r R xs) : Guard c r xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have t : Within c r xs := (List.pairwise_cons.mp s).2
    have g := ih t q.tail
    refine ⟨fun hx => ?_,g⟩
    cases xs with
    | nil => left; simp [Later]
    | cons y ys =>
      have e : r x y := q [] x y ys rfl (.inl hx)
      have h : Later c r y (c y) ys :=
        fun z m eq => (List.pairwise_cons.mp t).1 z m eq.symm
      have v := h.extend tr e
      cases f : c y with
      | L => right; rwa [f] at v
      | o => left; rwa [f] at v
      | R =>
        obtain h|h := g.1 f
        · exact .inl (h.extend tr e)
        · exact .inr (h.extend tr e)

/-- Permuting the suffix leaves a fixed label's comparison test unchanged. -/
theorem Later.perm (h : Later c r x A xs) (p : xs.Perm ys) : Later c r x A ys :=
  fun y m => h y (p.mem_iff.mpr m)

/-- Crossing a label in the correct direction preserves both possible comparisons. -/
theorem guard_swap (p t : List ℕ) (e : r y x) (g : Guard c r (p ++ x :: y :: t)) :
    Guard c r (p ++ y :: x :: t) := by
  induction p with
  | nil =>
    change Guard c r (x :: y :: t) at g
    obtain ⟨a,b,h⟩ := g
    have add (A) (u : Later c r y A t) : Later c r y A (x::t) := by
      intro z m eq
      rcases List.mem_cons.mp m with rfl|v
      · exact e
      · exact u z v eq
    have rem (A) (u : Later c r x A (y::t)) : Later c r x A t :=
      fun z m => u z (List.mem_cons_of_mem _ m)
    exact ⟨fun f => (b f).imp (add o) (add L),fun f => (a f).imp (rem o) (rem L),h⟩
  | cons z p ih =>
    obtain ⟨a,h⟩ := g
    have perm := List.Perm.append_left p (List.Perm.swap y x t)
    exact ⟨fun f => (a f).imp (fun h => h.perm perm) (fun h => h.perm perm),ih h⟩

/-- The second phase preserves the forward alternative. -/
theorem Phase.guard (p : Phase c A xs ys n) (g : Guard c (· ≤ ·) xs) :
    Guard c (· ≤ ·) ys := by
  induction p with
  | stop => exact g
  | @step p t _ _ _ _ h _ _ _ ih => exact ih (guard_swap p t h.le g)

end Passage
