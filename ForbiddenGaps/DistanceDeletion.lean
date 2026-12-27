import ForbiddenGaps.LinearGapOne

/-!
# Paper II, Lemma C.2 and the fixed-content convention

The unrestricted distance D is defined in the paper for two words of
the same content. For the deletion hypothesis alone we prove the exact
missing condition and give an explicit obstruction in both directions.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Passage Sweep Cleaning Symmetry
variable {X Y : Letter}

/-- Deleting X leaves every count of a different letter unchanged. -/
theorem retained (h : Y ≠ X) (u : Word) : (erase X u).count Y = u.count Y := by
  induction u with
  | nil => rfl
  | cons z t ih =>
    by_cases e : z = X
    · subst z
      simp [erase,Ne.symm h,h] at ih ⊢
    · simp [erase,e,List.count_cons] at ih ⊢
      rw [ih]

/-- Equal projections can be completed to the same content exactly
when the two deleted counts agree. -/
theorem projection_content (h : erase X u = erase X v) :
    u.Perm v ↔ u.count X = v.count X := by
  refine ⟨fun q => q.count_eq X,?_⟩
  intro eq
  apply List.perm_iff_count.mpr
  intro y
  by_cases e : y = X
  · rwa [e]
  rw [← retained e u,← retained e v,h]

/-- Length is the sum of the passive length and the deleted count. -/
theorem projection_length (X : Letter) (u : Word) :
    (erase X u).length + u.count X = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    by_cases e : x = X
    · subst x
      simp [erase] at ih ⊢
      omega
    · simp [erase,e] at ih ⊢
      omega

/-- Either cleaning keeps all letters and produces an admissible
word for the rule with allowed lengths zero and one. -/
theorem cleaned (ne : X ≠ o) (u : Word) :
    u.Perm (Batch.checkpoint X u) ∧ Admissible star (Batch.checkpoint X u) := by
  have h : Checkpoint X u (Batch.checkpoint X u) := by
    cases X with
    | o => contradiction
    | R => exact (Batch.right u).checkpoint
    | L => exact mirror_checkpoint (Batch.right (sigma u)).checkpoint
  exact ⟨h.perm,low_good (Scan.packed_low star_interval.1 h.packed)⟩

/-- A batch path at the manuscript allowance from one canonical
cleaning to the other, with exactly the unrestricted skeleton distance
in flips. X can be either moving species. -/
def BatchPath (X : Letter) (u v : Word) :=
  let f := distance Swap (skeleton u) (skeleton v)
  ∃ i, Counted star (Batch.checkpoint X u) (Batch.checkpoint X v) i f ∧
    i+f ≤ distance Swap u v + 8*u.count o

/-- Lemma C.2 for both projections on the natural domain of D. -/
theorem lemma_C_2 (ne : X ≠ o) (q : u.Perm v) (h : erase X u = erase X v) :
    BatchPath X u v := by
  obtain ⟨i,t,cost⟩ := Batch.batch_counts q ne h
  rw [Passage.binary,erase_o,erase_o] at t cost
  exact ⟨i,t,by omega⟩

/-- The missing count is necessary even for an arbitrary path
between the cleanings, with no cost or flip restriction. -/
theorem batch_criterion (ne : X ≠ o) (h : erase X u = erase X v) :
    (BatchPath X u v ↔ u.length = v.length) ∧
    (Reach (Admissible star) (Batch.checkpoint X u) (Batch.checkpoint X v) ↔
      u.count X = v.count X) := by
  have need : Reach (Admissible star) (Batch.checkpoint X u) (Batch.checkpoint X v) →
      u.Perm v := fun r => (cleaned ne u).1.trans (r.perm.trans (cleaned ne v).1.symm)
  have path : BatchPath X u v → Reach (Admissible star)
      (Batch.checkpoint X u) (Batch.checkpoint X v) := by
    rintro ⟨i,t,_⟩
    exact t.steps.reach
  refine ⟨⟨fun t => (need (path t)).length_eq,?_⟩,
    ⟨fun t => (need t).count_eq X,fun e =>
      path (lemma_C_2 ne ((projection_content h).mpr e) h)⟩⟩
  intro eq
  have a := projection_length X u
  have b := projection_length X v
  rw [h] at a
  exact lemma_C_2 ne ((projection_content h).mpr (by omega)) h

/-- A one-letter counterexample if the shared content in C.2 is
omitted. It works for each of L and R. -/
theorem deletion_counterexample (ne : X ≠ o) :
    erase X [] = erase X [X] ∧ ¬ Reach (Admissible star)
      (Batch.checkpoint X []) (Batch.checkpoint X [X]) := by
  have e : erase X [] = erase X [X] := by simp [erase]
  exact ⟨e,fun h => by simpa using (batch_criterion ne e).2.mp h⟩

end PaperII
