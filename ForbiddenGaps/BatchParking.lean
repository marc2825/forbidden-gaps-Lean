import ForbiddenGaps.BatchContact

/-!
# The exterior cut adjacent to the moving L, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- With a preceding L, C_R puts the exposed left gap behind the
first R of the moving run. -/
theorem run_clean (a q : Word) (n i : ℕ) :
    clean ((a ++ [L] ++ copies o i) ++ (copies R (n+1) ++ L :: q)) =
      clean a ++ L :: R :: pad i (copies R n ++ L :: tuck (clean q)) := by
  have k : a ++ [L] ++ copies o i ++ (copies R (n+1) ++ L :: q) =
      a ++ L :: pad i (R :: (copies R n ++ L :: q)) := by
    simp [copies,List.replicate_succ,pad]
  rw [k,clean_L_cut,clean_pad,clean,clean_run,clean,tuck_R]

/-- Before the run crosses L, park the left gap one cut farther left
if necessary. After the crossing, a single L restores the gap. -/
theorem left_wait (p q : Word) (n : ℕ) :
    ∃ b, Route star (clean (p ++ (copies R (n+1) ++ L :: q)))
        (b ++ copies R (n+1) ++ L :: tuck (clean q)) (2*trail p) 0 ∧
      ∀ t : Word, Admissible star (b ++ L :: t) →
        Route star (b ++ L :: t) (clean p ++ L :: t) (trail p) 0 := by
  by_cases e : last p = some L
  · obtain ⟨a,i,rfl⟩ := last_split e
    rw [trail_end,clean_end,run_clean]
    refine ⟨clean a ++ copies o i ++ [L],?_,?_⟩
    · have h := good ((a ++ [L] ++ copies o i) ++ (copies R (n+1) ++ L :: q))
      rw [run_clean] at h
      have d := park_left h
      simpa [pad,copies,List.replicate_succ] using d
    · intro t h
      have v : Admissible star (clean a ++ [L] ++ copies o i ++ L :: t) := by
        have s : Admissible star (L :: t) := ((admissible_append _ _).mp h).2.1
        exact (admissible_append _ _).mpr
          ⟨by rw [← clean_end]; exact good _,s,by simp⟩
      simpa using (collect_one v).symm
  · refine ⟨clean p,?_,fun _ _ => (Route.nil _).weaken (Nat.zero_le _) le_rfl⟩
    rw [clean_joint (fun g => (e g).elim),clean_run,clean,List.append_assoc]
    exact (Route.nil _).weaken (Nat.zero_le _) le_rfl

end Batch
