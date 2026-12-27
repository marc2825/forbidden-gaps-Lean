import ForbiddenGaps.CleanCuts

/-!
# Moving one vacancy across a run after cleaning, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- If the preceding particle is L, the R already moved past this
vacancy during cleaning, so the two corrected words coincide. -/
theorem absorbed (h : last p = some L) (q : Word) :
    clean (p ++ R :: o :: q) = clean (p ++ o :: R :: q) := by
  obtain ⟨a,i,rfl⟩ := last_split h
  have l : a ++ [L] ++ copies o i ++ R :: o :: q =
      a ++ L :: pad i (R :: o :: q) := by simp [pad,copies]
  have r : a ++ [L] ++ copies o i ++ o :: R :: q =
      a ++ L :: pad (i+1) (R :: q) := by rw [pad_last]; simp [pad,copies]
  rw [l,r,clean_L_cut,clean_L_cut,clean_pad,clean_pad,clean,clean,clean,
      tuck_R,tuck_R,pad_last]

/-- A vacancy swap in the ideal word costs at most one slide after C_R. -/
theorem vacancy_step (p q : Word) :
    Route star (clean (p ++ R :: o :: q)) (clean (p ++ o :: R :: q)) 1 0 := by
  by_cases e : last p = some L
  · rw [absorbed e]
    exact (Route.nil _).weaken (by decide) le_rfl
  · refine Route.slide ⟨good _,good _,?_⟩
    rw [clean_joint (fun h => (e h).elim),clean_joint (fun h => (e h).elim)]
    exact ⟨clean p,clean q,R,by decide,.inr ⟨rfl,rfl⟩⟩

/-- One vacancy passes the entire run of Rs, without any extra slides. -/
theorem vacancy_run (p q : Word) (n : ℕ) :
    Route star (clean (p ++ (copies R n ++ o :: q)))
      (clean (p ++ o :: (copies R n ++ q))) n 0 := by
  induction n generalizing p with
  | zero => exact .nil _
  | succ n ih =>
    have a := ih (p ++ [R])
    simp only [List.append_assoc,List.singleton_append] at a
    have b := vacancy_step p (copies R n ++ q)
    simpa only [copies,List.replicate_succ,List.cons_append,Nat.add_zero] using a.join b

end Batch
