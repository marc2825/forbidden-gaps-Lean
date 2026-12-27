import ForbiddenGaps.VacancyDrift

/-!
# Sorting the packed particles at either end of a word
-/
namespace Metrics
open Words Words.Letter Counting Compartments Symmetry Packing
open TwoRight (pad)
variable {K : Set ℕ} {u v w p t : Word} {a b c n : ℕ}

/-- A binary list is sorted, or it contains an adjacent inversion. -/
theorem binary_order {x y : Letter} (h : ∀ z ∈ w, z = x ∨ z = y) :
    (∃ i j, w = copies x i ++ copies y j) ∨ ∃ p t, w = p ++ y :: x :: t := by
  induction w with
  | nil => exact .inl ⟨0,0,rfl⟩
  | cons z w ih =>
    rcases ih (fun i m => h i (List.mem_cons_of_mem _ m)) with ⟨i,j,rfl⟩|⟨p,t,rfl⟩
    · rcases h z (List.mem_cons_self) with e|e <;> subst z
      · exact .inl ⟨i+1,j,by simp [copies,List.replicate_succ]⟩
      · cases i with
        | zero => exact .inl ⟨0,j+1,by simp [copies,List.replicate_succ]⟩
        | succ i => exact .inr ⟨[],copies x i ++ copies y j,by simp [copies,List.replicate_succ]⟩
    · exact .inr ⟨z::p,t,rfl⟩

/-- Each clean particle word uses only the two species. -/
theorem particles (clean : o ∉ w) : ∀ z ∈ w, z = L ∨ z = R := by
  intro z mem
  cases z <;> simp_all

/-- An adjacent RL flip reduces the up potential by one. -/
theorem flip_drop (p t : Word) :
    up (p ++ R :: L :: t) = up (p ++ L :: R :: t) + 1 := by
  obtain ⟨k,e,g⟩ := up_prefix p (List.Perm.swap L R t)
  rw [e,g]
  simp [up]
  omega

/-- A particle-only word with trailing vacancies is legal if zero is allowed. -/
theorem packed_good (h0 : 0 ∉ K) (clean : o ∉ w) (n : ℕ) :
    Admissible K (w ++ copies o n) := by
  have ho : first (copies o n) = none :=
    first_eq_none_iff.mpr (fun x m => (List.mem_replicate.mp m).2)
  exact (admissible_append _ _).mpr ⟨(admissible_of_o_not_mem clean).mpr
    (fun e => (h0 e).elim),admissible_of_first_eq_none ho,fun _ r => by simp [ho] at r⟩

/-- Both directed potentials are complementary on any swap. -/
theorem down_of_up (sw : Swap u v) (e : up v = up u + 1) : down u = down v + 1 := by
  have a := sum_potentials u
  have b := sum_potentials v
  rw [sw.count_eq,sw.count_eq,sw.count_eq] at a
  omega

/-- A low word can move one step toward the upper corner unless already there. -/
theorem north_progress (g : InitialInterval K) (con : Content a b c w) (ad : Admissible K w) :
    w = north a b c ∨ ∃ v, edges K w v ∧ up w = up v + 1 := by
  rcases left_or_drift g ad with ⟨n,t,clean,rfl⟩|⟨v,d,h⟩
  · rcases binary_order (particles clean) with ⟨i,j,rfl⟩|⟨p,t,rfl⟩
    · left
      have eq : pad n (copies L i ++ copies R j) = north i n j := by
        simp [pad,north,copies]
      rw [eq] at con ⊢
      obtain ⟨l,o',r⟩ := (corner_counts i n j).1
      unfold Content at con
      rw [l,o',r] at con
      rw [con.1,con.2.1,con.2.2]
    · rw [TwoRight.pad,← List.append_assoc] at ad ⊢
      exact .inr ⟨_,Flip.edge_RL_LR g.1 ad,flip_drop _ _⟩
  · exact .inr ⟨v,⟨ad,h,d.effect.1⟩,d.effect.2⟩

/-- A low word can move one step toward the opposite corner unless already there. -/
theorem south_progress (g : InitialInterval K) (con : Content a b c w) (ad : Admissible K w) :
    w = south a b c ∨ ∃ v, edges K w v ∧ down w = down v + 1 := by
  rcases right_or_drift g ad with ⟨n,t,clean,rfl⟩|⟨v,d,h⟩
  · have letters : ∀ z ∈ t, z = R ∨ z = L := fun z m => (particles clean z m).symm
    rcases binary_order letters with ⟨i,j,rfl⟩|⟨p,t,rfl⟩
    · left
      change Content a b c (south j n i) at con
      obtain ⟨l,o',r⟩ := (corner_counts j n i).2
      unfold Content at con
      rw [l,o',r] at con
      change south j n i = _
      rw [con.1,con.2.1,con.2.2]
    · have good := packed_good g.1 (w := p ++ R :: L :: t) (by simpa using clean) n
      simp only [List.append_assoc,List.cons_append] at ad good ⊢
      have sw := Swap.mk p (t ++ copies o n) L R (by decide)
      exact .inr ⟨_,⟨ad,good,sw⟩,down_of_up sw (flip_drop _ _)⟩
  · exact .inr ⟨v,⟨ad,h,d.effect.1.symm⟩,down_of_up d.effect.1.symm d.effect.2⟩

end Metrics
