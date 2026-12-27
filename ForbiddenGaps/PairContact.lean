import ForbiddenGaps.PairGather

/-!
# Removing a single contact bond

With the particles in a single run, sort all R before all L. There is
then no constraint on any vacancy position.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- The word with all particles together is always legal. -/
theorem middle_ok (c : Contact F) (i j : Nat) (l : List Bool) :
    Legal F (holes i ++ (l.map some ++ holes j)) := by
  rw [legal_more,(holes_stats _ _).2.2]
  have e := holes_stats j []
  simp [more,front] at e
  induction l with
  | nil => simp [e.2.2]
  | cons x l ih =>
    rw [List.map_cons,List.cons_append,more,good_cons]
    refine ⟨?_,ih⟩
    cases l with
    | nil =>
      simp only [List.map_nil,List.nil_append,e.1]
      exact (free_of_not (by simp [boundary]) F).good
    | cons y l => exact c.good _ _

/-- A particle permutation between exterior runs uses legal contacts only. -/
theorem middle_permute (h : Contact F) (i j : Nat) {s t : List Bool}
    (e : s.Perm t) (l : List Bool) :
    Reach F (holes i ++ ((l ++ s).map some ++ holes j))
      (holes i ++ ((l ++ t).map some ++ holes j)) := by
  induction e generalizing l with
  | nil => exact .stay (middle_ok h _ _ _)
  | cons x _ ih => simpa using ih (l ++ [x])
  | swap x y u =>
    by_cases a : x = y
    · subst x; exact .stay (middle_ok h _ _ _)
    apply Walk.edge (middle_ok h _ _ _) (middle_ok h _ _ _)
    simpa using (Swap.first (some y) (some x) (u.map some ++ holes j) (by simp [Ne.symm a])).pre
      (holes i ++ l.map some)
  | trans _ _ ih jh => exact .join (ih _) (jh _)

/-- Order any binary list with all true entries first. -/
theorem ordered (s : List Bool) :
    ∃ i j, s.Perm (List.replicate i true ++ List.replicate j false) := by
  induction s with
  | nil => exact ⟨0,0,.nil⟩
  | cons x s ih =>
    obtain ⟨i,j,e⟩ := ih
    cases x with
    | true => exact ⟨i+1,j,by simpa [List.replicate_succ] using e.cons true⟩
    | false =>
      refine ⟨i,j+1,(e.cons false).trans ?_⟩
      rw [List.replicate_succ]
      exact (List.perm_middle).symm

/-- An RL-ordered particle run gives a clear row. -/
theorem ordered_clear (i j m n : Nat) :
    Clear (code (holes i ++ ((List.replicate m true ++ List.replicate n false).map some ++ holes j))) := by
  suffices Clear (more ((List.replicate m true ++ List.replicate n false).map some ++ holes j)) by
    intro a t
    simp only [code,scan,(holes_stats _ _).2.2,List.mem_cons] at t
    rcases t with rfl | t
    · simp [Bond]
    exact this _ t
  induction m with
  | succ m ih =>
    simp only [List.replicate_succ,List.cons_append,List.map_cons,more]
    intro a t
    rcases List.mem_cons.mp t with rfl | t
    · simp [Bond]
    exact ih _ t
  | zero =>
    have e := holes_stats j []
    simp [more,front] at e
    simp only [List.replicate_zero,List.nil_append]
    induction n with
    | zero => simp [Clear,e.2.2]
    | succ n ih =>
      rw [List.replicate_succ,List.map_cons,List.cons_append,more]
      intro a t
      rcases List.mem_cons.mp t with rfl | t
      · cases n <;> simp [List.replicate_succ,Bond,e.1,front]
      exact ih _ t

/-- With a unique zero bond there is a clear representative. -/
theorem release_zero (z : A 0) (g : Good (one A) (l ++ B 0 :: r))
    (k : Linked none (l ++ B 0 :: r)) (c : Clear l) (d : Clear r) :
    ∃ u, Route (one A) (l ++ B 0 :: r) u ∧ Clear u := by
  obtain ⟨u,i,j,s,p,t⟩ := gather_zero g k c d
  obtain ⟨m,n,e⟩ := ordered s
  have q := (middle_permute (F := one A) ⟨z,trivial⟩ i j e []).project
  rw [List.nil_append,List.nil_append,← t,code,scan_read (p.linked k)] at q
  exact ⟨_,p.full.join q,ordered_clear i j m n⟩

end TwoRules
