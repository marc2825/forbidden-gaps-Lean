import ForbiddenGaps.Budgets

/-!
# Sliding a run under a free exterior cut
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

variable {p y : Letter}

/-- Any binary segment without L is safe when the left cut is free. -/
theorem free_right (ha : Admissible K a) (hb : Admissible K b)
    (cut : last a ≠ some L) (x : Word) (no : L ∉ x) : Admissible K (a ++ x ++ b) := by
  have lx : last x ≠ some L := fun e => no (List.mem_reverse.mp (first_mem e))
  apply (admissible_append _ _).mpr
  refine ⟨(admissible_append _ _).mpr
    ⟨ha,admissible_of_L_not_mem no,fun h => absurd h cut⟩,hb,?_⟩
  rw [last_append]
  cases e : last x <;> simp_all

/-- Any binary segment without R is safe when the right cut is free. -/
theorem free_left (ha : Admissible K a) (hb : Admissible K b)
    (cut : first b ≠ some R) (x : Word) (no : R ∉ x) : Admissible K (a ++ x ++ b) := by
  have fx : first x ≠ some R := fun e => no (first_mem e)
  rw [List.append_assoc]
  apply (admissible_append _ _).mpr
  refine ⟨ha,(admissible_append _ _).mpr
    ⟨admissible_of_R_not_mem no,hb,fun _ h => absurd h cut⟩,?_⟩
  rw [first_append]
  cases e : first x <;> simp_all

/-- Slide one particle through a run of t vacancies. -/
theorem one (hp : p ≠ o) (hy : y ≠ o) (ne : y ≠ p)
    (ok : ∀ x : Word, y ∉ x → Admissible K (a ++ x ++ b)) (t : ℕ) :
    Route K (a ++ copies o t ++ p :: b) (a ++ p :: (copies o t ++ b)) t 0 := by
  induction t generalizing a with
  | zero => simp [copies]; exact .nil _
  | succ t ih =>
    have ok' : ∀ x : Word, y ∉ x → Admissible K ((a ++ [o]) ++ x ++ b) := by
      intro x no
      simpa using ok (o::x) (by simp [hy,no])
    have e : Route K (a ++ o :: p :: (copies o t ++ b)) (a ++ p :: o :: (copies o t ++ b)) 1 0 :=
      .slide ⟨by simpa using ok (o :: p :: copies o t) (by simp [hy,ne,copies]),
        by simpa using ok (p :: o :: copies o t) (by simp [hy,ne,copies]),
        a,_,p,hp,.inl ⟨rfl,rfl⟩⟩
    have u := ih ok'
    simp only [copies,List.append_assoc,List.cons_append,List.nil_append] at u
    simpa [copies,List.replicate_succ] using u.join e

/-- Slide an entire run across t vacancies, using n*t slides. -/
theorem run (hp : p ≠ o) (hy : y ≠ o) (ne : y ≠ p)
    (ok : ∀ x : Word, y ∉ x → Admissible K (a ++ x ++ b)) (n t : ℕ) :
    Route K (a ++ copies o t ++ copies p n ++ b) (a ++ copies p n ++ copies o t ++ b)
      (n*t) 0 := by
  induction n generalizing a with
  | zero => simp [copies]; exact .nil _
  | succ n ih =>
    have h : ∀ x : Word, y ∉ x → Admissible K (a ++ x ++ (copies p n ++ b)) := by
      intro x no
      simpa using ok (x ++ copies p n) (by simp [copies,ne,no])
    have g : ∀ x : Word, y ∉ x → Admissible K ((a ++ [p]) ++ x ++ b) := by
      intro x no
      simpa using ok (p::x) (by simp [ne,no])
    have u := one hp hy ne h t
    have v := ih g
    simp only [List.append_assoc,List.cons_append,List.nil_append] at u v
    simpa [copies,List.replicate_succ,Nat.succ_mul,Nat.add_comm] using u.join v

/-- A descending block crosses t vacancies using exactly the allocated
(k+q)*t slides. Moving the R run first avoids creating new internal bonds. -/
theorem travel (ha : Admissible K a) (hb : Admissible K b)
    (ca : last a ≠ some L) (cb : first b ≠ some R) (k q t : ℕ) :
    Route K (a ++ copies o t ++ copies R q ++ copies L k ++ b)
      (a ++ copies R q ++ copies L k ++ copies o t ++ b) ((k+q)*t) 0 := by
  have r : Admissible K (a ++ copies R q) :=
    (admissible_append _ _).mpr ⟨ha,admissible_of_L_not_mem (by simp [copies]),
      fun h => absurd h ca⟩
  have l : Admissible K (copies L k ++ b) :=
    (admissible_append _ _).mpr ⟨admissible_of_R_not_mem (by simp [copies]),hb,
      fun _ h => absurd h cb⟩
  have x := run (p := R) (by decide) (by decide) (by decide) (free_right ha l ca) q t
  have y := run (p := L) (by decide) (by decide) (by decide) (free_left r hb cb) k t
  simp only [List.append_assoc] at x y ⊢
  exact (x.join y).weaken (by rw [Nat.add_mul]; omega) le_rfl

end Sweep
