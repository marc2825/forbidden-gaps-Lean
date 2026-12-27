import ForbiddenGaps.LabelCost

/-!
# Sort only inversions involving one specified letter
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

/-- Passive projection after deleting every occurrence of the moving letter. -/
def erase (A : Letter) (u : Word) := u.filter (· != A)

/-- With vacancies active, the passive projection is the paper's skeleton. -/
theorem erase_o (u : Word) : erase o u = Gaps.skeleton u := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [erase,Gaps.skeleton] at ih ⊢ <;> exact ih

/-- No adjacent inversion touches the active letter, in the given order. -/
def Quiet (c : ℕ → Letter) (r : ℕ → ℕ → Prop) (A : Letter) (xs : List ℕ) :=
  ∀ (p : List ℕ) x y t, xs = p ++ x :: y :: t → c x = A ∨ c y = A → r x y

/-- A single phase of adjacent inversion removal. Each swap touches A. -/
inductive Phase (c : ℕ → Letter) (A : Letter) : List ℕ → List ℕ → ℕ → Prop where
  | stop (xs) : Phase c A xs xs 0
  | step {p t zs : List ℕ} {x y n : ℕ} :
      y < x → c x ≠ c y → (c x = A ∨ c y = A) →
      Phase c A (p ++ y :: x :: t) zs n → Phase c A (p ++ x :: y :: t) zs (n+1)

/-- A phase permutes labels and preserves their order within each letter. -/
theorem Phase.data (h : Phase c A xs ys n) (s : Stable c xs) :
    xs.Perm ys ∧ Stable c ys ∧ inv xs = n + inv ys := by
  induction h with
  | stop => exact ⟨List.Perm.refl _,s,by simp⟩
  | @step p t zs x y n gt ne _ _ ih =>
    obtain ⟨a,b,d⟩ := ih (stable_swap p t ne s)
    exact ⟨(List.Perm.append_left p (List.Perm.swap y x t)).trans a,b,
      by rw [inv_drop p t gt,d]; omega⟩

/-- Exhausting the adjacent inverted pairs involving A always terminates. -/
theorem saturate (A : Letter) (s : Stable c xs) :
    ∃ ys n, Phase c A xs ys n ∧ Quiet c (· ≤ ·) A ys := by
  classical
  induction i : inv xs using Nat.strong_induction_on generalizing xs with
  | h i ih =>
    by_cases q : Quiet c (· ≤ ·) A xs
    · exact ⟨xs,0,.stop _,q⟩
    unfold Quiet at q
    push_neg at q
    obtain ⟨p,x,y,t,rfl,m,bad⟩ := q
    have gt : y < x := by omega
    have ne : c x ≠ c y := by
      have e := (List.pairwise_append.mp s).2.1
      exact fun h => gt.not_ge ((List.pairwise_cons.mp e).1 y (by simp) h)
    obtain ⟨zs,n,h,r⟩ := ih (inv (p ++ y :: x :: t)) (by rw [inv_drop p t gt] at i; omega)
      (stable_swap p t ne s) rfl
    exact ⟨zs,n+1,.step gt ne m h,r⟩

end Passage
