import ForbiddenGaps.PassiveOrder

/-!
# A complete sort in three phases for Paper II, Lemma 4.1
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

/-- Restricting a labeling to the passive letters gives the same list
throughout a phase. -/
theorem Phase.fixed (p : Phase c A xs ys n) :
    xs.filter (fun x => c x != A) = ys.filter (fun x => c x != A) := by
  induction p with
  | stop => rfl
  | @step l t z x y k _ _ h _ ih =>
    rw [← ih]
    rcases h with h|h <;> simp [List.filter_cons,h]

/-- A phase preserves the passive word in the paper's sense. -/
theorem Phase.projection (p : Phase c A xs ys n) :
    erase A (xs.map c) = erase A (ys.map c) := by
  unfold erase
  rw [List.filter_map,List.filter_map]
  exact congrArg (List.map c) p.fixed

/-- Every exchange on a phase is a genuine swap involving A. -/
def Moving (A : Letter) (u v : Word) :=
  ∃ (p t : Word) (x y : Letter), x ≠ y ∧ (x = A ∨ y = A) ∧
    u = p ++ x :: y :: t ∧ v = p ++ y :: x :: t

/-- A moving-letter edge is an unrestricted edge. -/
theorem Moving.swap (h : Moving A u v) : Swap u v := by
  obtain ⟨p,t,x,y,ne,_,rfl,rfl⟩ := h
  exact .mk p t x y ne

/-- Forget the labels, retaining an explicit path of the same length. -/
theorem Phase.path (p : Phase c A xs ys n) : Steps (Moving A) (xs.map c) (ys.map c) n := by
  induction p with
  | stop => exact .nil _
  | @step l t z x y k _ ne h _ ih =>
    exact .cons ⟨l.map c,t.map c,c x,c y,ne,h,by simp,by simp⟩ ih

/-- Restricting to passive labels gives a sorted list after two phases. -/
theorem passive_sorted (a : xs.Pairwise (fun x y => c x ≠ L → c y ≠ L → x ≤ y)) :
    (xs.filter (fun x => c x != L)).Pairwise (· ≤ ·) := by
  apply List.Pairwise.imp_of_mem _ (a.filter (fun x => c x != L))
  intro x y m k h
  exact h (by simpa using (List.mem_filter.mp m).2) (by simpa using (List.mem_filter.mp k).2)

/-- Once passive labels are ordered, exhausting swaps involving L
sorts all labels. -/
theorem final_order (s : (xs.filter (fun x => c x != L)).Pairwise (· ≤ ·))
    (q : Quiet c (· ≤ ·) L xs) : xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have a : (xs.filter (fun x => c x != L)).Pairwise (· ≤ ·) := by
      by_cases h : c x = L
      · simpa [h] using s
      · simp [h] at s; exact s.2
    have b := ih a q.tail
    refine List.pairwise_cons.mpr ⟨?_,b⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have xy : x ≤ y := by
        by_cases e : c x = L ∨ c y = L
        · exact q [] x y ys rfl e
        · push_neg at e
          simp [e.1,e.2] at s
          exact s.1.1
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact xy
      · exact xy.trans ((List.pairwise_cons.mp b).1 z m)

/-- Any two ordered labelings with the same multiset agree term by term. -/
theorem ordered_eq (p : xs.Perm ys) (a : xs.Pairwise (· ≤ ·)) (b : ys.Pairwise (· ≤ ·)) :
    xs = ys := by
  apply unique p (stable_of_ordered a (fun _ => L)) (stable_of_ordered b _)
  simp [List.map_const',p.length_eq]

end Passage
