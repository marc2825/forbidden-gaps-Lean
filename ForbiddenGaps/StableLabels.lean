import ForbiddenGaps.Compartments

/-!
# Stable labels for the unrestricted graph of Paper II

The label of an occurrence is its zero-based position in the target.
The function c gives the original letter of each label. Equal letters
are always read in increasing label order.
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

/-- The relative order within each letter agrees with the target. -/
def Stable (c : ℕ → Letter) (xs : List ℕ) :=
  xs.Pairwise (fun x y => c x = c y → x ≤ y)

/-- The letter at a target position. Values beyond its end are irrelevant. -/
def color (v : Word) (i : ℕ) := v[i]?.getD o

/-- The labels of the target are its positions in increasing order. -/
def target (v : Word) := List.range v.length

/-- Reading the target labels recovers the given word. -/
theorem read_target (v : Word) : (target v).map (color v) = v := by
  apply List.ext_getElem
  · simp [target]
  · intro i h h'
    simp [target,color,List.getElem?_eq_getElem h']

/-- The target labels are globally ordered. -/
theorem ordered_target (v : Word) : (target v).Pairwise (· ≤ ·) := by
  exact List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)

/-- A sorted list is stable for every assignment of letters. -/
theorem stable_of_ordered (h : xs.Pairwise (· ≤ ·)) (c : ℕ → Letter) : Stable c xs :=
  by
    unfold Stable
    apply h.imp
    exact fun e _ => e

/-- For a stable list, the first value is minimal among its own letter. -/
theorem first_min (h : Stable c (x::xs)) (mem : y ∈ x::xs) (eq : c x = c y) : x ≤ y := by
  rcases List.mem_cons.mp mem with rfl|m
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 y m eq

/-- A word has at most one stable labeling by a fixed multiset of labels. -/
theorem unique (p : xs.Perm ys) (a : Stable c xs) (b : Stable c ys)
    (eq : xs.map c = ys.map c) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact p.nil_eq
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      obtain ⟨e,f⟩ := List.cons.inj eq
      have h : x = y := le_antisymm
        (first_min a (p.mem_iff.mpr (by simp)) e)
        (first_min b (p.mem_iff.mp (by simp)) e.symm)
      subst y
      exact congrArg (x :: ·) (ih (List.Perm.cons_inv p) (List.pairwise_cons.mp a).2
        (List.pairwise_cons.mp b).2 f)

/-- Adjacent labels from distinct letters may be interchanged without
changing the order of occurrences within either letter. -/
theorem stable_swap (p t : List ℕ) (ne : c x ≠ c y)
    (s : Stable c (p ++ x :: y :: t)) : Stable c (p ++ y :: x :: t) := by
  induction p with
  | nil =>
    simp only [Stable,List.nil_append,List.pairwise_cons,List.forall_mem_cons] at s ⊢
    exact ⟨⟨fun h => (ne h.symm).elim,s.2.1⟩,s.1.2,s.2.2⟩
  | cons z p ih =>
    obtain ⟨h,k⟩ := List.pairwise_cons.mp s
    exact List.pairwise_cons.mpr ⟨fun a m => h a
      ((List.Perm.append_left p (List.Perm.swap x y t)).mem_iff.mp m),ih k⟩

/-- Split a labeling at any prescribed prefix of its word. -/
theorem map_split (eq : xs.map c = u ++ v) :
    ∃ p t, xs = p ++ t ∧ p.map c = u ∧ t.map c = v := by
  induction u generalizing xs with
  | nil => exact ⟨[],xs,rfl,rfl,eq⟩
  | cons a u ih =>
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      obtain ⟨e,f⟩ := List.cons.inj eq
      obtain ⟨p,t,rfl,g,h⟩ := ih f
      exact ⟨x::p,t,rfl,by simp [e,g],h⟩

/-- Lift an arbitrary swap of distinct letters to a swap of their stable labels. -/
theorem lift_swap (h : xs.map c = u) (s : Stable c xs) (e : Swap u v) :
    ∃ ys, Swap xs ys ∧ xs.Perm ys ∧ Stable c ys ∧ ys.map c = v := by
  obtain ⟨p,t,a,b,ne⟩ := e
  obtain ⟨l,r,rfl,hl,hr⟩ := map_split h
  match r with
  | [] => simp at hr
  | [x] => simp at hr
  | x::y::r =>
    simp only [List.map_cons,List.cons.injEq] at hr
    obtain ⟨rfl,rfl,z⟩ := hr
    have sw := Swap.mk l r x y (fun eq => ne (congrArg c eq))
    exact ⟨_,sw,sw.perm,stable_swap l r ne s,by simp [hl,z]⟩

end Passage
