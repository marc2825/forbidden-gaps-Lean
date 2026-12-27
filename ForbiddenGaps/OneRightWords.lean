import ForbiddenGaps.OneRight
import ForbiddenGaps.Components

/-!
# Reading the one-R encoding as ordinary words

In OneRight, the left list is read outward from R. The definitions and proofs
below identify that representation with the original word graph, including
all possible contexts of an adjacent exchange.
-/
namespace OneRight
open Words.Letter

/-- Binary letters are read as the corresponding ordinary L or vacancy. -/
def color : Letter → Words.Letter
  | .L => .L
  | .o => .o

/-- Expand a half in its list order. -/
def expand (u : Half) : Words.Word := u.map color

/-- Read the two halves on either side of the unique R. -/
def read (w : Word) : Words.Word := (expand w.1).reverse ++ R :: expand w.2

variable {K : Set ℕ} {A : ℕ → Prop} {u v : Half} {a b : Word}

/-- A binary half never contains R. -/
theorem no_R (u : Half) : R ∉ expand u := by
  induction u with
  | nil => simp [expand]
  | cons x u ih => cases x <;> simp_all [expand,color]

/-- Every string without R has a binary representation. -/
theorem expand_exists {w : Words.Word} (no : R ∉ w) : ∃ u, expand u = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons x w ih =>
    simp only [List.mem_cons,not_or] at no
    obtain ⟨u,rfl⟩ := ih no.2
    cases x with
    | L => exact ⟨.L :: u,rfl⟩
    | o => exact ⟨.o :: u,rfl⟩
    | R => exact absurd rfl no.1

/-- Every encoded word has exactly one R. -/
theorem count_R (a : Word) : (read a).count R = 1 := by
  simp [read,List.count_eq_zero.mpr (no_R _)]

/-- The binary expansion preserves the left/right data injectively. -/
theorem expand_inj (h : expand u = expand v) : u = v := by
  induction u generalizing v with
  | nil => simpa [expand] using h.symm
  | cons x u ih =>
    cases v with
    | nil => simp [expand] at h
    | cons y v => cases x <;> cases y <;> simp [expand,color] at h ⊢ <;> exact ih h

/-- The first R determines the cut uniquely. -/
theorem cut_unique {s t y z : Words.Word} (ns : R ∉ s) (nt : R ∉ t)
    (e : s ++ R :: y = t ++ R :: z) : s = t ∧ y = z := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simpa using e
    | cons x t =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
      exact absurd (List.mem_cons.mpr (.inl e.1)) nt
  | cons x s ih =>
    cases t with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
      exact absurd (List.mem_cons.mpr (.inl e.1.symm)) ns
    | cons p t =>
      simp only [List.mem_cons,not_or] at ns nt
      simp only [List.cons_append,List.cons.injEq] at e ⊢
      obtain ⟨q,r⟩ := ih ns.2 nt.2 e.2
      exact ⟨⟨e.1,q⟩,r⟩

/-- Reversing the left half before reading gives a unique two-list code. -/
theorem read_inj (h : read a = read b) : a = b := by
  obtain ⟨p,q⟩ := cut_unique (by simpa using no_R a.1) (by simpa using no_R b.1) h
  apply Prod.ext
  · apply expand_inj
    simpa using congrArg List.reverse p
  · exact expand_inj q

/-- The only possible constrained gap is the run of vacancies to the
left of R, provided that a left particle precedes it. -/
theorem half_data (u : Half) :
    (Words.first (expand u) = some L ↔ ls u ≠ 0) ∧ Words.lead (expand u) = gap u := by
  induction u with
  | nil => simp [expand,ls,gap]
  | cons x u ih => cases x <;> simp_all [expand,color,ls,gap]

/-- The specialized legality predicate equals factor avoidance. -/
theorem legal_iff (ok : ∀ n, A n ↔ n ∉ K) :
    Legal A a ↔ Words.Admissible K (read a) := by
  have l := Words.admissible_of_R_not_mem (K := K)
    (w := (expand a.1).reverse) (by simpa using no_R a.1)
  have r := Words.admissible_of_R_not_mem (K := K) (no_R a.2)
  rw [read,Words.admissible_append,Words.admissible_cons]
  simp only [l,r,Words.first_R,Words.lead_R,Words.last,Words.trail,List.reverse_reverse,
    (half_data a.1).1,(half_data a.1).2,Legal,ok,Nat.add_zero]
  by_cases h : ls a.1 = 0 <;> simp [h]

/-- The binary operation Swap exchanges o and L in an arbitrary context. -/
theorem half_swap (h : Swap u v) : ∃ p q, u = p ++ .o :: .L :: q ∧ v = p ++ .L :: .o :: q := by
  induction h with
  | here x => exact ⟨[],x,rfl,rfl⟩
  | later z _ ih =>
    obtain ⟨p,q,rfl,rfl⟩ := ih
    exact ⟨z :: p,q,rfl,rfl⟩

/-- Any occurrence of the binary operation is allowed as a half swap. -/
theorem half_context (p q : Half) : Swap (p ++ .o :: .L :: q) (p ++ .L :: .o :: q) := by
  induction p with
  | nil => exact .here q
  | cons z p ih => exact .later z ih

/-- Each specialized step costs exactly one original adjacent exchange. -/
theorem read_step (h : Down a b) : Words.Swap (read a) (read b) := by
  cases h with
  | left r s =>
    obtain ⟨p,q,rfl,rfl⟩ := half_swap s
    simpa [read,expand,color] using Words.Swap.mk (expand q).reverse
      ((expand p).reverse ++ R :: expand r) L o (by decide)
  | right l s =>
    obtain ⟨p,q,rfl,rfl⟩ := half_swap s
    simpa [read,expand,color] using Words.Swap.mk ((expand l).reverse ++ R :: expand p)
      (expand q) L o (by decide)
  | flip l r =>
    simpa [read,expand,color] using Words.Swap.mk (expand l).reverse (expand r) L R (by decide)
  | slide l r =>
    simpa [read,expand,color] using Words.Swap.mk (expand l).reverse (expand r) R o (by decide)

/-- The relation of one exchange in either orientation, stated on
ordinary words so that all four swap locations can be checked directly. -/
def Coded (x y : Words.Word) :=
  ∃ a b, read a = x ∧ read b = y ∧ (Down a b ∨ Down b a)

/-- Reversal exchanges the two allowed orientations of a step. -/
theorem Coded.symm {x y : Words.Word} (h : Coded x y) : Coded y x := by
  obtain ⟨a,b,p,q,r⟩ := h
  exact ⟨b,a,q,p,r.symm⟩

/-- A swap involving the unique R. -/
theorem cross_R {s t : Words.Word} {p : Words.Letter}
    (ns : R ∉ s) (nt : R ∉ t) (ne : p ≠ R) :
    Coded (s ++ p :: R :: t) (s ++ R :: p :: t) := by
  obtain ⟨l,rfl⟩ := expand_exists ns
  obtain ⟨r,rfl⟩ := expand_exists nt
  cases p with
  | L => refine ⟨_,_,?_,?_,.inl (Down.flip l.reverse r)⟩ <;> simp [read,expand,color]
  | o => refine ⟨_,_,?_,?_,.inr (Down.slide l.reverse r)⟩ <;> simp [read,expand,color]
  | R => contradiction

/-- An L-o exchange has the unique R either in its prefix or in its suffix. -/
theorem binary_exchange {s t : Words.Word} (h : s.count R + t.count R = 1) :
    Coded (s ++ L :: o :: t) (s ++ o :: L :: t) := by
  by_cases r : R ∈ s
  · obtain ⟨l,m,rfl⟩ := List.append_of_mem r
    simp at h
    obtain ⟨a,rfl⟩ := expand_exists (List.count_eq_zero.mp (by omega : l.count R = 0))
    obtain ⟨b,rfl⟩ := expand_exists (List.count_eq_zero.mp (by omega : m.count R = 0))
    obtain ⟨c,rfl⟩ := expand_exists (List.count_eq_zero.mp (by omega : t.count R = 0))
    refine ⟨_,_,?_,?_,.inl (Down.right a.reverse (half_context b c))⟩ <;>
      simp [read,expand,color]
  · have z : s.count R = 0 := List.count_eq_zero.mpr r
    obtain ⟨m,l,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < t.count R))
    simp at h
    obtain ⟨a,rfl⟩ := expand_exists r
    obtain ⟨b,rfl⟩ := expand_exists (List.count_eq_zero.mp (by omega : m.count R = 0))
    obtain ⟨c,rfl⟩ := expand_exists (List.count_eq_zero.mp (by omega : l.count R = 0))
    refine ⟨_,_,?_,?_,.inl (Down.left c (half_context b.reverse a.reverse))⟩ <;>
      simp [read,expand,color]

/-- Every original adjacent exchange with one R belongs to the code. -/
theorem full_step {x y : Words.Word} (h : Words.Swap x y) (n : x.count R = 1) :
    Coded x y := by
  obtain ⟨s,t,p,q,ne⟩ := h
  by_cases rp : p = R
  · subst p; simp [Ne.symm ne] at n
    exact (cross_R (List.count_eq_zero.mp (by omega)) (List.count_eq_zero.mp (by omega))
      (Ne.symm ne)).symm
  by_cases rq : q = R
  · subst q; simp [rp] at n
    exact cross_R (List.count_eq_zero.mp (by omega)) (List.count_eq_zero.mp (by omega)) ne
  cases p <;> cases q <;> simp_all <;>
    first | exact binary_exchange (by omega) | exact (binary_exchange (by omega)).symm

end OneRight
