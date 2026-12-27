import ForbiddenGaps.Neutral
import ForbiddenGaps.PackingMoves

/-!
# Moving a neutral marker to the left end

Paper I, Theorem 1.4. A neutral letter x separates the constraints on
its two sides. When crossing an L from right to left, first move the next
R past the initial vacancies on the right. This makes the new LR gap zero.
The proof uses the four-letter factor definition throughout.
-/
namespace Neutral
open Words Letter4
abbrev Path4 (K : Set ℕ) := Reach (Admissible4 K)
abbrev run (p : Letter4) (t : ℕ) := List.replicate t p

variable {K : Set ℕ} {u v w a b : Word4} {p : Letter4} {n : ℕ}

/-- A marker ends the initial run of vacancies. -/
theorem lead_cut (u v : Word4) : lead4 (u ++ x :: v) = lead4 u := by
  induction u with
  | nil => rfl
  | cons p u ih => cases p <;> simp [lead4,ih]

/-- A marker cannot expose a new R to the left side. -/
theorem first_cut (u v : Word4) :
    first4 (u ++ x :: v) = some R ↔ first4 u = some R := by
  induction u with
  | nil => simp [first4]
  | cons p u ih => cases p <;> simp [first4,ih]

/-- A neutral letter separates the two induced legality conditions. -/
theorem cut (u v : Word4) :
    Admissible4 K (u ++ x :: v) ↔ Admissible4 K u ∧ Admissible4 K v := by
  induction u with
  | nil => simp [admissible4_cons,admissible4_nil]
  | cons p u ih =>
    rw [List.cons_append,admissible4_cons,ih,admissible4_cons,lead_cut]
    simp only [first_cut,and_assoc]

/-- Prefixing and suffixing an adjacent exchange keep it adjacent. -/
theorem swap_context (a b : Word4) (e : Swap u v) : Swap (a ++ u ++ b) (a ++ v ++ b) := by
  obtain ⟨c,d,p,q,h⟩ := e
  simpa using Swap.mk (a ++ c) (d ++ b) p q h

/-- A path entirely to the right of a marker lifts with a fixed legal prefix. -/
theorem right_lift (ha : Admissible4 K a) (h : Path4 K u v) :
    Path4 K (a ++ x :: u) (a ++ x :: v) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    refine ih.tail ⟨(cut _ _).mpr ⟨ha,e.1⟩,(cut _ _).mpr ⟨ha,e.2.1⟩,?_⟩
    simpa using swap_context (a ++ [x]) [] e.2.2

/-- A path entirely to the left of a marker lifts with a fixed legal suffix. -/
theorem left_lift (hb : Admissible4 K b) (h : Path4 K u v) :
    Path4 K (u ++ x :: b) (v ++ x :: b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    refine ih.tail ⟨(cut _ _).mpr ⟨e.1,hb⟩,(cut _ _).mpr ⟨e.2.1,hb⟩,?_⟩
    simpa using swap_context [] (x :: b) e.2.2

/-- A prefix lacking L imposes no new forbidden factor. -/
theorem prefix_safe (no : L ∉ a) (h : Admissible4 K u) : Admissible4 K (a ++ u) := by
  induction a with
  | nil => exact h
  | cons p a ih =>
    simp only [List.mem_cons,not_or] at no
    exact (admissible4_cons _ _).mpr ⟨fun e => absurd e (Ne.symm no.1),ih no.2⟩

/-- An inert prefix can be retained throughout a legal path. -/
theorem prefix_path (no : L ∉ a) (h : Path4 K u v) : Path4 K (a ++ u) (a ++ v) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact ih.tail ⟨prefix_safe no e.1,prefix_safe no e.2.1,
      by simpa using swap_context a [] e.2.2⟩

/-- Permute any initial segment without L in front of a legal suffix. -/
theorem reorder_prefix (no : L ∉ u) (perm : u.Perm v) (hb : Admissible4 K b) :
    Path4 K (u ++ b) (v ++ b) := by
  have all : ∀ y, u.Perm y → Admissible4 K ([] ++ y ++ b) :=
    fun _ py => prefix_safe (fun e => no (py.mem_iff.mpr e)) hb
  simpa using Packing.reorder_general perm all

/-- If R is first after initial vacancies, bring it to the very front.
This prepares an L to cross the marker without creating a forbidden gap. -/
theorem prepare (h : Admissible4 K v) (e : first4 v = some R) :
    ∃ w, Path4 K v w ∧ first4 w = some R ∧ lead4 w = 0 := by
  obtain ⟨y,eq⟩ := (prefix4_iff (lead4 v) v).mpr ⟨e,rfl⟩
  generalize lead4 v = t at eq
  have start : v = (run o t ++ [R]) ++ y := eq.symm
  rw [start] at h ⊢
  have hy : Admissible4 K y := by
    simp only [run,List.append_assoc,List.singleton_append] at h
    exact ((admissible4_cons _ _).mp
      ((admissible4_replicate t o (by decide) _).mp h)).2
  have p := reorder_prefix (u := run o t ++ [R]) (by simp [run]) List.perm_append_comm hy
  exact ⟨_,p,rfl,rfl⟩

/-- Any single letter to the left of x can be incorporated on its right.
When the letter is L, a preliminary rearrangement may be necessary. -/
theorem include_left (h0 : 0 ∉ K) (p : Letter4) (h : Admissible4 K v) :
    ∃ w, Path4 K v w ∧ Admissible4 K (p :: w) := by
  by_cases danger : p = L ∧ first4 v = some R
  · obtain ⟨w,path,_,z⟩ := prepare h danger.2
    exact ⟨w,path,(admissible4_cons _ _).mpr
      ⟨fun _ _ => by rw [z]; exact h0,path.prop h⟩⟩
  · exact ⟨v,.refl,(admissible4_cons _ _).mpr ⟨fun a b => absurd ⟨a,b⟩ danger,h⟩⟩

/-- Cross one letter to move a marker one place left. If it is another
marker, the same configuration already works. -/
theorem move_left (h0 : 0 ∉ K) (h : Admissible4 K ((a ++ [p]) ++ x :: b)) :
    ∃ v, Path4 K ((a ++ [p]) ++ x :: b) (a ++ x :: v) ∧ Admissible4 K (a ++ x :: v) := by
  by_cases e : p = x
  · subst p
    refine ⟨x :: b,?_,?_⟩
    · simp; exact .refl
    · simpa using h
  obtain ⟨ha,hb⟩ := (cut _ _).mp h
  obtain ⟨v,path,hv⟩ := include_left h0 p hb
  have t := right_lift ha path
  have ok := (cut _ _).mpr ⟨show Admissible4 K a from
    fun k hk bad => by
      obtain ⟨s,t,eq⟩ := bad
      exact ha k hk ⟨s,t ++ [p],by rw [← List.append_assoc,eq]⟩,hv⟩
  exact ⟨p :: v,t.tail ⟨t.prop h,ok,by simpa using Swap.mk a v p x e⟩,ok⟩

/-- Bring a chosen neutral marker to the beginning of the word. -/
theorem front_aux (h0 : 0 ∉ K) (h : Admissible4 K (a ++ x :: b)) :
    ∃ v, Path4 K (a ++ x :: b) (x :: v) ∧ Admissible4 K v := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact ⟨b,.refl,((cut _ _).mp h).2⟩
  | append_singleton a p ih =>
    obtain ⟨w,path,ok⟩ := move_left h0 h
    obtain ⟨v,q,hv⟩ := ih ok
    exact ⟨v,path.trans q,hv⟩

/-- With any positive number of neutral letters, a legal suffix can be
exposed behind a leading marker. -/
theorem front (h0 : 0 ∉ K) (h : Admissible4 K w) (e : x ∈ w) :
    ∃ v, Path4 K w (x :: v) ∧ Admissible4 K v := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem e
  exact front_aux h0 h

end Neutral
