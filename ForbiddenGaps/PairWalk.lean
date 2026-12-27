import ForbiddenGaps.PairWords

/-!
# Paths under distinct adjacent exchanges

One definition of a legal word path covers both the three-letter and
four-letter graphs.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}
variable {U V W L R : Word}

variable {α : Type} {B : List α → Prop} {X Y Z : List α}

/-- Exchange two distinct adjacent letters at any position. -/
inductive Swap : List α → List α → Prop where
  | first (a b : α) (r : List α) : a ≠ b → Swap (a :: b :: r) (b :: a :: r)
  | skip (a : α) {u v} : Swap u v → Swap (a :: u) (a :: v)

/-- Actual word paths with admissibility checked even at length zero. -/
inductive Walk (B : List α → Prop) : List α → List α → Prop where
  | stay {u} : B u → Walk B u u
  | edge {u v} : B u → B v → Swap u v → Walk B u v
  | join {u v w} : Walk B u v → Walk B v w → Walk B u w

abbrev Reach (F : Rules) := Walk (Legal F)

/-- Prefixing preserves a swap. -/
theorem Swap.pre (h : Swap X Y) (l : List α) : Swap (l ++ X) (l ++ Y) := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact .skip a ih
/-- A swap is reversible. -/
theorem Swap.back (h : Swap X Y) : Swap Y X := by
  induction h with
  | first a b r e => exact .first b a r (Ne.symm e)
  | skip _ _ ih => exact .skip _ ih
/-- Context description of the generating edges. -/
theorem swap_iff : Swap X Y ↔ ∃ (l r : List α) (a b : α), a ≠ b ∧
    X = l ++ a :: b :: r ∧ Y = l ++ b :: a :: r := by
  constructor
  · intro h
    induction h with
    | first a b r e => exact ⟨[],r,a,b,e,rfl,rfl⟩
    | skip c _ ih =>
      obtain ⟨l,r,a,b,e,rfl,rfl⟩ := ih
      exact ⟨c :: l,r,a,b,e,rfl,rfl⟩
  · rintro ⟨l,r,a,b,e,rfl,rfl⟩
    exact (Swap.first a b r e).pre l

/-- Both endpoints of a path are legal. -/
theorem Walk.ends (h : Walk B X Y) : B X ∧ B Y := by
  induction h with
  | stay g => exact ⟨g,g⟩
  | edge a b => exact ⟨a,b⟩
  | join _ _ ih jh => exact ⟨ih.1,jh.2⟩
/-- Word paths are reversible. -/
theorem Walk.back (h : Walk B X Y) : Walk B Y X := by
  induction h with
  | stay g => exact .stay g
  | edge a b e => exact .edge b a e.back
  | join _ _ ih jh => exact jh.join ih
/-- A path preserves content as a multiset. -/
theorem Walk.perm (h : Walk B X Y) : X.Perm Y := by
  induction h with
  | stay => exact .refl _
  | edge _ _ e =>
    obtain ⟨l,r,a,b,_,rfl,rfl⟩ := swap_iff.mp e
    exact List.Perm.append_left l (.swap b a r)
  | join _ _ ih jh => exact ih.trans jh

/-- Increase the first load. -/
def bump : Row → Row
  | [] => []
  | a :: r => a.up :: r

/-- A vacancy in front preserves raw steps even in a partial row. -/
theorem Step.bumped (h : Step f u v) : Step f (bump u) (bump v) := by
  induction h with
  | rev _ ih => exact ih.rev
  | slide l a b r =>
    cases l with
    | nil => exact .slide [] a.up b r
    | cons c l => exact .slide (c.up :: l) a b r
  | flip l P Q x y i j r ne h =>
    cases l with
    | nil => exact .flip [] P Q x y (i+1) j r ne h
    | cons c l => exact .flip (c.up :: l) P Q x y i j r ne h

/-- Each distinct adjacent swap gives a gap transfer or flip. -/
theorem Swap.project (h : Swap U V) (P : Option Bool) : Step true (scan P U) (scan P V) := by
  induction h generalizing P with
  | first a b r ne =>
    cases a <;> cases b
    · contradiction
    · rename_i x
      exact .rev (.slide [] (g P x 0) (g x (front r) (lead r)) (more r))
    · rename_i x
      exact .slide [] (g P x 0) (g x (front r) (lead r)) (more r)
    · rename_i x y
      exact .flip [] P (front r) x y 0 (lead r) (more r) (by simpa using ne) rfl
  | skip a _ ih =>
    cases a with
    | none => exact (ih P).bumped
    | some x =>
      have e := (ih (some x)).frame [g P x 0] []
      rw [List.append_nil,List.append_nil] at e
      exact e

/-- A transfer or flip reads as one adjacent exchange on a linked row.
An exterior gap in a nonfinal position is excluded by linkage. -/
theorem Step.read_swap (s : Step f u v) (h : Linked P u) : Swap (read u) (read v) := by
  induction s generalizing P with
  | rev s ih => exact (ih ((s.linked _).mpr h)).back
  | slide l a b r =>
    induction l generalizing P with
    | cons c l ih =>
      cases c with
      | mk Q R n =>
        cases R with
        | none => simp at h
        | some x =>
          rw [List.cons_append,linked_more] at h
          rw [List.cons_append,List.cons_append,read_cons,read_cons (g Q x n)]
          exact ((ih h.2).pre _).pre _
    | nil =>
      cases a with
      | mk Q R n =>
        cases R with
        | none => simp at h
        | some x =>
          have eq : holes (n+1) = holes n ++ [none] :=
            (List.replicate_append_replicate (m := 1)).symm
          simpa [read_cons,up,emit,eq,show holes (b.z+1) = none :: holes b.z from
              List.replicate_succ] using
            (Swap.first (some x) none (holes b.z ++ (emit b.right ++ read r)) (by simp)).pre (holes n)
  | flip l P Q x y i j r ne =>
    simpa [read_cons,emit] using (Swap.first (some x) (some y)
      (holes j ++ (emit Q ++ read r)) (by simp [ne])).pre (read l ++ holes i)

/-- Project an actual legal path. -/
theorem Walk.project (s : Reach F U V) : Route F (code U) (code V) := by
  induction s with
  | stay h => exact .stay ((legal_code _).mp h)
  | edge h k e => exact .edge ((legal_code _).mp h) ((legal_code _).mp k) (e.project none)
  | join _ _ ih jh => exact ih.join jh

/-- Every legal path of linked rows lifts to the actual word graph. -/
theorem Path.reading (s : Path F f u v) (h : Linked none u) : Reach F (read u) (read v) := by
  induction s with
  | stay g => exact .stay ((legal_read h).mpr g)
  | edge g t e =>
    exact .edge ((legal_read h).mpr g) ((legal_read ((e.linked _).mp h)).mpr t) (e.read_swap h)
  | join s _ ih jh => exact (ih h).join (jh (s.linked h))

/-- The gap graph and the graph of actual words agree on reachability. -/
theorem reach_iff : Reach F U V ↔ Route F (code U) (code V) := by
  refine ⟨Walk.project,fun h => ?_⟩
  simpa only [code,read_scan] using h.reading (scan_link _ _)

end TwoRules
