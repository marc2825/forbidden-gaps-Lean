import ForbiddenGaps.WalkObstruction

/-!
# Exact size of the component in the three-arc obstruction

The converse in Theorem 5.1 only needs confinement. Here we also show
that every orientation is reachable, and give a duplicate-free indexing
of the entire component by the integers from zero through 2^e - 1.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- Equal numbers of remaining blocks give identical separators. -/
theorem sep_eq {l m : List Bool} (len : l.length = m.length) :
    sep (P := P) l = sep m := by
  cases l <;> cases m <;> simp_all [sep]

/-- A prescribed single-coordinate change is a single adjacent exchange.
The separator between blocks has the same size on both sides. -/
theorem toggle_exchange (d : Quad P) {l m : List Bool} (t : Toggle l m) :
    Exchange (train d l) (train d m) := by
  induction t with
  | here i l =>
    have ne : mid (P := P) i ≠ mid (!i) := by cases i <;> simp [mid]
    refine exchange_iff.mpr ⟨[atom d.p,o,o,atom d.q],
      atom d.r :: o :: o :: atom d.s :: (sep l ++ train d l),mid i,mid (!i),ne,?_⟩
    cases i <;> exact ⟨rfl,rfl⟩
  | @later i l m t ih =>
    have s := sep_eq (P := P) t.size
    have step := ih.frame (block d i ++ sep l) []
    simpa only [train,List.append_nil,List.append_assoc,s] using step

/-- The component graph is a hypercube. The orientation coding reflects
and preserves adjacency, and both words are legal by train_legal. -/
theorem cube_edges {d : Quad P} (f : Follows C d) (l m : List Bool) :
    Exchange (train d l) (train d m) ↔ Toggle l m := by
  refine ⟨?_,toggle_exchange d⟩
  intro step
  obtain ⟨n,t,eq⟩ := train_step f l step (train_legal C d m)
  have e := train_unique d eq
  exact e.symm ▸ t

/-- Change the orientation of the first block in any fixed prefix.
Different orientations exchange the two distinct central letters. -/
theorem switch_first (d : Quad P) (l : List Bool) (a : Word P) (i j : Bool)
    (u : Legal C barrier (a ++ train d (i :: l)))
    (v : Legal C barrier (a ++ train d (j :: l))) :
    Path C barrier (a ++ train d (i :: l)) (a ++ train d (j :: l)) := by
  by_cases eq : i = j
  · subst j
    exact .stay u
  have h : mid (P := P) i ≠ mid j := by cases i <;> cases j <;> simp_all [mid]
  refine .edge u v (exchange_iff.mpr
    ⟨a ++ [atom d.p,o,o,atom d.q],
     atom d.r :: o :: o :: atom d.s :: (sep l ++ train d l),mid i,mid j,h,?_⟩)
  cases i <;> cases j <;> simp_all [train,block,mid]

/-- All orientations of a suffix communicate if the prefix admits each
choice. Only switches of the internal marker and vacancy are used. -/
theorem switch_all (d : Quad P) {l m : List Bool} (len : l.length = m.length)
    (safe : ∀ y : List Bool, y.length = l.length → Legal C barrier (a ++ train d y)) :
    Path C barrier (a ++ train d l) (a ++ train d m) := by
  induction l generalizing a m with
  | nil =>
    cases m with
    | nil => exact .stay (safe [] rfl)
    | cons => simp at len
  | cons i l ih =>
    cases m with
    | nil => simp at len
    | cons j m =>
      have le : l.length = m.length := by simpa using len
      have first := switch_first d l a i j (safe _ rfl) (safe _ rfl)
      have ok (y : List Bool) (eq : y.length = l.length) :
          Legal C barrier ((a ++ block d j ++ sep l) ++ train d y) := by
        have u := safe (j :: y) (by simp [eq])
        rw [train,sep_eq (P := P) eq] at u
        simpa only [List.append_assoc] using u
      have last := ih le ok
      apply first.join
      rw [train,train,sep_eq (P := P) le]
      simpa only [List.append_assoc,sep_eq (P := P) le] using last

/-- Exact component membership. The only degrees of freedom are the
independent choices of the orientation in each block. -/
theorem component {d : Quad P} (f : Follows C d) (l : List Bool) (w : Word P) :
    Path C barrier (train d l) w ↔ ∃ m : List Bool, m.length = l.length ∧ w = train d m := by
  constructor
  · exact fun path => enclosed f path l rfl
  · rintro ⟨m,len,rfl⟩
    exact switch_all (a := []) d len.symm (fun y _ => train_legal C d y)

/-- Interpret orientations as the digits of a binary integer, least
significant digit first. -/
def value : List Bool → Nat
  | [] => 0
  | i :: l => (if i then 1 else 0) + 2 * value l

/-- The binary index fits in the prescribed number of bits. -/
theorem value_lt (l : List Bool) : value l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons i l ih =>
    rw [List.length_cons,Nat.pow_succ,value]
    cases i <;> simp <;> omega

/-- With fixed length the index determines every orientation. -/
theorem value_unique {l m : List Bool} (len : l.length = m.length)
    (eq : value l = value m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons i l ih =>
    cases m with
    | nil => simp at len
    | cons j m =>
      have le : l.length = m.length := by simpa using len
      cases i <;> cases j <;> simp only [value,Bool.false_eq_true,if_false,if_true] at eq
      · exact congrArg (List.cons false) (ih le (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih le (by omega))

/-- Extract exactly n binary digits, retaining leading zeros. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, k => (k % 2 == 1) :: bits n (k/2)

/-- The digit list has the prescribed length, also for zero. -/
theorem bits_length (n k : Nat) : (bits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [bits,ih]

/-- Every in-range index is recovered by reading its n digits. -/
theorem value_bits (n k : Nat) (h : k < 2^n) : value (bits n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.pow_zero] at h
    rw [bits,value]
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [bits,value,ih (k/2) (by omega)]
    simp only [beq_iff_eq]
    split <;> omega

/-- An explicit listing of the obstruction component by finite indices. -/
def vertex (d : Quad P) (e : Nat) (k : Fin (2^e)) : Word P :=
  train d (bits e k.val)

/-- A strengthening of Paper I, Theorem 5.1. For e markers the component
has exactly 2^e words, certified by an injective enumeration of its vertices. -/
theorem component_size {d : Quad P} (f : Follows C d) (l : List Bool) :
    (∀ i j : Fin (2^l.length), vertex d l.length i = vertex d l.length j → i = j) ∧
    (∀ w, Path C barrier (train d l) w ↔ ∃ i : Fin (2^l.length), vertex d l.length i = w) := by
  constructor
  · intro i j eq
    have e := congrArg value (train_unique d (l := bits l.length i.val)
      (m := bits l.length j.val) eq)
    rw [value_bits _ _ i.isLt,value_bits _ _ j.isLt] at e
    exact Fin.ext e
  · intro w
    rw [component f]
    constructor
    · rintro ⟨m,len,rfl⟩
      have lt : value m < 2 ^ l.length := by rw [← len]; exact value_lt m
      refine ⟨⟨value m,lt⟩,congrArg (train d) ?_⟩
      exact value_unique ((bits_length _ _).trans len.symm) (value_bits _ _ lt)
    · rintro ⟨i,rfl⟩
      exact ⟨_,bits_length l.length i.val,rfl⟩

end NeutralWalk
