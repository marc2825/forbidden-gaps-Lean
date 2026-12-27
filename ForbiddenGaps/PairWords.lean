import ForbiddenGaps.PairPaths

/-!
# Words with one vacancy symbol

The two gap rules are interpreted as forbidden contiguous factors.
The encoding is bijective on linked rows with exterior endpoints.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

abbrev Word := List (Option Bool)
abbrev holes (n : Nat) : Word := List.replicate n none
variable {U V W L R : Word}

/-- First particle, if any. -/
def front : Word → Option Bool
  | [] => none
  | none :: w => front w
  | some x :: _ => some x
/-- Initial run of vacancies. -/
def lead : Word → Nat
  | none :: w => lead w+1
  | _ => 0
/-- Gaps after the first particle. -/
def more : Word → Row
  | [] => []
  | none :: w => more w
  | some x :: w => g x (front w) (lead w) :: more w
/-- Include the gap before the first particle with a specified left end. -/
def scan (P : Option Bool) (W : Word) := g P (front W) (lead W) :: more W
abbrev code := scan none

/-- Place a particle if a right endpoint exists. -/
def emit : Option Bool → Word
  | none => []
  | some x => [some x]
/-- Read the gaps from left to right, printing each right endpoint once. -/
def read (w : Row) := w.flatMap (fun a => holes a.z ++ emit a.right)

/-- Read consecutive fragments by concatenation. -/
@[simp] theorem read_cat (l r : Row) : read (l ++ r) = read l ++ read r := by simp [read]
/-- Read the first gap followed by the remaining row. -/
theorem read_cons (a : Gap) (r : Row) : read (a :: r) = holes a.z ++ (emit a.right ++ read r) := by
  simp [read]

/-- Scanning always produces matching endpoints. -/
theorem scan_link (P : Option Bool) (W : Word) : Linked P (scan P W) := by
  induction W generalizing P with
  | nil => exact .last _ _
  | cons a W ih =>
    cases a with
    | some x => exact .next P x 0 (ih x)
    | none =>
      have t := ih P
      rw [scan,linked_iff] at t ⊢
      exact t

/-- Vacancies before a word increase only the initial load. -/
theorem holes_stats (i : Nat) (W : Word) :
    front (holes i ++ W) = front W ∧ lead (holes i ++ W) = lead W+i ∧
    more (holes i ++ W) = more W := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    unfold holes at *
    simp [List.replicate_succ,front,lead,more,ih.1,ih.2.1,ih.2.2,Nat.add_assoc]

/-- Reading after scanning recovers the exact word. -/
theorem read_scan (P : Option Bool) (W : Word) : read (scan P W) = W := by
  induction W generalizing P with
  | nil => rfl
  | cons a W ih =>
    cases a with
    | some x => exact congrArg (List.cons (some x)) (ih x)
    | none =>
      rw [scan,read_cons]
      simp only [lead,front,more,holes,List.replicate_succ,List.cons_append]
      have h := ih P
      rw [scan,read_cons] at h
      exact congrArg (List.cons none) h

/-- Scanning after reading recovers every linked row. -/
theorem scan_read (h : Linked P w) : scan P (read w) = w := by
  induction h with
  | last P n =>
    rw [read_cons]
    change scan P (holes n ++ []) = _
    simp only [scan,(holes_stats _ _).1,(holes_stats _ _).2.1,(holes_stats _ _).2.2]
    simp [front,lead,more]
  | @next P x n r _ ih =>
    rw [read_cons]
    change scan P (holes n ++ some x :: read r) = _
    simp only [scan,(holes_stats _ _).1,(holes_stats _ _).2.1,(holes_stats _ _).2.2]
    simp only [front,lead,more,Nat.zero_add]
    exact congrArg (List.cons _) ih

/-- Forbidden-factor definition on the original three-letter alphabet. -/
def Legal (F : Rules) (W : Word) :=
  ∀ x y k, (some x :: (holes k ++ [some y])) <:+: W → (mid x y k).allow F k

/-- Recognize a vacancy block ending with the next particle. -/
theorem entry (y : Bool) (k : Nat) (W : Word) :
    holes k ++ [some y] <+: W ↔ front W = some y ∧ lead W = k := by
  induction k generalizing W with
  | zero =>
    cases W with
    | nil => simp [front]
    | cons t W => cases t <;> simp [List.cons_prefix_cons,front,lead,eq_comm]
  | succ k ih =>
    cases W with
    | nil => simp [holes,List.replicate_succ,front]
    | cons t W =>
      unfold holes at *
      cases t <;> simp [List.replicate_succ,List.cons_prefix_cons,front,lead,ih]

/-- A new letter adds at most one new restriction. -/
theorem legal_cons (s : Option Bool) (W : Word) :
    Legal F (s :: W) ↔ (∀ x y, some x = s → front W = some y →
      (mid x y (lead W)).allow F (lead W)) ∧ Legal F W := by
  unfold Legal
  simp only [List.infix_cons_iff,List.cons_prefix_cons,entry]
  constructor
  · intro h
    exact ⟨fun x y e g => h x y _ (.inl ⟨e,g,rfl⟩),fun x y k m => h x y k (.inr m)⟩
  · rintro ⟨a,b⟩ x y k (⟨e,g,rfl⟩|m)
    · exact a x y e g
    · exact b x y k m

/-- The infix condition checks exactly the gaps following a particle. -/
theorem legal_more (W : Word) : Legal F W ↔ Good F (more W) := by
  induction W with
  | nil =>
    refine iff_of_true ?_ good_nil
    rintro x y k ⟨l,r,h⟩
    simp at h
  | cons t W ih =>
    rw [legal_cons,ih]
    cases t with
    | none => simp [more]
    | some p =>
      cases h : front W with
      | none => simp [more,ok,h,allow]
      | some q => simp [more,ok,h]

/-- The original word and its complete row are legal simultaneously. -/
theorem legal_code (W : Word) : Legal F W ↔ Good F (code W) := by
  have a : (g none (front W) (lead W)).ok F := by cases front W <;> trivial
  rw [legal_more,code,scan,good_cons]
  simp [a]

/-- Reading a linked row is legal exactly when every gap is legal. -/
theorem legal_read (h : Linked none w) : Legal F (read w) ↔ Good F w := by
  rw [legal_code,code,scan_read h]

end TwoRules
