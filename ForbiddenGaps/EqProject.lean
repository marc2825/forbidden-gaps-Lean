import ForbiddenGaps.EqWords

/-!
# Projecting actual adjacent swaps

Slides are defined by the exchanged letters. Exchanges of a vacancy
with the neutral letter preserve the row.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- Exchange of distinct neighbors, restricted to vacancy swaps when
marker transfers are disabled. -/
def Swap (f : Bool) (U V : Text) :=
  ∃ (L R : Text) (s t : NeutralWalk.Letter Unit), s ≠ t ∧ (f = true ∨ s = o ∨ t = o) ∧
    U = L ++ s :: t :: R ∧ V = L ++ t :: s :: R

/-- Paths in the actual word graph, with or without marker transfers. -/
inductive Travel (A : Nat → Prop) (f : Bool) : Text → Text → Prop where
  | stay {U} : Legal A U → Travel A f U U
  | edge {U V} : Legal A U → Legal A V → Swap f U V → Travel A f U V
  | join {U V W} : Travel A f U V → Travel A f V W → Travel A f U W

/-- Reverse any adjacent swap. -/
theorem Swap.back (h : Swap f U V) : Swap f V U := by
  obtain ⟨l,r,s,t,n,m,a,b⟩ := h
  exact ⟨l,r,t,s,Ne.symm n,m.imp_right Or.symm,b,a⟩

/-- Reverse a word path. -/
theorem Travel.back (h : Travel A f U V) : Travel A f V U := by
  induction h with
  | stay g => exact .stay g
  | edge g t s => exact .edge t g s.back
  | join _ _ ih jh => exact jh.join ih

/-- With all swaps enabled we recover the graph of Section 5 exactly. -/
theorem travel_iff : Travel A true U V ↔ Reach A U V := by
  constructor
  · intro h
    induction h with
    | stay g => exact .stay g
    | edge a b s =>
      obtain ⟨l,r,u,v,n,_,p⟩ := s
      exact .edge a b (NeutralWalk.exchange_iff.mpr ⟨l,r,u,v,n,p⟩)
    | join _ _ ih jh => exact .join ih jh
  · intro h
    induction h with
    | stay g => exact .stay g
    | edge a b s =>
      obtain ⟨l,r,u,v,n,p⟩ := NeutralWalk.exchange_iff.mp s
      exact .edge a b ⟨l,r,u,v,n,.inl rfl,p⟩
    | join _ _ ih jh => exact .join ih jh

/-- Apply a transformation to the first bin. -/
def touch (g : Bin → Bin) : Row → Row
  | [] => []
  | a :: l => g a :: l

/-- A transformation commuting with both increments preserves raw steps. -/
theorem Step.touching (s : Step f u v) (g : Bin → Bin)
    (hz : ∀ a, g a.up = (g a).up) (hx : ∀ a, g a.mark = (g a).mark) :
    Step f (touch g u) (touch g v) := by
  induction s with
  | rev _ ih => exact .rev ih
  | water l a b r =>
    cases l with
    | nil =>
      simp only [List.nil_append,touch,hz]
      exact .water [] _ _ _
    | cons c l => exact .water (g c :: l) _ _ _
  | token l a b r h =>
    cases l with
    | nil =>
      simp only [List.nil_append,touch,hx]
      exact .token [] _ _ _ h
    | cons c l => exact .token (g c :: l) _ _ _ h

/-- A step or an equality is preserved by a fixed prefix of letters. -/
theorem extend (h : body U = body V ∨ Step f (body U) (body V)) (L : Text) :
    body (L ++ U) = body (L ++ V) ∨ Step f (body (L ++ U)) (body (L ++ V)) := by
  induction L with
  | nil => exact h
  | cons t l ih =>
    rcases ih with e | s
    · left
      cases t with
      | atom => exact congrArg (List.cons (inn 0 0)) e
      | o => exact congrArg (touch up) e
      | x => exact congrArg (touch mark) e
    · right
      cases t with
      | atom => simpa only [List.append_nil] using s.frame [inn 0 0] []
      | o => exact s.touching up (fun _ => rfl) (fun _ => rfl)
      | x => exact s.touching mark (fun _ => rfl) (fun _ => rfl)

/-- A word exchange is either invisible or exactly one bin transfer. -/
theorem Swap.project (s : Swap f U V) : code U = code V ∨ Step f (code U) (code V) := by
  obtain ⟨l,r,y,z,ne,m,rfl,rfl⟩ := s
  have base : body (y :: z :: r) = body (z :: y :: r) ∨
      Step f (body (y :: z :: r)) (body (z :: y :: r)) := by
    cases y <;> cases z <;> simp at ne m
    · exact .inr (.water [] (inn 0 0) (first r) (rest r))
    · exact .inr (.token [] (inn 0 0) (first r) (rest r) m)
    · exact .inr (.rev (.water [] (inn 0 0) (first r) (rest r)))
    · exact .inl rfl
    · exact .inr (.rev (.token [] (inn 0 0) (first r) (rest r) m))
    · exact .inl rfl
  let outer := fun a : Bin => out a.z a.x
  rcases extend base l with e | t
  · exact .inl (congrArg (touch outer) e)
  · exact .inr (t.touching outer (fun _ => rfl) (fun _ => rfl))

/-- Every actual word path projects to a bin path of the same type. -/
theorem Travel.project (h : Travel A f U V) : Path A f (code U) (code V) := by
  induction h with
  | stay g => exact .stay ((legal_code _).mp g)
  | edge g t s =>
    rcases s.project with e | p
    · rw [e]
      exact .stay ((legal_code _).mp t)
    · exact .edge ((legal_code _).mp g) ((legal_code _).mp t) p
  | join _ _ ih jh => exact ih.join jh

end EqualEnds
