import ForbiddenGaps.EqDecode

/-!
# Within-bin orders and slides

Only exchanges of a vacancy with a marker are used to reorder a bin.
All intermediate words have exactly the same encoding.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- Reordering by adjacent vacancy-marker exchanges in either direction. -/
inductive Shuffle : Text → Text → Prop where
  | stay (U) : Shuffle U U
  | flip (L R : Text) : Shuffle (L ++ o :: x :: R) (L ++ x :: o :: R)
  | back {U V} : Shuffle U V → Shuffle V U
  | join {U V W} : Shuffle U V → Shuffle V W → Shuffle U W

/-- A shuffle works in any fixed exterior context. -/
theorem Shuffle.frame (h : Shuffle U V) (L R : Text) :
    Shuffle (L ++ U ++ R) (L ++ V ++ R) := by
  induction h with
  | stay => exact .stay _
  | flip l r => simpa using Shuffle.flip (L ++ l) (r ++ R)
  | back _ ih => exact ih.back
  | join _ _ ih jh => exact ih.join jh

/-- Carry along a fixed prefix. -/
theorem Shuffle.pre (h : Shuffle U V) (L : Text) : Shuffle (L ++ U) (L ++ V) := by
  simpa using h.frame L []

/-- Equal provisional encodings remain equal after any common prefix. -/
theorem same_body (h : body U = body V) (L : Text) : body (L ++ U) = body (L ++ V) := by
  induction L with
  | nil => exact h
  | cons t l ih =>
    cases t with
    | atom => exact congrArg (List.cons (inn 0 0)) ih
    | o => exact congrArg (touch up) ih
    | x => exact congrArg (touch mark) ih

/-- Shuffling preserves every bin and load. -/
theorem Shuffle.code_eq (h : Shuffle U V) : code U = code V := by
  induction h with
  | stay => rfl
  | flip l r =>
    have z := same_body (U := o :: x :: r) (V := x :: o :: r) rfl l
    exact congrArg (touch (fun a => out a.z a.x)) z
  | back _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

/-- A shuffle of a legal word is legal. -/
theorem Shuffle.legal (h : Shuffle U V) (g : Legal A U) : Legal A V := by
  rw [legal_code,← h.code_eq]
  exact (legal_code _).mp g

/-- Every shuffle of a legal word is realized entirely by slides. -/
theorem Shuffle.travel (h : Shuffle U V) (g : Legal A U) : Travel A f U V := by
  induction h with
  | stay => exact .stay g
  | flip l r =>
    exact .edge g ((Shuffle.flip l r).legal g)
      ⟨l,r,o,x,by simp,.inr (.inl rfl),rfl,rfl⟩
  | back h ih => exact (ih (h.back.legal g)).back
  | join h _ ih jh => exact (ih g).join (jh (h.legal g))

/-- Slide a marker past a whole block of vacancies. -/
theorem pastVacancies (n : Nat) (R : Text) :
    Shuffle (x :: (List.replicate n o ++ R)) (List.replicate n o ++ x :: R) := by
  induction n with
  | zero => exact .stay _
  | succ n ih =>
    rw [List.replicate_succ]
    exact (Shuffle.flip [] _).back.join (ih.pre [o])

/-- Slide a vacancy past a whole block of markers. -/
theorem pastMarkers (n : Nat) (R : Text) :
    Shuffle (o :: (List.replicate n x ++ R)) (List.replicate n x ++ o :: R) := by
  induction n with
  | zero => exact .stay _
  | succ n ih =>
    rw [List.replicate_succ]
    exact (Shuffle.flip [] _).join (ih.pre [x])

/-- A new marker can be written first in its own bin. -/
theorem markerFirst (a : Bin) (R : Text) :
    Shuffle (chunk a.mark ++ R) (x :: (chunk a ++ R)) := by
  simpa [chunk,mark,List.replicate_succ] using
    (pastVacancies a.z (List.replicate a.x x ++ R)).back

/-- A new vacancy can be written last in its own bin. -/
theorem vacancyLast (a : Bin) :
    Shuffle (chunk a.up) (chunk a ++ [o]) := by
  have eq : List.replicate (a.z+1) (o : NeutralWalk.Letter Unit) =
      List.replicate a.z o ++ [o] := (List.replicate_append_replicate (m := 1)).symm
  simpa [chunk,up,eq] using (pastMarkers a.x []).pre (List.replicate a.z o)

/-- An added marker is already last in the canonical order. -/
theorem markerLast (a : Bin) : chunk a.mark = chunk a ++ [x] := by
  have eq : List.replicate (a.x+1) (x : NeutralWalk.Letter Unit) =
      List.replicate a.x x ++ [x] := (List.replicate_append_replicate (m := 1)).symm
  simp [chunk,mark,eq]

/-- A word can be sorted separately in all bins without crossing a particle. -/
theorem sortBins (W : Text) : Shuffle W (render (code W)) := by
  induction W with
  | nil => exact .stay _
  | cons t W ih =>
    cases t with
    | atom s =>
      change Shuffle (dot :: W) (finish (first W :: rest W))
      rw [finish_cons]
      exact ih.pre [dot]
    | o =>
      change Shuffle (o :: W) (chunk (first W).up ++ finish (rest W))
      have eq : chunk (first W).up = o :: chunk (first W) := by
        simp [chunk,up,List.replicate_succ]
      rw [eq]
      exact ih.pre [o]
    | x =>
      exact (ih.pre [x]).join (markerFirst (first W) (finish (rest W))).back

end EqualEnds
