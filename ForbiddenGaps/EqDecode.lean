import ForbiddenGaps.EqProject

/-!
# Words representing prescribed bins

Rendering puts vacancies first in every bin. The final outer flag is
reconstructed from the absence of a following particle.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- Write an individual bin in a fixed order. -/
def chunk (a : Bin) : Text := List.replicate a.z o ++ List.replicate a.x x
/-- Print a suffix following the first bin. -/
def finish (r : Row) : Text := r.flatMap (fun a => dot :: chunk a)
/-- Print a prefix before another bin. -/
def start (l : Row) : Text := l.flatMap (fun a => chunk a ++ [dot])
/-- An actual word with the specified loads. -/
def render : Row → Text
  | [] => []
  | a :: r => chunk a ++ finish r

/-- The suffix has one delimiter before each of its bins. -/
theorem finish_cons (a : Bin) (r : Row) :
    finish (a :: r) = dot :: (chunk a ++ finish r) := by simp [finish]

/-- Split a rendered word at two arbitrary neighboring bins. -/
theorem render_pair (l : Row) (a b : Bin) (r : Row) :
    render (l ++ a :: b :: r) =
      start l ++ (chunk a ++ dot :: chunk b) ++ finish r := by
  cases l with
  | nil => simp [render,finish_cons,start]
  | cons c l =>
    have z : finish (l ++ a :: b :: r) = dot :: (start l ++ (chunk a ++ dot :: chunk b) ++ finish r) := by
      induction l with
      | nil => simp [finish_cons,start]
      | cons d l ih =>
        rw [List.cons_append,finish_cons,ih]
        simp [start]
    rw [List.cons_append,render,z]
    simp [start]

/-- Adding the marker part of a bin changes only the marker count. -/
theorem read_marks (n : Nat) (W : Text) :
    first (List.replicate n x ++ W) = ⟨(first W).side,(first W).z,(first W).x+n⟩ ∧
    rest (List.replicate n x ++ W) = rest W := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ,first,rest,ih.1,ih.2,mark,Nat.add_assoc]

/-- Adding the vacancy part of a bin changes only the vacancy count. -/
theorem read_holes (n : Nat) (W : Text) :
    first (List.replicate n o ++ W) = ⟨(first W).side,(first W).z+n,(first W).x⟩ ∧
    rest (List.replicate n o ++ W) = rest W := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ,first,rest,ih.1,ih.2,up,Nat.add_assoc]

/-- Read back a bin up to its provisional flag. -/
theorem read_chunk (a : Bin) (r : Row) :
    first (chunk a ++ finish r) = ⟨r.isEmpty,a.z,a.x⟩ ∧
    rest (chunk a ++ finish r) = rest (finish r) := by
  unfold chunk
  rw [List.append_assoc,(read_holes _ _).1,(read_holes _ _).2,
    (read_marks _ _).1,(read_marks _ _).2]
  cases r <;> simp [finish,first,out,inn,dot]

/-- The suffix after a particle has exactly its specified inner and final
outer bins. -/
theorem read_tail (h : flags r = List.replicate n false ++ [true]) :
    rest (finish r) = r := by
  induction n generalizing r with
  | zero =>
    obtain ⟨⟨s,i,k⟩,rfl,hs⟩ := List.map_eq_singleton_iff.mp
      (show r.map Bin.side = [true] from h)
    simp at hs
    subst s
    rw [finish_cons]
    change first _ :: rest _ = _
    rw [(read_chunk _ _).1,(read_chunk _ _).2]
    rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at h
    obtain ⟨⟨s,i,k⟩,t,rfl,hs,ht⟩ := List.map_eq_cons_iff.mp h
    simp at hs
    subst s
    have ne : t.isEmpty = false := by cases t <;> simp_all
    rw [finish_cons]
    change first _ :: rest _ = _
    rw [(read_chunk _ _).1,(read_chunk _ _).2,ih ht,ne]

/-- Every properly flagged row is exactly the encoding of its rendering. -/
theorem decode (h : flags w = shape p) : code (render w) = w := by
  cases w with
  | nil => cases p <;> simp [shape,flags] at h
  | cons a r =>
    have spec : a.side = true ∧ rest (finish r) = r := by
      cases p with
      | zero =>
        simp [flags,shape] at h
        exact ⟨h.1,by rw [h.2]; rfl⟩
      | succ n =>
        change a.side :: flags r = true :: (List.replicate n false ++ [true]) at h
        exact ⟨(List.cons.inj h).1,read_tail (List.cons.inj h).2⟩
    rw [render,code,(read_chunk _ _).1,(read_chunk _ _).2,spec.2]
    have t := spec.1
    cases a
    simp [out] at t ⊢
    exact t

/-- Realization with the original letter counts and infix condition. -/
theorem realize (h : Content p q e w) (t : Good A w) :
    Counts p q e (render w) ∧ Legal A (render w) := by
  rw [counts_iff,legal_code,decode h.1]
  exact ⟨h,t⟩

end EqualEnds
