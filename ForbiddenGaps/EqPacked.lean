import ForbiddenGaps.EqCompartments

/-!
# The packed word in the full version of Paper I

Full version, Proposition 6.7(a) and the reference vertex in (b).
The content without vacancies includes the case of no markers.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- An obstruction under condition (i) requires positive vacancy load. -/
theorem Budget.positive (h : Budget A p q e) (zero : A 0) (pos : 0 < e) : 0 < q := by
  obtain ⟨_,_,k,_,bad,t⟩ := h
  have nz : k ≠ 0 := by intro y; subst k; contradiction
  have := Nat.le_mul_of_pos_left k pos
  omega

/-- Full Proposition 6.7(a), with at most two end letters and at least
one neutral letter. -/
theorem at_most_two (zero : A 0) (pos : 0 < e) (small : p ≤ 2) :
    ¬ Separated A p q e := by
  rw [separated_iff,bin_criterion zero pos]
  rintro (⟨h,_⟩ | ⟨h,_⟩) <;> omega

/-- Full Proposition 6.7(a), without vacancies, including marker count zero. -/
theorem no_vacancies (zero : A 0) (p e : Nat) : ¬ Separated A p 0 e := by
  by_cases pos : 0 < e
  · rw [separated_iff,bin_criterion zero pos]
    rintro (h | ⟨_,_,x,_⟩)
    · exact Nat.lt_irrefl _ (h.positive zero pos)
    · omega
  have z : e = 0 := by omega
  subst e
  rw [separated_iff]
  rintro ⟨u,v,⟨f,l,m⟩,⟨g,k,n⟩,h,_,no⟩
  have eq : u = v := by
    calc
      u = _ := blanks l m
      _ = _ := congrArg (List.map (fun s => (⟨s,0,0⟩ : Bin))) (f.trans g.symm)
      _ = v := (blanks k n).symm
  subst v
  exact no (.stay h)

/-- The reference word in full Proposition 6.7(b), with markers last. -/
def packed (p q e : Nat) : Text := run q ++ (List.replicate p dot ++ List.replicate e x)

/-- Ordinary letter counts of the reference vertex. -/
theorem packed_counts (p q e : Nat) : Counts p q e (packed p q e) := by
  have c (n : Nat) (s t : NeutralWalk.Letter Unit) :
      (List.replicate n s).count t = if s = t then n else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases h : s = t
      · subst s; simp
      · simp [List.replicate_succ,h,ih]
  simp [Counts,packed,run,List.count_append,c,dot]

/-- Read the first bin of a word consisting entirely of markers. -/
theorem markers_only (e : Nat) :
    first (List.replicate e x) = out 0 e ∧ rest (List.replicate e x) = [] := by
  simpa [first,rest,out] using read_marks e []

/-- The last bin contains all markers after a nonempty particle block.
All intervening unmarked bins have zero load. -/
theorem packed_tail (p e : Nat) :
    rest (List.replicate (p+1) dot ++ List.replicate e x) =
      List.replicate p (inn 0 0) ++ [out 0 e] := by
  induction p with
  | zero =>
    change first (List.replicate e x) :: rest (List.replicate e x) = _
    rw [(markers_only _).1,(markers_only _).2]
    rfl
  | succ p ih =>
    rw [List.replicate_succ,List.cons_append,rest,ih]
    rw [List.replicate_succ,List.replicate_succ]
    rfl

/-- The reference word is admissible and has a free marker. -/
theorem packed_ok (zero : A 0) (pos : 0 < e) (p q : Nat) :
    Vertex A p q e (packed p q e) ∧ Mobile A (code (packed p q e)) := by
  have g : Good A (code (packed p q e)) := by
    simp only [code,packed,run,(read_holes _ _).2,good_cons]
    refine ⟨ok_out _ _ _,?_⟩
    cases p with
    | zero => exact (markers_only e).2.symm ▸ good_nil
    | succ p =>
      rw [packed_tail]
      have t : Good A (List.replicate p (inn 0 0)) := by
        induction p with
        | zero => exact good_nil
        | succ p ih => rw [List.replicate_succ]; exact good_cons.mpr ⟨.inr zero,ih⟩
      simp [t]
  refine ⟨⟨packed_counts _ _ _,(legal_code _).mpr g⟩,_,.stay g,?_⟩
  cases e with
  | zero => contradiction
  | succ e =>
    cases p with
    | zero =>
      refine ⟨out q e,?_,ok_out _ _ _⟩
      simp [packed,code,run,(read_holes _ _).1,(markers_only _).1,mark,out]
    | succ p =>
      refine ⟨out 0 e,?_,ok_out _ _ _⟩
      simp only [code,packed,run,(read_holes _ _).2,packed_tail]
      simp [out,mark]

end EqualEnds
