import ForbiddenGaps.EqSweep

/-!
# Three particles and one marker

The sum in the first two bins parametrizes connected fibers even if
one of the occupied bins has a forbidden vacancy load.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Four bins, one neutral letter and q vacancies. -/
def Four (A : Nat → Prop) (q : Nat) (w : Row) := Content 3 q 1 w ∧ Good A w
/-- Number of vacancies to the left of the second particle. -/
def left : Row → Nat
  | a :: b :: _ => a.z + b.z
  | _ => 0

/-- A standard representative for prescribed loads on the two sides. -/
def center (i j : Nat) := [out i 0,inn 0 1,inn 0 0,out j 0]

/-- Every point of the integer interval occurs. -/
theorem center_ok (zero : A 0) (h : i ≤ q) : Four A q (center i (q-i)) := by
  refine ⟨⟨rfl,?_,rfl⟩,?_⟩
  · simp [center,load,out,inn]; omega
  · simp [center,ok,openBin,out,inn,zero]

/-- Unpack the flags, counts and local constraints. -/
theorem Four.unpack (g : Four A q w) :
    ∃ i j k n a b c d, w = [out i a,inn j b,inn k c,out n d] ∧
      i+j+(k+n) = q ∧ a+b+(c+d) = 1 ∧ ok A (inn j b) ∧ ok A (inn k c) := by
  obtain ⟨⟨f,z,x⟩,t⟩ := g
  change w.map Bin.side = [true,false,false,true] at f
  obtain ⟨⟨s,i,a⟩,_,rfl,sa,h⟩ := List.map_eq_cons_iff.mp f
  obtain ⟨⟨u,j,b⟩,_,rfl,sb,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨⟨v,k,c⟩,_,rfl,sc,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨⟨y,n,d⟩,rfl,sd⟩ := List.map_eq_singleton_iff.mp h
  simp at sa sb sc sd
  subst s u v y
  simp only [load,marks] at z x
  simp only [good_cons] at t
  exact ⟨i,j,k,n,a,b,c,d,rfl,by omega,by omega,t.2.1,t.2.2.1⟩

/-- The left count lies in the allowed range. -/
theorem Four.bound (g : Four A q w) : left w ≤ q := by
  obtain ⟨i,j,k,n,a,b,c,d,rfl,z,_⟩ := g.unpack
  change i+j ≤ q
  omega

/-- The marked left pair can always be emptied into its outer bin. -/
theorem clearL {s t : Nat} (h : s+t = 1) (g : ok A (inn j t)) (i : Nat) :
    Route A [out i s,inn j t] [out (i+j) 0,inn 0 1] := by
  have move : Route A [out i 0,inn j 1] [out (i+j) 0,inn 0 1] :=
    pairLeft (a := out i 0) (b := inn j 1) (.inl rfl) (.inr (Nat.succ_pos 0))
  rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact move
  · exact (pass (ok_out _ i 0) g good_nil).join move

/-- The marked right pair can always be emptied into its outer bin. -/
theorem clearR {s t : Nat} (h : s+t = 1) (g : ok A (inn k s)) (n : Nat) :
    Route A [inn k s,out n t] [inn 0 1,out (k+n) 0] := by
  have move : Route A [inn k 1,out n 0] [inn 0 1,out (k+n) 0] := by
    rw [Nat.add_comm k n]
    exact pairRight (a := inn k 1) (b := out n 0) (.inr (Nat.succ_pos 0)) (.inl rfl)
  rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (pass g (ok_out _ n 0) good_nil).back.join move
  · exact move

/-- Move the marker between the middle bins when their loads are allowed. -/
theorem cross (hj : ok A (inn j 0)) (hk : ok A (inn k 0)) (i n : Nat) :
    Route A [out i 0,inn j 1,inn k 0,out n 0] [out i 0,inn j 0,inn k 1,out n 0] :=
  (pass hj hk (r := [out n 0]) (by simp)).keep (ok_out _ _ _)

/-- All rows in a fixed fiber reach its center. -/
theorem Four.normalize (g : Four A q w) (zero : A 0) :
    Route A w (center (left w) (q-left w)) := by
  obtain ⟨i,j,k,n,a,b,c,d,rfl,z,x,hj,hk⟩ := g.unpack
  change Route A _ (center (i+j) (q-(i+j)))
  rw [show q-(i+j) = k+n by omega]
  have gz : ok A (inn 0 0) := .inr zero
  have last := (cross gz gz (i+j) (k+n)).back
  by_cases hl : a+b = 1
  · have : c = 0 := by omega
    subst c
    have : d = 0 := by omega
    subst d
    have first := (clearL hl hj i).post (r := [inn k 0,out n 0]) (by simp [hk])
    have second := cross gz hk (i+j) n
    have third := (clearR (s := 1) (t := 0) (k := k) (A := A) rfl (ok_mark _ (inn k 0)) n).pre
      (l := [out (i+j) 0,inn 0 0]) (by simp [gz])
    exact ((first.join second).join third).join last
  · have : a = 0 := by omega
    subst a
    have : b = 0 := by omega
    subst b
    have first := (clearR (t := d) (by omega) hk n).pre
      (l := [out i 0,inn j 0]) (by simp [hj])
    have second := (cross hj gz i (k+n)).back
    have third := (clearL (s := 0) (t := 1) (j := j) (A := A) rfl (ok_mark _ (inn j 0)) i).post
      (r := [inn 0 0,out (k+n) 0]) (by simp [gz])
    exact (first.join second).join third

end EqualEnds
