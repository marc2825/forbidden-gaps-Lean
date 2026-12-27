import ForbiddenGaps.EqFour

/-!
# Projection to the punctured integer path

The edge index i is the smaller endpoint in Lean. It corresponds to
j = i + 1 in Paper I, Proposition 6.6.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Two consecutive allowed loads. -/
def Pair (A : Nat → Prop) (t : Nat) := A t ∧ A (t+1)
/-- The edge from i to i+1 remains in the integer path. -/
def Gate (A : Nat → Prop) (q i : Nat) :=
  ∃ t, Pair A t ∧ (t ≤ i ∨ i+1+t ≤ q)

/-- Connectivity in the path after deleting all forbidden edges. -/
inductive Line (A : Nat → Prop) (q : Nat) : Nat → Nat → Prop where
  | stay (i) : i ≤ q → Line A q i i
  | edge (i) : i < q → Gate A q i → Line A q i (i+1)
  | rev {i j} : Line A q i j → Line A q j i
  | join {i j k} : Line A q i j → Line A q j k → Line A q i k

/-- An unmarked inner bin traversing two consecutive loads gives a pair. -/
theorem pair_of_step (s : a.side = false) (x : a.x = 0) (h : ok A a) (g : ok A a.up) :
    Pair A a.z := by
  simp [ok,openBin,s,x,up] at h g
  exact ⟨h,g⟩

/-- Every legal transfer projects to a point or an allowed edge. -/
theorem Step.project (s : Step true u v) (g : Four A q u) (t : Four A q v) :
    Line A q (left u) (left v) := by
  induction s with
  | rev _ ih => exact .rev (ih t g)
  | token l a b r =>
    have eq : left (l ++ a.mark :: b :: r) = left (l ++ a :: b.mark :: r) := by
      cases l with
      | nil => rfl
      | cons _ l => cases l <;> rfl
    rw [eq]
    exact .stay _ g.bound
  | water l a b r =>
    cases l with
    | nil =>
      have eq : left ([] ++ a.up :: b :: r) = left ([] ++ a :: b.up :: r) := by
        simp [left,up]; omega
      rw [eq]
      exact .stay _ g.bound
    | cons c l =>
      cases l with
      | cons d l => exact .stay _ g.bound
      | nil =>
        obtain ⟨⟨f,z,x⟩,gu⟩ := g
        have gv := t.2
        change (c :: a :: b.up :: r).map Bin.side = [true,false,false,true] at f
        simp [up] at f
        simp [load,marks,up] at z x
        simp only [List.singleton_append,good_cons] at gu gv
        change Line A q (c.z+a.z) (c.z+(a.z+1))
        apply Line.edge _ (by omega)
        by_cases y : a.x = 0
        · exact ⟨a.z,pair_of_step f.2.1 y gu.2.1 gv.2.1,.inl (by omega)⟩
        · exact ⟨b.z,pair_of_step f.2.2.1 (by omega) gv.2.2.1 gu.2.2.1,.inr (by omega)⟩

/-- Project a path, preserving the fixed content at every stage. -/
theorem Path.project (s : Route A u v) (g : Four A q u) : Line A q (left u) (left v) := by
  induction s with
  | stay => exact .stay _ g.bound
  | edge a b h => exact h.project g ⟨(Path.edge a b h).content g.1,b⟩
  | join r _ ih jh => exact .join (ih g) (jh ⟨r.content g.1,r.ends.2⟩)

/-- A legal transfer between the two middle bins realizes the edge
between the corresponding centers. -/
theorem middle (zero : A 0) {s t : Nat} (z : i+j+(k+1+n) = q) (x : s+t = 1)
    (a : ok A (inn j s)) (b : ok A (inn (j+1) s))
    (c : ok A (inn k t)) (d : ok A (inn (k+1) t)) :
    Route A (center (i+j) (q-(i+j))) (center (i+j+1) (q-(i+j+1))) := by
  have g : Four A q [out i 0,inn j s,inn (k+1) t,out n 0] := by
    exact ⟨⟨rfl,by simp [load,inn,out]; omega,by simp [marks,inn,out,x]⟩,by simp [a,d]⟩
  have h : Four A q [out i 0,inn (j+1) s,inn k t,out n 0] := by
    exact ⟨⟨rfl,by simp [load,inn,out]; omega,by simp [marks,inn,out,x]⟩,by simp [b,c]⟩
  have edge := Path.edge g.2 h.2 (Step.water (f := true) [out i 0] (inn j s) (inn k t) [out n 0])
  exact ((g.normalize zero).back.join edge).join (h.normalize zero)

/-- Every surviving edge has a lift. One side uses an allowed pair and
the other side is protected by the sole marker. -/
theorem Gate.lift (h : Gate A q i) (zero : A 0) (small : i < q) :
    Route A (center i (q-i)) (center (i+1) (q-(i+1))) := by
  obtain ⟨t,⟨x,y⟩,z⟩ := h
  rcases z with l | r
  · have step := middle (q := q) (i := i-t) (j := t) (k := 0) (n := q-(i+1))
      (s := 0) (t := 1) zero (by omega) rfl (.inr x) (.inr y)
      (ok_mark _ (inn 0 0)) (ok_mark _ (inn 1 0))
    rw [Nat.sub_add_cancel l] at step
    exact step
  · exact middle (i := i) (j := 0) (k := t) (n := q-(i+1+t)) (s := 1) (t := 0)
      zero (by omega) rfl (ok_mark _ (inn 0 0)) (ok_mark _ (inn 1 0)) (.inr x) (.inr y)

/-- Lift an arbitrary path on the line between canonical representatives. -/
theorem Line.lift (h : Line A q i j) (zero : A 0) :
    Route A (center i (q-i)) (center j (q-j)) := by
  induction h with
  | stay _ h => exact .stay (center_ok zero h).2
  | edge _ h g => exact g.lift zero h
  | rev _ ih => exact ih.back
  | join _ _ ih jh => exact ih.join jh

/-- Proposition 6.6, second assertion, including the converse lift. -/
theorem four_iff (zero : A 0) (g : Four A q u) (h : Four A q v) :
    Route A u v ↔ Line A q (left u) (left v) :=
  ⟨fun s => s.project g,fun s =>
    ((g.normalize zero).join (s.lift zero)).join (h.normalize zero).back⟩

end EqualEnds
