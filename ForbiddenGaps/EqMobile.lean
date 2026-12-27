import ForbiddenGaps.EqPattern

/-!
# Moving free markers

A free marker can be routed to any position while all other loads are
fixed. The exposed form retains the outer flag of the first bin.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Add a marker to the first bin of a nonempty row. -/
def cap : Row → Row
  | [] => []
  | a :: l => a.mark :: l

/-- Moving the extra marker one place to the right changes no other data. -/
theorem pass (ha : ok A a) (hb : ok A b) (g : Good A r) :
    Route A (a.mark :: b :: r) (a :: b.mark :: r) :=
  .edge (by simp [hb,g]) (by simp [ha,g]) (.rev (.token [] a b r rfl))

/-- Transport a free marker through any legal prefix. -/
theorem carry (hl : Good A l) (ha : ok A a) (hr : Good A r) :
    Route A (cap (l ++ a :: r)) (l ++ a.mark :: r) := by
  induction l with
  | nil => exact .stay (by simp [cap,hr])
  | cons b l ih =>
    obtain ⟨hb,g⟩ := good_cons.mp hl
    have h := ih g
    rw [List.cons_append,List.cons_append]
    generalize eq : l ++ a :: r = t at h ⊢
    have gt : Good A t := by rw [← eq]; simp [g,ha,hr]
    cases t with
    | nil => simp at eq
    | cons d u =>
      obtain ⟨hd,gu⟩ := good_cons.mp gt
      exact .join (pass hb hd gu) (h.keep hb)

/-- Expose one extra marker at the first outer bin. -/
theorem Mobile.expose (m : Mobile A w) (g : Content p q e w) :
    ∃ a r, a.side = true ∧ Good A (a :: r) ∧ Route A w (a.mark :: r) := by
  obtain ⟨v,s,b,mem,hb⟩ := m
  obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨gl,t⟩ := good_cat.mp s.ends.2
  have gr := (good_cons.mp t).2
  have z := s.full.join (carry gl hb gr).back
  generalize eq : l ++ b :: r = u at z
  have gu : Good A u := by rw [← eq]; simp [gl,hb,gr]
  have f := (z.content g).1
  cases u with
  | nil => simp at eq
  | cons a u =>
    refine ⟨a,u,?_,gu,z⟩
    cases p <;> simp [flags,cap,mark,shape] at f <;> exact f.1

/-- Move every marker out of an empty right bin and into the unrestricted
left bin. -/
theorem takeTokens (zero : A 0) (ha : a.openBin) (s : Bool) (n : Nat) :
    Route A [a,⟨s,0,n⟩] [⟨a.side,a.z,a.x+n⟩,⟨s,0,0⟩] := by
  induction n generalizing a with
  | zero =>
    exact .stay (good_cons.mpr ⟨.inl ha,good_cons.mpr ⟨.inr zero,good_nil⟩⟩)
  | succ n ih =>
    have step := (pass (a := a) (b := ⟨s,0,n⟩) (A := A)
      (.inl ha) (.inr zero) good_nil).back
    rw [show a.x+(n+1) = a.x+1+n by omega]
    exact step.join (ih (a := a.mark) (.inr (Nat.succ_pos _)))

/-- With one marker on either side, merge both loads and both marker
counts in the left bin. -/
theorem merge (zero : A 0) (ha : 0 < a.x) (hb : 0 < b.x) :
    Route A [a,b] [⟨a.side,a.z+b.z,a.x+b.x⟩,b.blank] :=
  (pairLeft (A := A) (a := a) (b := b) (.inr ha) (.inr hb)).join
    (takeTokens zero (a := a.put (a.z+b.z)) (.inr ha) b.side b.x)

/-- Push an occupied last bin to the front using one extra marker.
Every bin after the first ends empty. -/
theorem push (zero : A 0) (g : Good A (a :: l)) (x : 0 < b.x) :
    ∃ c r, Route A (a.mark :: (l ++ [b])) (c :: r) ∧
      2 ≤ c.x ∧ load r = 0 ∧ marks r = 0 := by
  induction l generalizing a with
  | nil =>
    exact ⟨_,[b.blank],merge zero (a := a.mark) (Nat.succ_pos _) x,
      by simp [mark]; omega,rfl,rfl⟩
  | cons d l ih =>
    obtain ⟨ha,t⟩ := good_cons.mp g
    obtain ⟨c,r,h,two,z,m⟩ := ih t
    obtain ⟨hd,gl⟩ := good_cons.mp t
    have hb : ok A b := .inl (.inr x)
    have step := pass ha hd (r := l ++ [b]) (by simp [gl,hb])
    have gr := (good_cons.mp h.ends.2).2
    cases c with
    | mk s n k =>
      cases k with
      | zero => simp at two
      | succ k =>
        have pos : 0 < k := by simp at two; omega
        let y : Bin := ⟨s,n,k⟩
        have back := (pass ha (b := y) (.inl (.inr pos)) gr).back
        have last := (merge zero (a := a.mark) (b := y) (Nat.succ_pos _) pos).post gr
        exact ⟨_,y.blank :: r,((step.join (h.keep ha)).join back).join last,
          by simp [mark,y]; omega,by simp [load,blank,z],by simp [marks,blank,m]⟩

end EqualEnds
