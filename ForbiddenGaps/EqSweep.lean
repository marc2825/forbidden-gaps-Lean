import ForbiddenGaps.EqClear

/-!
# The mobile component

Paper I, Proposition 6.6, first assertion. One marker suffices if
one vacancy is allowed or there is at most one inner bin.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A cleared prefix is flexible when one is an allowed load. -/
theorem flexibleZeros (one : A 1) (z : load l = 0) : ∀ c ∈ l, Loose A c := by
  intro c mem
  obtain ⟨u,v,rfl,_⟩ := List.eq_append_cons_of_mem mem
  have x : c.z = 0 := by simp [load] at z; exact z.2.1
  exact .inl (.inr (by simpa [up,x] using one))

/-- Clear the next bin into the outer bin through a previously cleared
prefix, bringing the protective marker back after every transfer. -/
theorem clearOne (zero : A 0) (one : A 1) (ha : a.side = true)
    (gl : Good A l) (gr : Good A r) (z : load l = 0)
    (ml : marks l = 0) (mr : marks r = 0) : Settles A (a.mark :: (l ++ r)) := by
  induction r generalizing a l with
  | nil =>
    exact ⟨a.mark,l ++ [],.stay (by simp [gl]),by simp [z],by simp [ml]⟩
  | cons b r ih =>
    obtain ⟨hb,t⟩ := good_cons.mp gr
    have ga : ok A a := .inl (.inl ha)
    have first := carry (l := a :: l) (by simp [ga,gl]) hb t
    let d := a.put (a.z+b.z)
    let c := b.put 0
    have gd : ok A d := .inl (.inl ha)
    have gc : ok A c := .inr zero
    have mid : Route A (a :: (l ++ b.mark :: r)) (d :: (l ++ c.mark :: r)) := by
      simpa using ((emptyRight (a := a) (b := b.mark) (.inl ha)
        (.inr (Nat.succ_pos _)) gl (flexibleZeros one z)).full.post t)
    have last := (carry (l := d :: l) (by simp [gd,gl]) gc t).back
    simp only [marks,Nat.add_eq_zero_iff] at mr
    have next := ih (a := d) (l := l ++ [c]) ha (by simp [gl,gc]) t
      (by simp [load,c,put,z]) (by simp [marks,c,put,ml,mr.1]) mr.2
    have s : Route A (a.mark :: (l ++ b :: r)) (d.mark :: ((l ++ [c]) ++ r)) := by
      rw [List.append_assoc]
      exact (first.join mid).join last
    exact next.before s

/-- If there are at most two particles, one marker can protect the only
possible inner bin throughout the procedure. -/
theorem clearShort (zero : A 0) (small : p ≤ 2) (ha : a.side = true)
    (gr : Good A r) (x : marks r = 0) (f : flags (a.mark :: r) = shape p) :
    Settles A (a.mark :: r) := by
  have ga : ok A a := .inl (.inl ha)
  have op : a.mark.openBin := .inr (Nat.succ_pos _)
  have len : r.length = p := by
    have h := congrArg List.length f
    rw [shape_len] at h
    simpa [flags] using h
  cases r with
  | nil => exact ⟨_,[],.stay (by simp),rfl,rfl⟩
  | cons b r =>
    cases r with
    | nil =>
      have pp : p = 1 := len.symm
      have h : b.side = true := by simpa [pp,flags,shape,mark,ha] using f
      exact ⟨_,[b.put 0],pairLeft op (.inl h),rfl,x⟩
    | cons c r =>
      have t : r = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at len
        omega
      subst r
      have pp : p = 2 := len.symm
      have hc : c.side = true := by
        simp [pp,flags,shape,mark,ha,List.replicate_succ] at f
        exact f.2
      obtain ⟨gb,gc⟩ := good_cons.mp gr
      have first := pass ga gb gc
      let d := a.put (a.z+b.z)
      let y := b.put 0
      have middle : Route A [a,b.mark,c] [d,y.mark,c] :=
        (pairLeft (a := a) (b := b.mark) (.inl ha) (.inr (Nat.succ_pos _))).post gc
      have last := (emptyRight (a := d) (b := c) (l := [y.mark]) (A := A)
        (.inl ha) (.inl hc) (by simp) (by
          intro u m
          simp at m
          subst u
          exact .inl (.inl (.inr (Nat.succ_pos _))))).full
      have back := (pass (A := A) (a := d.put (d.z+c.z)) (b := y) (r := [c.put 0])
        (.inl (.inl ha)) (.inr zero) (by simp [show ok A (c.put 0) from .inr zero])).back
      exact ⟨_,[y,c.put 0],((first.join middle).join last).join back,rfl,x⟩

/-- Every mobile row reaches the canonical row in each of the three
regimes of Proposition 6.6. -/
theorem Mobile.home (m : Mobile A w) (g : Content p q e w) (zero : A 0)
    (reg : 2 ≤ e ∨ A 1 ∨ p ≤ 2) : Route A w (EqualEnds.home p q e) := by
  obtain ⟨a,r,ha,t,s⟩ := m.expose g
  obtain ⟨f,_,cnt⟩ := s.content g
  have gr := (good_cons.mp t).2
  apply Settles.home _ g
  apply Settles.before _ s
  by_cases h : 0 < marks (a :: r)
  · exact settleTwo zero ha t h
  simp only [marks,mark] at cnt h
  have x : marks r = 0 := by omega
  rcases reg with large | one | small
  · omega
  · exact clearOne zero one ha good_nil gr rfl rfl x
  · exact clearShort zero small ha gr x f

/-- Proposition 6.6, first assertion, for any pair of mobile rows. -/
theorem mobile_connected (zero : A 0) (reg : 2 ≤ e ∨ A 1 ∨ p ≤ 2)
    (gu : Content p q e u) (gv : Content p q e v)
    (hu : Mobile A u) (hv : Mobile A v) : Route A u v :=
  (hu.home gu zero reg).join (hv.home gv zero reg).back

end EqualEnds
