import ForbiddenGaps.EqMobile

/-!
# Sweeping with two markers

The first sweep gathers a second marker. The second sweep starts at
the far end and clears the entire tail.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A path to a row with all letters in the first bin. -/
def Settles (A : Nat → Prop) (w : Row) : Prop :=
  ∃ a r, Route A w (a :: r) ∧ load r = 0 ∧ marks r = 0

/-- Concatenate a preliminary path with a clearing procedure. -/
theorem Settles.before (h : Settles A v) (s : Route A w v) : Settles A w := by
  obtain ⟨a,r,t,z,m⟩ := h
  exact ⟨a,r,s.join t,z,m⟩

/-- Every nonempty row ends in a bin. -/
theorem lastBin (h : w ≠ []) : ∃ l a, w = l ++ [a] := by
  induction w with
  | nil => contradiction
  | cons a r ih =>
    by_cases t : r = []
    · exact ⟨[],a,by simp [t]⟩
    obtain ⟨l,b,rfl⟩ := ih t
    exact ⟨a :: l,b,rfl⟩

/-- Two markers in the outer bin suffice to sweep the entire row. -/
theorem sweep (zero : A 0) (ha : a.side = true) (two : 2 ≤ a.x)
    (gr : Good A r) : Settles A (a :: r) := by
  by_cases nil : r = []
  · subst r
    exact ⟨a,[],.stay (good_cons.mpr ⟨.inl (.inl ha),gr⟩),rfl,rfl⟩
  obtain ⟨l,b,rfl⟩ := lastBin nil
  obtain ⟨gl,gb⟩ := good_cat.mp gr
  let d : Bin := ⟨a.side,a.z,a.x-2⟩
  have eq : a = d.mark.mark := by
    cases a
    simp [d,mark] at *
    omega
  have gd : ok A d := .inl (.inl ha)
  have h := carry (l := d.mark :: l) (by simp [gl]) (good_cons.mp gb).1 good_nil
  obtain ⟨c,s,k,_,z,x⟩ := push zero (a := d) (b := b.mark)
    (good_cons.mpr ⟨gd,gl⟩) (Nat.succ_pos _)
  rw [eq]
  exact ⟨c,s,h.join k,z,x⟩

/-- When a second marker exists, bring it to the first bin and then
apply the full sweep. -/
theorem settleTwo (zero : A 0) (ha : a.side = true) (g : Good A (a :: r))
    (two : 0 < marks (a :: r)) : Settles A (a.mark :: r) := by
  obtain ⟨ga,gr⟩ := good_cons.mp g
  by_cases pos : 0 < a.x
  · exact sweep zero (a := a.mark) ha (Nat.succ_le_succ pos) gr
  obtain ⟨l,b,s,rfl,_,x⟩ := firstMark (w := r) (by simp only [marks] at two; omega)
  obtain ⟨gl,t⟩ := good_cat.mp gr
  have gs := (good_cons.mp t).2
  obtain ⟨c,u,path,hc,_,_⟩ := push zero (a := a) (good_cons.mpr ⟨ga,gl⟩) x
  have side : c.side = true := by
    have f := path.stats.1
    simp [flags,mark] at f
    exact f.1.symm.trans ha
  have gu := (good_cons.mp path.ends.2).2
  have step : Route A (a.mark :: (l ++ b :: s)) (c :: (u ++ s)) := by
    simpa using path.post gs
  exact (sweep zero side hc (good_cat.mpr ⟨gu,gs⟩)).before step

/-- A tail of zero total load and zero marker count is uniquely determined
by its flags. -/
theorem blanks (z : load u = 0) (x : marks u = 0) :
    u = (flags u).map (fun s => (⟨s,0,0⟩ : Bin)) := by
  induction u with
  | nil => rfl
  | cons a r ih =>
    simp only [load,marks,Nat.add_eq_zero_iff] at z x
    change a :: r = ⟨a.side,0,0⟩ :: (flags r).map _
    have ea : a = ⟨a.side,0,0⟩ := by
      cases a
      simp at z x ⊢
      exact ⟨z.1,x.1⟩
    exact List.cons.injEq .. |>.mpr ⟨ea,ih z.2 x.2⟩

/-- The canonical row for any content. -/
def home (p q e : Nat) := out q e :: (shape p).tail.map (fun s => (⟨s,0,0⟩ : Bin))

/-- Every settled row has the same canonical representative. -/
theorem Settles.home (h : Settles A w) (g : Content p q e w) : Route A w (EqualEnds.home p q e) := by
  obtain ⟨a,r,t,z,m⟩ := h
  obtain ⟨f,l,x⟩ := t.content g
  simp [load,marks,z,m] at l x
  have side : a.side = true := by cases p <;> simp [flags,shape] at f <;> exact f.1
  have eq : a = out q e := by cases a; simp_all [out]
  have tail : (shape p).tail = flags r := by rw [← f]; rfl
  unfold EqualEnds.home
  rw [tail,← blanks z m,← eq]
  exact t

end EqualEnds
