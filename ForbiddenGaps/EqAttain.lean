import ForbiddenGaps.EqWindow

/-!
# Attainable loads in one compartment

The marked bin is unrestricted. The other bins absorb exactly the
integer interval between their summed lower and upper endpoints.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A legal row is a valid selection of loads in its own bands. -/
theorem Fits.self (g : Good A w) : Fits A w w := (Agree.self g).fits

/-- Selections on consecutive blocks concatenate. -/
theorem Fits.cat (s : Fits A u v) (h : Fits A l r) : Fits A (u ++ l) (v ++ r) := by
  induction s with
  | nil => exact h
  | cons a _ ih => exact .cons a ih

/-- A selection can be split at any source boundary. -/
theorem Fits.split (s : Fits A (l ++ r) w) :
    ∃ u v, w = u ++ v ∧ Fits A l u ∧ Fits A r v := by
  induction l generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,s⟩
  | cons a l ih =>
    cases s with
    | @cons _ b _ _ t f =>
      obtain ⟨u,v,rfl,x,y⟩ := ih f
      exact ⟨b :: u,v,rfl,.cons t x,y⟩

/-- Locate the source bin corresponding to a chosen target bin. -/
theorem Fits.locate (h : Fits A w v) (m : b ∈ v) :
    ∃ l a r u y, w = l ++ a :: r ∧ v = u ++ b :: y ∧
      Fits A l u ∧ Band A a b ∧ Fits A r y := by
  induction h with
  | nil => contradiction
  | @cons a c s t g f ih =>
    rcases List.mem_cons.mp m with e | z
    · subst b
      exact ⟨[],a,s,[],t,rfl,rfl,.nil,g,f⟩
    obtain ⟨l,k,r,u,y,rfl,rfl,x,p,q⟩ := ih z
    exact ⟨a :: l,k,r,c :: u,y,rfl,rfl,.cons g x,p,q⟩

/-- A marked bin can take any vacancy load without changing its band. -/
theorem marked_band (m : 0 < a.x) (n : Nat) : Band A a (a.put n) :=
  ⟨rfl,rfl,fun _ _ _ => .inl (.inr m)⟩

/-- The two-sided inequality follows from any representation of the
remaining total in the original bands. -/
theorem load_range (s : Window A q (l ++ r) i j) (x : Fits A l u) (y : Fits A r v)
    (e : load (u ++ b :: v) = q) : q-j ≤ b.z ∧ b.z ≤ q-i := by
  simp only [load_cat,load] at e
  have h := s.bound (x.cat y) (by rw [load_cat]; omega)
  rw [load_cat] at h
  omega

/-- A slide realization of the specified load at a fixed marked bin.
The Fits witnesses identify the positions on both sides. -/
def Attains (A : Nat → Prop) (l : Row) (a : Bin) (r : Row) (n : Nat) :=
  ∃ u v, Fits A l u ∧ Fits A r v ∧ Slides A (l ++ a :: r) (u ++ a.put n :: v)

/-- Exact interval in the trapping test. Natural subtraction automatically
clips the lower bound to zero. -/
theorem attainable (m : 0 < a.x) (g : Good A (l ++ a :: r))
    (flex : ∀ c ∈ l ++ a :: r, Loose A c) (e : load (l ++ a :: r) = q)
    (w : Window A q (l ++ r) i j) :
    Attains A l a r n ↔ q-j ≤ n ∧ n ≤ q-i := by
  constructor
  · rintro ⟨u,v,s,t,h⟩
    exact load_range w s t (h.stats.2.1.symm.trans e)
  · rintro ⟨lo,hi⟩
    have z : load (l ++ r) ≤ q := by
      simp only [load_cat,load] at e ⊢
      omega
    have t := w.bound (Fits.self (by
      simp only [good_cat,good_cons] at g
      exact good_cat.mpr ⟨g.1,g.2.2⟩)) z
    obtain ⟨y,h,c⟩ := w.fill (n := q-n) (by omega) (by omega)
    obtain ⟨u,v,rfl,s,f⟩ := h.split
    refine ⟨u,v,s,f,slide_classes.mpr ?_⟩
    apply (s.cat (Fits.cons (marked_band m n) f)).agree flex
    rw [e]
    simp only [load_cat,load,put] at c ⊢
    omega

/-- The trapping test on a compartment with no rigid position. The window
sums omit the chosen marker's own bin. -/
def IntervalTest (A : Nat → Prop) (w : Row) :=
  ∀ l a r, w = l ++ a :: r → 0 < a.x →
    a.x = 1 ∧ a.side = false ∧ ∀ i j, Window A (load w) (l ++ r) i j →
      ∀ n, load w-j ≤ n → n ≤ load w-i → ¬ A n

/-- The interval criterion is equivalent to trapping on a single
compartment, with no assumption on the forbidden set. -/
theorem interval_test (g : Good A w) (flex : ∀ c ∈ w, Loose A c) :
    Trapped A w ↔ IntervalTest A w := by
  constructor
  · intro h l a r e x
    subst w
    obtain ⟨y,_,z⟩ := h.single (a := a) (by simp) x
    refine ⟨y,z,?_⟩
    intro i j s n lo hi hn
    obtain ⟨u,v,_,_,path⟩ := (attainable x g flex rfl s).mpr ⟨lo,hi⟩
    have eq : a.put n = (inn n 0).mark := by simp [put,mark,inn,y,z]
    exact (h.along path).lock ⟨inn n 0,by rw [eq]; simp,.inr hn⟩
  · intro test
    refine ⟨g,?_⟩
    rintro ⟨v,s,b,m,hb⟩
    obtain ⟨l,a,r,u,y,rfl,rfl,x,t,z⟩ := s.agree.fits.locate m
    have pos : 0 < a.x := by rw [t.2.1]; exact Nat.succ_pos _
    obtain ⟨one,f,check⟩ := test l a r rfl pos
    have side : b.side = false := t.1.symm.trans f
    have no : b.x = 0 := by rw [t.2.1] at one; simpa [mark] using one
    have ok : A b.z := by simpa [Bin.ok,openBin,side,no] using hb
    simp only [good_cat,good_cons] at g
    obtain ⟨i,j,w⟩ := window_exists (q := load (l ++ a :: r))
      (good_cat.mpr ⟨g.1,g.2.2⟩) (by simp [load])
    obtain ⟨lo,hi⟩ := load_range w x z s.stats.2.1.symm
    exact check i j w b.z lo hi ok

end EqualEnds
