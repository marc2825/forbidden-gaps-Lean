import ForbiddenGaps.EqCount

/-!
# The interval of attainable total loads

Every band may be intersected with [0,S], where S is the available
compartment total. This treats infinite upper endpoints without subtraction
of infinities and leaves every feasible load unchanged.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Endpoints of a single band after intersecting with [0,S]. -/
def Limits (A : Nat → Prop) (S : Nat) (a : Bin) (i j : Nat) :=
  i ≤ j ∧ j ≤ S ∧ ∀ n, n ≤ S → (Band A a (a.put n) ↔ i ≤ n ∧ n ≤ j)

/-- The interval test for intermediate points follows directly from
the definition of a band. -/
theorem within (l : Band A a (a.put i)) (r : Band A a (a.put j))
    (x : i ≤ n) (y : n ≤ j) : Band A a (a.put n) := by
  refine ⟨rfl,rfl,fun t p q => ?_⟩
  have h := l.2.2
  have g := r.2.2
  simp only [put] at p q h g
  by_cases k : t ≤ a.z
  · exact h t (by omega) (by omega)
  · exact g t (by omega) (by omega)

/-- Every occupied interval has both extrema after truncation. -/
theorem limits_exist (g : ok A a) (b : a.z ≤ q) : ∃ i j, Limits A q a i j := by
  let P := fun n => n ≤ q ∧ Band A a (a.put n)
  have p : P a.z := ⟨b,Band.self g⟩
  obtain ⟨i,⟨pi,mi⟩,li⟩ := finite_least p
  have y : q-a.z ≤ q ∧ P (q-(q-a.z)) := ⟨by omega,by rw [show q-(q-a.z) = a.z by omega]; exact p⟩
  obtain ⟨d,⟨pd,md⟩,ld⟩ := finite_least (P := fun n => n ≤ q ∧ P (q-n)) y
  refine ⟨i,q-d,by omega,by omega,fun n l => ⟨fun h => ⟨mi n ⟨l,h⟩,?_⟩,
    fun t => within pi.2 pd.2.2 t.1 t.2⟩⟩
  have k := md (q-n) ⟨by omega,by rw [show q-(q-n) = n by omega]; exact ⟨l,h⟩⟩
  omega

/-- A choice of one load in each original band. -/
inductive Fits (A : Nat → Prop) : Row → Row → Prop where
  | nil : Fits A [] []
  | cons {a b u v} : Band A a b → Fits A u v → Fits A (a :: u) (b :: v)

/-- The two endpoints are sums of the corresponding single-bin endpoints. -/
inductive Window (A : Nat → Prop) (S : Nat) : Row → Nat → Nat → Prop where
  | nil : Window A S [] 0 0
  | cons {a u i j l h} : Limits A S a i j → Window A S u l h →
      Window A S (a :: u) (i+l) (j+h)

/-- The bounds exist on every legal subrow of total at most S. -/
theorem window_exists (g : Good A u) (b : load u ≤ q) : ∃ i j, Window A q u i j := by
  induction u with
  | nil => exact ⟨0,0,.nil⟩
  | cons a u ih =>
    rw [load] at b
    obtain ⟨x,y⟩ := good_cons.mp g
    obtain ⟨i,j,h⟩ := limits_exist x (q := q) (by omega)
    obtain ⟨l,k,t⟩ := ih y (by omega)
    exact ⟨_,_,.cons h t⟩

/-- The lower endpoint does not exceed the upper endpoint. -/
theorem Window.ordered (h : Window A q u i j) : i ≤ j := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add h.1 ih

/-- Any selection with total at most S lies between the endpoint sums. -/
theorem Window.bound (h : Window A q u i j) (s : Fits A u v) (b : load v ≤ q) :
    i ≤ load v ∧ load v ≤ j := by
  induction h generalizing v with
  | nil => cases s; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @cons a u i j l r h _ ih =>
    cases s with
    | @cons _ c _ v t f =>
      rw [load] at b ⊢
      have band : Band A a (a.put c.z) := by rw [t.put_eq]; exact t
      obtain ⟨x,y⟩ := (h.2.2 c.z (by omega)).mp band
      obtain ⟨d,e⟩ := ih f (by omega)
      exact ⟨Nat.add_le_add x d,Nat.add_le_add y e⟩

/-- Every integral point between the endpoint sums can be realized. -/
theorem Window.fill (h : Window A q u i j) (x : i ≤ n) (y : n ≤ j) :
    ∃ v, Fits A u v ∧ load v = n := by
  induction h generalizing n with
  | nil => exact ⟨[],.nil,by simp [load]; omega⟩
  | @cons a u i j l r b h ih =>
    have lr := h.ordered
    have ij := b.1
    let k := min j (n-l)
    have kl : i ≤ k := by unfold k; omega
    have kj : k ≤ j := by unfold k; omega
    obtain ⟨v,f,z⟩ := ih (n := n-k) (by unfold k; omega) (by unfold k; omega)
    have t := (b.2.2 k (Nat.le_trans kj b.2.1)).mpr ⟨kl,kj⟩
    exact ⟨a.put k :: v,.cons t f,by simp [load,put,z]; unfold k; omega⟩

/-- Every slide path chooses loads within the original bands. -/
theorem Agree.fits {d : Int} (m : Agree A d u v) : Fits A u v := by
  induction u generalizing v d with
  | nil => cases v <;> first | exact .nil | simp [Agree] at m
  | cons a u ih =>
    cases v with
    | nil => simp [Agree] at m
    | cons b v =>
      rw [Agree] at m
      exact .cons m.1 (ih m.2.2)

/-- Without rigid bins, equal total and individual band choices suffice. -/
theorem Fits.agree {d : Int} (h : Fits A u v) (l : ∀ a ∈ u, Loose A a)
    (z : d+load u = (load v : Int)) : Agree A d u v := by
  induction h generalizing d with
  | nil => simpa [Agree,load] using z
  | cons h _ ih =>
    rw [Agree]
    simp only [load] at z
    exact ⟨h,fun no => False.elim (no (l _ (by simp))),
      ih (fun a m => l _ (by simp [m])) (by omega)⟩

end EqualEnds
