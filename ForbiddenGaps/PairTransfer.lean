import ForbiddenGaps.PairWalk

/-!
# Leftward transfers through flexible gaps

The pipe is valid even when some gaps can lend but cannot receive first.
It also applies inside any fixed exterior context.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- Transfer one unit left, restoring the intermediate bins. -/
theorem transfer (ha : ok F a) (hu : ok F a.up) (hb : ok F b) (hv : ok F b.up)
    (g : Good F l) (mov : ∀ c ∈ l, flex F c) :
    Slides F (a :: (l ++ [b.up])) (a.up :: (l ++ [b])) := by
  induction l generalizing a with
  | nil =>
    exact .edge (by simp [ha,hv]) (by simp [hu,hb]) (.slide [] a b [])
  | cons c l ih =>
    obtain ⟨hc,gl⟩ := good_cons.mp g
    have fl : ∀ d ∈ l, flex F d := fun d m => mov d (by simp [m])
    rcases mov c (by simp) with h | ⟨d,rfl,hd⟩
    · exact .join ((ih hc h gl fl).keep ha)
        (.edge (by simp [ha,h,gl,hb]) (by simp [hu,hc,gl,hb]) (.slide [] a c _))
    · exact .join (.edge (by simp [ha,hc,gl,hv]) (by simp [hu,hd,gl,hv]) (.slide [] a d _))
        ((ih hd hc gl fl).keep hu)

/-- Move an arbitrary number of units between unrestricted bins. -/
theorem drain (ha : a.free F) (hb : b.free F) (g : Good F l)
    (mov : ∀ c ∈ l, flex F c) (i j n : Nat) :
    Slides F (a.put i :: (l ++ [b.put (j+n)])) (a.put (i+n) :: (l ++ [b.put j])) := by
  have left (k : Nat) : ok F (a.put k) := ha k
  have right (k : Nat) : ok F (b.put k) := hb k
  induction n generalizing i with
  | zero => exact .stay (by simp [left,right,g])
  | succ n ih =>
    rw [show i + (n+1) = (i+1)+n by omega]
    exact .join (transfer (left i) (left (i+1)) (right (j+n)) (right (j+n+1)) g mov)
      (ih (i+1))

/-- Send all vacancies to the left endpoint. -/
theorem emptyRight (ha : a.free F) (hb : b.free F) (g : Good F l)
    (mov : ∀ c ∈ l, flex F c) :
    Slides F (a :: (l ++ [b])) (a.put (a.z+b.z) :: (l ++ [b.put 0])) := by
  simpa only [Nat.zero_add] using drain ha hb g mov a.z 0 b.z

/-- Send all vacancies to the right endpoint. -/
theorem emptyLeft (ha : a.free F) (hb : b.free F) (g : Good F l)
    (mov : ∀ c ∈ l, flex F c) :
    Slides F (a :: (l ++ [b])) (a.put 0 :: (l ++ [b.put (b.z+a.z)])) := by
  simpa only [Nat.zero_add] using (drain ha hb g mov 0 b.z a.z).back

/-- A finite minimum, or a lower bound above any relevant load. -/
theorem lower (P : Nat → Prop) (q : Nat) :
    ∃ i, (∀ t, P t → i ≤ t) ∧ (i ≤ q → P i) := by
  induction q with
  | zero =>
    by_cases h : P 0
    · exact ⟨0,fun _ _ => Nat.zero_le _,fun _ => h⟩
    exact ⟨1,fun t m => Nat.pos_of_ne_zero fun e => h (e ▸ m),by omega⟩
  | succ q ih =>
    obtain ⟨i,hi,pi⟩ := ih
    by_cases h : i ≤ q
    · exact ⟨i,hi,fun _ => pi h⟩
    by_cases t : P (q+1)
    · exact ⟨q+1,fun j y => by have := hi j y; omega,fun _ => t⟩
    exact ⟨q+2,fun j y => by
      have := hi j y
      have : j ≠ q+1 := fun e => t (e ▸ y)
      omega,by omega⟩

/-- Minimize any natural-valued score within the current component. -/
theorem minimize (h : Good F w) (score : Row → Nat) (f : Bool) :
    ∃ u, Path F f w u ∧ ∀ v, Path F f w v → score u ≤ score v := by
  obtain ⟨k,lo,t⟩ := lower (fun n => ∃ v, Path F f w v ∧ score v = n) (score w)
  obtain ⟨v,p,rfl⟩ := t (lo _ ⟨w,.stay h,rfl⟩)
  exact ⟨v,p,fun y s => lo _ ⟨y,s,rfl⟩⟩

/-- A gap cannot lend even one unit. -/
def Bottom (F : Rules) (a : Gap) := ¬ ∃ b, a = b.up ∧ ok F b
/-- Every entry after the first is minimal within its band. -/
def Normal (F : Rules) (w : Row) := ∀ a ∈ w.tail, Bottom F a
/-- Maximize the initial load at fixed total by minimizing the tail. -/
def Optimal (F : Rules) (f : Bool) (w : Row) :=
  Good F w ∧ Linked none w ∧ ∀ v, Path F f w v → load w.tail ≤ load v.tail

/-- A path preserving tail load carries optimality to its other end. -/
theorem Optimal.along (o : Optimal F f w) (h : Path F f w v)
    (eq : load w.tail = load v.tail) : Optimal F f v :=
  ⟨h.ends.2,h.linked o.2.1,fun _ s => eq ▸ o.2.2 _ (h.join s)⟩

/-- Slide paths can be used with either flag. -/
theorem Path.enable (h : Slides F u v) (f : Bool) : Path F f u v := by
  cases f
  · exact h
  · exact h.full

/-- The initial exterior gap is unrestricted. -/
theorem Linked.initial (h : Linked none (a :: u)) : a.free F := by
  have e := (linked_iff.mp h).1
  exact free_of_not (by simp [boundary,e]) _

/-- Optimality forces a normal form when every legal load is flexible. -/
theorem Optimal.normal (o : Optimal F f w) (h : Fluid F) : Normal F w := by
  intro a m
  cases w with
  | nil => contradiction
  | cons b w =>
    change a ∈ w at m
    obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
    rintro ⟨d,rfl,gd⟩
    have g := o.1
    simp only [good_cons,good_cat] at g
    have free := o.2.1.initial (F := F)
    have s := transfer g.1 (free _) gd g.2.2.1 g.2.1 (fun c t => h c (g.2.1 _ t))
    have t := (s.post g.2.2.2).enable f
    simp only [List.cons_append,List.append_assoc] at t
    have e := o.2.2 _ t
    simp [load,up] at e <;> omega

/-- A linked row has an optimal reachable representative. -/
theorem optimize (g : Good F w) (h : Linked none w) (f : Bool) :
    ∃ u, Path F f w u ∧ Optimal F f u := by
  obtain ⟨u,p,k⟩ := minimize g (fun t => load t.tail) f
  exact ⟨u,p,p.ends.2,p.linked h,fun v s => k v (p.join s)⟩

end TwoRules
