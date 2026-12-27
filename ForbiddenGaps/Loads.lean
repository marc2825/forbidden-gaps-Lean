import Mathlib.Data.Nat.Choose.Basic

/-!
Paper I, Lemma 2.1. Cumulative coordinates x(0)=0, x(m+1)=b,
extended constantly after m+1. The load in slot i is x(i+1)-x(i).
Changing x(i) by a unit transfers exactly one unit between slots i-1 and i.
No finite upper bound on an interval is assumed.
-/
namespace Loads
abbrev Profile := ℕ → ℤ
abbrev Intervals := ℕ → ℤ → Prop

/-- An integer interval in the nonnegative integers, with at least two elements. -/
structure Band (I : ℤ → Prop) : Prop where
  nonneg : ∀ a, I a → 0 ≤ a
  room : ∃ a b, I a ∧ I b ∧ a < b
  between : ∀ a b c, I a → I b → a ≤ c → c ≤ b → I c

def load (x : Profile) (i : ℕ) := x (i+1) - x i
structure Valid (I : Intervals) (m b : ℕ) (x : Profile) : Prop where
  zero : x 0 = 0
  tail : ∀ i, m < i → x i = b
  mem : ∀ i, i ≤ m → I i (load x i)

def change (x : Profile) (i : ℕ) (s : ℤ) : Profile := fun j => if j = i then x i + s else x j
def unitStep (s : ℤ) := s = 1 ∨ s = -1
def nearer (s u v : ℤ) := (s = 1 ∧ u < v) ∨ (s = -1 ∧ v < u)

/-- Prefix discrepancy, summed over the m interior cumulative coordinates. -/
def cost (x y : Profile) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost x y n + (x (n+1) - y (n+1)).natAbs

/-- Each move is a legal transfer, in either direction. -/
inductive Route (I : Intervals) (m b : ℕ) : Profile → Profile → ℕ → Prop where
  | stay {x} : Valid I m b x → Route I m b x x 0
  | step {x y i s k} : Valid I m b x → 0 < i → i ≤ m → unitStep s →
      Route I m b (change x i s) y k → Route I m b x y (k+1)

variable {I : Intervals} {m b i k : ℕ} {x y : Profile} {s : ℤ}

/-- A unit toward another point remains in the interval. -/
theorem toward {J : ℤ → Prop} {u v : ℤ} (h : Band J) (hu : J u) (hv : J v)
    (d : nearer s u v) : J (u+s) := by
  rcases d with ⟨rfl,h₁⟩|⟨rfl,h₁⟩
  · exact h.between u v _ hu hv (by omega) (by omega)
  · exact h.between v u _ hv hu (by omega) (by omega)

/-- If one direction is blocked, the opposite direction is available.
The target load is on the unblocked side or equal to the current load. -/
theorem blocked {J : ℤ → Prop} {u v : ℤ} (h : Band J) (hu : J u) (hv : J v)
    (sg : unitStep s) (no : ¬ J (u-s)) :
    J (u+s) ∧ ((s = 1 ∧ u ≤ v) ∨ (s = -1 ∧ v ≤ u)) := by
  have bound : ∀ w, J w → ((s = 1 ∧ u ≤ w) ∨ (s = -1 ∧ w ≤ u)) := by
    intro w hw
    by_contra hn
    apply no
    rw [show u-s = u+(-s) by omega]
    apply toward h hu hw
    unfold nearer
    unfold unitStep at sg
    omega
  obtain ⟨a,c,ha,hc,ac⟩ := h.room
  have ba := bound a ha
  have bc := bound c hc
  refine ⟨?_,bound v hv⟩
  rcases sg with rfl|rfl
  · exact toward h hu hc (.inl ⟨rfl,by omega⟩)
  · exact toward h hu ha (.inr ⟨rfl,by omega⟩)

/-- Changing a single interior prefix affects exactly its two adjacent loads. -/
theorem transfer (hx : Valid I m b x) (hi : 0 < i) (hm : i ≤ m)
    (l : I (i-1) (load x (i-1)+s)) (r : I i (load x i-s)) :
    Valid I m b (change x i s) := by
  constructor
  · simp [change,hx.zero,Ne.symm hi.ne']
  · intro j hj; simp [change,show j ≠ i by omega,hx.tail j hj]
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [show load (change x i s) i = load x i - s by simp [load,change]; omega]
      exact r
    by_cases f : j+1 = i
    · have g : i-1 = j := by omega
      rw [g] at l
      rw [show load (change x i s) j = load x j+s by simp [load,change,e,f]; omega]
      exact l
    simpa [load,change,e,f] using hx.mem j hj

/-- Propagate a discrepancy past consecutive saturated loads. -/
theorem propagate (bands : ∀ j, j ≤ m → Band (I j)) (hx : Valid I m b x)
    (hy : Valid I m b y) (fuel : ℕ) (hf : m < i + fuel)
    (hi : 0 < i) (d : nearer s (x i) (y i)) (left : I (i-1) (load x (i-1)+s)) :
    ∃ j, 0 < j ∧ j ≤ m ∧ nearer s (x j) (y j) ∧ Valid I m b (change x j s) := by
  induction fuel generalizing i with
  | zero =>
    rw [hx.tail i (by omega),hy.tail i (by omega)] at d
    unfold nearer at d; omega
  | succ n ih =>
    have hm : i ≤ m := by
      by_contra! h
      rw [hx.tail i h,hy.tail i h] at d
      unfold nearer at d; omega
    by_cases r : I i (load x i-s)
    · exact ⟨i,hi,hm,d,transfer hx hi hm left r⟩
    have sg : unitStep s := by unfold unitStep; unfold nearer at d; omega
    obtain ⟨l,v⟩ := blocked (bands i hm) (hx.mem i hm) (hy.mem i hm) sg r
    refine ih (i:=i+1) (by omega) (by omega) ?_ l
    unfold load at v
    unfold nearer at *
    omega

/-- A first unequal prefix exists whenever two profiles differ. -/
theorem firstDiff (hx : Valid I m b x) (hy : Valid I m b y) (ne : x ≠ y) :
    ∃ j, x j = y j ∧ x (j+1) ≠ y (j+1) := by
  by_contra bad
  apply ne
  funext j
  induction j with
  | zero => exact hx.zero.trans hy.zero.symm
  | succ i ih => exact Classical.byContradiction fun h => bad ⟨i,ih,h⟩

/-- Find a legal coordinate change toward the target. -/
theorem progress (bands : ∀ j, j ≤ m → Band (I j)) (hx : Valid I m b x)
    (hy : Valid I m b y) (ne : x ≠ y) :
    ∃ j s, 0 < j ∧ j ≤ m ∧ nearer s (x j) (y j) ∧ Valid I m b (change x j s) := by
  obtain ⟨j,hj,neq⟩ := firstDiff hx hy ne
  have jm : j ≤ m := by
    by_contra! hn
    exact neq ((hx.tail _ (by omega)).trans (hy.tail _ (by omega)).symm)
  let s : ℤ := if x (j+1) < y (j+1) then 1 else -1
  have d : nearer s (x (j+1)) (y (j+1)) := by unfold nearer s; split <;> omega
  have l : I j (load x j+s) := by
    apply toward (bands j jm) (hx.mem j jm) (hy.mem j jm)
    unfold nearer at *
    unfold load
    omega
  obtain ⟨i,u,v,w,z⟩ := propagate bands hx hy (i:=j+1) (m+1) (by omega) (by omega) d l
  exact ⟨i,s,u,v,w,z⟩

/-- Altering only a later prefix leaves the earlier partial cost unchanged. -/
theorem earlier (x y : Profile) (s : ℤ) (h : m < i) :
    cost (change x i s) y m = cost x y m := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [cost,cost,ih (by omega)]
    simp [change, show n+1 ≠ i by omega]

/-- Isolate the contribution of the one changed prefix. -/
theorem oneTerm (x y : Profile) (s : ℤ) (hi : 0 < i) (hm : i ≤ m) :
    cost (change x i s) y m + (x i-y i).natAbs =
    cost x y m + (x i+s-y i).natAbs := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [cost,cost]
    by_cases e : n+1 = i
    · subst i; rw [earlier _ _ _ (by omega)]; simp [change]; omega
    · have h := ih (by omega)
      have eq : change x i s (n+1) = x (n+1) := if_neg e
      rw [eq]; omega

/-- Every route pays at least the prefix discrepancy. -/
theorem lower (r : Route I m b x y k) : cost x y m ≤ k := by
  induction r with
  | stay =>
    have h : ∀ (x : Profile) n, cost x x n = 0 := by
      intro v n
      induction n <;> simp_all [cost]
    exact le_of_eq (h _ _)
  | @step u v j t n _ hj hm ht _ ih =>
    have := oneTerm u v t hj hm
    unfold unitStep at ht
    omega

/-- Paper I, Lemma 2.1. Construct an optimal route and prove its minimality. -/
theorem distance (bands : ∀ j, j ≤ m → Band (I j)) (hx : Valid I m b x)
    (hy : Valid I m b y) :
    Route I m b x y (cost x y m) ∧ ∀ k, Route I m b x y k → cost x y m ≤ k := by
  refine ⟨?_, fun _ r => lower r⟩
  suffices aux : ∀ n, ∀ u, Valid I m b u → cost u y m = n → Route I m b u y n from
    aux _ _ hx rfl
  intro n
  induction n with
  | zero =>
    intro u hu h
    by_cases e : u = y
    · subst u; exact .stay hy
    obtain ⟨j,t,hj,hm,d,_⟩ := progress bands hu hy e
    have := oneTerm u y t hj hm
    unfold nearer at d; omega
  | succ n ih =>
    intro u hu h
    have ne : u ≠ y := by
      intro e; subst u
      have := lower (Route.stay hy); omega
    obtain ⟨j,t,hj,hm,d,hv⟩ := progress bands hu hy ne
    have := oneTerm u y t hj hm
    unfold nearer at d
    exact .step hu hj hm (by unfold unitStep; omega) (ih _ hv (by omega))
end Loads
