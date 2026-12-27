import ForbiddenGaps.PairPeak

/-!
# Propagation of a low boundary

An exposed contact in an optimal word propagates a zero load to both
ends. This replaces the induction on the number of high boundaries.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- At an optimum all gaps to the right of a contact vanish. -/
theorem Optimal.right (o : Optimal F true (l ++ mid x y 0 :: r))
    (c : Contact F) (h : Fluid F) (e : x ≠ y) : load r = 0 := by
  induction r generalizing l x y with
  | nil => rfl
  | cons b r ih =>
    obtain ⟨⟨s,P,i,rfl⟩,Q,j,t,eq⟩ := o.2.1.around
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    simp only [List.append_assoc,List.singleton_append] at o
    have z := o.next_zero c h e
    subst j
    cases Q with
    | none =>
      have a := o.2.1
      have b : Linked none ((s ++ [g P x i,mid x y 0]) ++ g y none 0 :: r) := by
        simpa using a
      cases r with
      | nil => rfl
      | cons => obtain ⟨_,t,_⟩ := b.near; contradiction
    | some t =>
      change 0 + load r = 0
      rw [Nat.zero_add]
      by_cases p : y = t
      · subst t
        exact ih (l := s ++ [g P y i,mid y x 0]) (x := x) (y := y)
          (by simpa using o.turn c h e) e
      · exact ih (l := s ++ [g P x i,mid x y 0]) (x := y) (y := t)
          (by simpa using o) p

/-- To the left only the exterior gap may be nonempty. -/
theorem Optimal.left (o : Optimal F true (l ++ mid x y 0 :: r))
    (c : Contact F) (h : Fluid F) (e : x ≠ y) : load l.tail = 0 := by
  generalize len : l.length = n
  induction n using Nat.strongRecOn generalizing x y l r with
  | ind n ih =>
    obtain ⟨⟨s,P,i,rfl⟩,Q,j,t,rfl⟩ := o.2.1.around
    simp only [List.append_assoc,List.singleton_append] at o
    simp only [List.length_append,List.length_singleton] at len
    cases P with
    | none =>
      by_cases p : s = []
      · subst s; rfl
      obtain ⟨u,a,rfl⟩ := last_gap p
      have z := o.2.1
      rw [List.append_assoc,List.singleton_append] at z
      obtain ⟨_,_,m⟩ := z.near
      contradiction
    | some a =>
      have z := o.prev_zero c h e (by simp)
      subst i
      have prev : load s.tail = 0 := by
        by_cases p : a = x
        · subst a
          exact ih s.length (by omega) (l := s) (x := x) (y := y)
            (r := mid y x 0 :: g x Q j :: t) (o.turn c h e) e rfl
        · exact ih s.length (by omega) o p rfl
      cases s with
      | nil => rfl
      | cons b u => simpa [load] using prev

/-- The first gap of a whole row cannot be an interior boundary. -/
theorem Linked.first_not (h : Linked none w) (m : a ∈ w) (b : a.boundary) :
    a ∈ w.tail := by
  obtain ⟨_,_,k,_⟩ := b
  exact after_first h m (by simp [k])

/-- In case (ii) the optimum is packed, including the cases of one
species, no particles, or no vacancies. -/
theorem Optimal.packed (o : Optimal F true w) (c : Contact F)
    (h : Fluid F) (m : Mobile F w) : load w.tail = 0 := by
  rcases m with ⟨⟨P,Q,n⟩,mem,⟨x,y,p,q,e⟩,low⟩ | no
  · change P = some x at p
    change Q = some y at q
    subst P Q
    have z := low_zero (o.normal h _ (o.2.1.first_not mem ⟨x,y,rfl,rfl,e⟩)) low
    change n = 0 at z
    subst n
    obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem mem
    have left := o.left c h e
    have right := o.right c h e
    cases l with
    | nil => exact right
    | cons a l => simpa [load,right] using left
  · have k : ∀ a ∈ w.tail, a.z = 0 := by
      intro a y
      exact low_zero (o.normal h _ y) (fun i _ =>
        free_of_not (no _ (List.mem_of_mem_tail y)) F i)
    generalize t : w.tail = r at k ⊢
    clear t
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [List.forall_mem_cons] at k
      simp [load,k.1,ih k.2]

/-- Find a packed representative for any word of case (ii). -/
theorem to_packed (g : Good F w) (t : Linked none w) (c : Contact F)
    (h : Fluid F) (m : Mobile F w) : ∃ u, Route F w u ∧ load u.tail = 0 := by
  obtain ⟨u,s,k⟩ := optimize g t true
  exact ⟨u,s,k.packed c h (s.mobile c m)⟩

end TwoRules
