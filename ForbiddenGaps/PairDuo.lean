import ForbiddenGaps.PairIsolated

/-!
# The entire component at an isolated middle gap

The component statement quantifies over all target words. It also
rules out detours through other particle arrangements.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {α : Type} {X Y Z : List α} {C : Nat → Prop} {xs ys ts ls rs : List Bool}
variable {U V W L R : Word}


/-- A path from an isolated middle length has at most two possible ends. -/
theorem Path.duo_ends (h : Route (both A) u v) (e : Isolated A n) (t : u = duo x i n j) :
    v = duo x i n j ∨ (n = 0 ∧ v = duo (!x) i n j) := by
  induction h generalizing x with
  | stay => exact .inl t
  | edge _ g s => subst_vars; exact duo_edge e s g
  | join _ _ ih jh =>
    rcases ih t with k | ⟨p,k⟩
    · exact jh k
    rcases jh k with q | ⟨_,q⟩
    · exact .inr ⟨p,q⟩
    exact .inl (by simpa using q)

/-- General component theorem for a single particle pair at an isolated
load under identical rules. The exterior loads are arbitrary. -/
theorem duo_component (e : Isolated A n) (x : Bool) (i j : Nat) (W : Word) :
    Reach (both A) (duoWord x i n j) W ↔
      W = duoWord x i n j ∨ (n = 0 ∧ W = duoWord (!x) i n j) := by
  constructor
  · intro h
    have f (u : Row) (p : code W = u) : W = read u := by rw [← p,code,read_scan]
    exact (h.project.duo_ends e (duo_code _ _ _ _)).imp (f _) (And.imp_right (f _))
  · rintro (rfl | ⟨rfl,rfl⟩)
    · exact .stay ((legal_read (duo_link _ _ _ _)).mpr (duo_good.mpr e.1))
    apply reach_iff.mpr
    rw [duo_code,duo_code]
    refine .edge (duo_good.mpr e.1) (duo_good.mpr e.1) ?_
    cases x <;> exact .flip [] none none _ _ _ _ [] (by decide) rfl

/-- At an isolated positive gap each exterior split yields an isolated vertex. -/
theorem duo_alone (e : Isolated A n) (p : 0 < n) (x : Bool) (i j : Nat) (W : Word) :
    Reach (both A) (duoWord x i n j) W ↔ W = duoWord x i n j := by
  rw [duo_component e]
  simp [Nat.ne_of_gt p]

/-- A two-particle word at contact satisfies case (ii). -/
theorem duo_low (z : A 0) (x : Bool) (i j : Nat) :
    Mobile (both A) (code (duoWord x i 0 j)) := by
  rw [duo_code]
  exact .inl (bright_contact ⟨z,z⟩ (by cases x <;> decide : x ≠ (!x)) (by simp [duo]))

/-- Equal isolated positive middle gaps give the same case (i) data.
This does not require the same split of the exterior vacancies. -/
theorem duo_fixed (e : Isolated A n) (p : 0 < n) (x : Bool) (i j k m : Nat) :
    Fixed (both A) (code (duoWord x i n j)) (code (duoWord x k n m)) := by
  rw [duo_code,duo_code]
  have edge : (mid x (!x) n).boundary := ⟨_,_,rfl,rfl,by cases x <;> decide⟩
  refine ⟨⟨⟨_,by simp [duo],edge⟩,?_⟩,?_⟩
  · intro a t d f
    simp only [duo,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl | rfl | rfl
    · simp [boundary] at d
    · exact (e.2.2.resolve_left (Nat.ne_of_gt p))
        ((duo_allowed (A := A) x n _).mp (f (n-1) (Nat.sub_le _ _)))
    · simp [boundary] at d
  · exact .cons ⟨rfl,rfl,fun k _ _ => free_of_not (by simp [boundary]) _ k⟩
      (.cons (Band.self ((duo_allowed x n n).mpr e.1))
        (.cons ⟨rfl,rfl,fun k _ _ => free_of_not (by simp [boundary]) _ k⟩ .nil))

end TwoRules
