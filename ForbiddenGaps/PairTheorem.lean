import ForbiddenGaps.PairPacking

/-!
# The classification with two ordered constraints

Paper I, Proposition 6.7 in the submission and 6.9 in the full version.
The allowed sets need not be finite or eventually periodic.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}
variable {U V W L R : Word}

/-- An isolated allowed gap, including the endpoint zero. -/
def Isolated (A : Nat → Prop) (n : Nat) := A n ∧ ¬ A (n+1) ∧ (n = 0 ∨ ¬ A (n-1))

/-- A particle pair with no isolated loads is flexible at every legal gap. -/
theorem flex_of_no {A : Nat → Prop} (e : ∀ n, a.allow F n ↔ A n)
    (g : a.ok F) (h : ∀ n, ¬ Isolated A n) : a.flex F := by
  by_cases y : A (a.z+1)
  · exact .inl ((e _).mpr y)
  have t : ¬ (a.z = 0 ∨ ¬ A (a.z-1)) := fun b => h _ ⟨(e _).mp g,y,b⟩
  have p : a.z ≠ 0 := fun k => t (.inl k)
  have b : A (a.z-1) := Classical.byContradiction fun k => t (.inr k)
  refine .inr ⟨a.put (a.z-1),?_,(e _).mpr b⟩
  cases a; simp [put,up] at p ⊢; omega

/-- The two hypotheses on isolated loads suffice for the local
flexibility test, including unrestricted exterior and same-species gaps. -/
theorem fluid_of_no (a : ∀ n, ¬ Isolated F.lr n) (b : ∀ n, ¬ Isolated F.rl n) : Fluid F := by
  intro c g
  by_cases h : c.boundary
  · obtain ⟨x,y,p,q,e⟩ := h
    cases x <;> cases y
    · contradiction
    · exact flex_of_no (by simp [allow,p,q]) g a
    · exact flex_of_no (by simp [allow,p,q]) g b
    · contradiction
  · exact (free_of_not h F).flexible

/-- A skeleton with at least one boundary, all of whose boundary bands
exclude zero. -/
def High (F : Rules) (w : Row) :=
  (∃ a ∈ w, a.boundary) ∧ ∀ a ∈ w, a.boundary → ¬ a.low F

/-- The two classes of patterns are exhaustive and disjoint. -/
theorem high_iff : High F w ↔ ¬ Mobile F w := by
  constructor
  · rintro ⟨⟨a,m,h⟩,k⟩ (⟨b,n,t,y⟩ | g)
    · exact k b n t y
    · exact g a m h
  · intro n
    refine ⟨?_,fun a m h y => n (.inl ⟨a,m,h,y⟩)⟩
    exact Classical.byContradiction fun t => n (.inr fun a m h => t ⟨a,m,h⟩)

/-- Case (i) is parameterized by the skeleton and the boundary bands.
Equal-end and exterior gaps carry no additional band information. -/
def Fixed (F : Rules) (u v : Row) := High F u ∧ Match F u v

/-- The two-sided classification under the local flexibility hypothesis. -/
theorem classify (c : Contact F) (h : Fluid F) (p : U.Perm V)
    (g : Legal F U) (t : Legal F V) :
    Reach F U V ↔ Fixed F (code U) (code V) ∨ (Mobile F (code U) ∧ Mobile F (code V)) := by
  constructor
  · intro s
    by_cases m : Mobile F (code U)
    · exact .inr ⟨m,s.project.mobile c m⟩
    · exact .inl ⟨high_iff.mpr m,(s.project.frozen c m).matching⟩
  · rintro (⟨_,e⟩ | ⟨a,b⟩)
    · exact reach_iff.mpr (slides_of_match h ((legal_code _).mp g) ((legal_code _).mp t)
        (scan_link _ _) (scan_link _ _) e (stats p).1).full
    · exact mobile_reach c h p g t a b

/-- Paper I, two-sided proposition. For arbitrary allowed sets containing
zero and having no isolated gap, the two listed cases describe exactly
the nonempty components at each fixed content. -/
theorem two_sided {A B : Nat → Prop} (a0 : A 0) (b0 : B 0)
    (a : ∀ n, ¬ Isolated A n) (b : ∀ n, ¬ Isolated B n)
    (p : U.Perm V) (g : Legal ⟨A,B⟩ U) (t : Legal ⟨A,B⟩ V) :
    Reach ⟨A,B⟩ U V ↔ Fixed ⟨A,B⟩ (code U) (code V) ∨
      (Mobile ⟨A,B⟩ (code U) ∧ Mobile ⟨A,B⟩ (code V)) :=
  classify ⟨a0,b0⟩ (fluid_of_no a b) p g t

end TwoRules
