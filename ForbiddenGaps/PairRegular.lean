import ForbiddenGaps.PairContact

/-!
# Representatives with enough flexibility

Outside jams, every component has a representative with at most one
bond and no rigid slot. This statement includes isolated zero.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Number of LR bonds in an arbitrary fragment. -/
def bonds : Row → Nat
  | [] => 0
  | a :: r => (if a.left = some false ∧ a.right = some true then 1 else 0) + bonds r
/-- Counts are additive on gap fragments. -/
@[simp] theorem bonds_cat (l r : Row) : bonds (l ++ r) = bonds l + bonds r := by
  induction l <;> simp [bonds, *,Nat.add_assoc]
/-- Clear fragments have no bonds. -/
theorem Clear.zero (h : Clear w) : bonds w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [bonds,if_neg (show ¬ (a.left = some false ∧ a.right = some true) from h _ (by simp)),ih (fun b m => h b (by simp [m]))]
/-- A representative permitting all adjacent filler exchanges. -/
def Regular (A : Nat → Prop) (w : Row) :=
  bonds w ≤ 1 ∧ ∀ a ∈ w, flex (one A) a
/-- Clear rows are regular. -/
theorem Clear.regular (h : Clear w) (A : Nat → Prop) : Regular A w :=
  ⟨by rw [h.zero]; decide,fun _ m => (h.free A m).flexible⟩
/-- A unique flexible bond with clear wings suffices. -/
theorem regular_one (c : Clear l) (d : Clear r) (f : flex (one A) a) :
    Regular A (l ++ a :: r) := by
  refine ⟨?_,?_⟩
  · rw [bonds_cat,c.zero,bonds,d.zero]; split <;> decide
  · intro b m
    simp only [List.mem_append,List.mem_cons] at m
    rcases m with m | rfl | m
    · exact (c.free A m).flexible
    · exact f
    · exact (d.free A m).flexible
/-- Either the initial row is a jam, or a regular row is reachable.
No classification theorem or representative is assumed. -/
theorem alternative (z : A 0) (g : Good (one A) w) (k : Linked none w) :
    Jam A w ∨ ∃ u, Route (one A) w u ∧ Regular A u := by
  obtain ⟨u,p,h⟩ := least_exists k g
  rcases h.options z with j | c | ⟨l,a,r,rfl,c,d,b,e⟩
  · exact .inl (p.back.closed j).1
  · exact .inr ⟨_,p,c.regular A⟩
  · right
    by_cases t : a.z = 0
    · have m : a = B 0 := by cases a; simp [Bond] at b; simp at t; simp [b.1,b.2,t]
      subst a
      obtain ⟨v,q,f⟩ := release_zero z h.2.1 h.1 c d
      exact ⟨_,p.join q,f.regular A⟩
    · have f : flex (one A) a := Classical.byContradiction
        fun y => e ⟨b,Nat.pos_of_ne_zero t,y⟩
      exact ⟨_,p,regular_one c d f⟩

end TwoRules
