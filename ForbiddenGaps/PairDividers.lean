import ForbiddenGaps.PairPattern
import ForbiddenGaps.PairRemark

/-!
# The 2h+1 chamber factors

List the positions of the L and R of each block in increasing order,
using the number of preceding fillers as coordinate. Exterior factors
may have no fillers. Their counts then vanish automatically.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {U V W L R : Word} {xs ys ls rs : List Bool}
variable {X Y Z H T : Painted} {a₁ a₂ : Tile}


/-- The list of delimiter positions of LR slots, in order, starting
with s fillers already seen. -/
def dividers (s : Nat) : Row → List Nat
  | [] => []
  | a :: r =>
    let t := dividers (s+a.z) r
    if a.left = some false ∧ a.right = some true then s :: (s+a.z) :: t else t

/-- There are exactly two delimiters per block, hence 2h+1 factors
when the exterior factors are included. -/
theorem divider_count (s : Nat) (w : Row) :
    (dividers s w).length = 2 * bonds w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [dividers,bonds]
    split <;> simp [ih] <;> omega

/-- The enumerated positions are precisely the two cumulative values
before and after a bond. -/
theorem mem_dividers (i : Nat) :
    k ∈ dividers i w ↔ ∃ l a r, w = l ++ a :: r ∧ Bond a ∧
      (k = i + load l ∨ k = i + load l + a.z) := by
  induction w generalizing i with
  | nil => simp [dividers]
  | cons b w ih =>
    have t : k ∈ dividers i (b :: w) ↔
        (Bond b ∧ (k = i ∨ k = i + b.z)) ∨ k ∈ dividers (i+b.z) w := by
      unfold Bond
      rw [dividers]
      split <;> simp_all only [List.mem_cons,true_and,false_and,false_or,or_assoc]
    rw [t,ih]
    constructor
    · rintro (⟨f,h⟩ | ⟨l,a,r,rfl,f,h⟩)
      · exact ⟨[],b,w,rfl,f,by simpa [load]⟩
      · exact ⟨b :: l,a,r,rfl,f,by simpa [load,Nat.add_assoc] using h⟩
    · rintro ⟨(_|⟨c,l⟩),a,r,e,f,h⟩ <;> simp only [List.nil_append,List.cons_append,
        List.cons.injEq] at e
      · obtain ⟨rfl,rfl⟩ := e
        exact .inl ⟨f,by simpa [load] using h⟩
      · obtain ⟨rfl,rfl⟩ := e
        exact .inr ⟨_,_,_,rfl,f,by simpa [load,Nat.add_assoc] using h⟩

/-- The local hard-slot cuts are exactly the displayed chamber boundaries
in a jam. All LR slots in that expression are blocks. -/
theorem Jam.dividers_eq (h : Jam A w) :
    Cut A w = (fun k => k ∈ dividers 0 w) := by
  funext k
  apply propext
  simp only [mem_dividers,Nat.zero_add]
  constructor
  · rintro ⟨l,a,r,e,b,t⟩
    exact ⟨l,a,r,e,b.1,t⟩
  · rintro ⟨l,a,r,e,b,t⟩
    exact ⟨l,a,r,e,h.2.1 a (by simp [e]) b,t⟩

/-- Paper I, full Proposition 6.8 with the explicit block grammar
and its list of chamber dividers, in forbidden-set notation. -/
theorem two_fillers_pattern {K : Nat → Prop} (z : ¬ K 0)
    (e : X.Perm Y) (g : Avoid (fun k => ¬ K k) X) (h : Avoid (fun k => ¬ K k) Y) :
    let A := fun k => ¬ K k
    let u := code (erase X)
    Walk (Avoid A) X Y ↔ Reach (one A) (erase X) (erase Y) ∧
      (Pattern A u → Chambers (fun k => k ∈ dividers 0 u) (colors X) (colors Y)) := by
  dsimp only
  rw [two_fillers (A := fun k => ¬ K k) z e g h,
    pattern_iff ((legal_code _).mp (avoid_iff.mp g)) (scan_link _ _)]
  constructor <;> rintro ⟨p,t⟩ <;> refine ⟨p,fun j => ?_⟩
  · rw [← j.dividers_eq]; exact t j
  · rw [j.dividers_eq]; exact t j

end TwoRules
