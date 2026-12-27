import ForbiddenGaps.DistanceBands

/-!
# Paper II, the fixed-content components of Theorem 2.1

The classification is restated as an equality of sets of vertices.
The two exceptional families have constructive descriptions by all
exterior gaps. Empty parameter classes are excluded explicitly.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

/-- A wall consists exactly of the sorted decodings with one crossing
gap chosen from a nontrivial band disjoint from the zero band. -/
theorem wall_iff :
    WallWord K a b c I u ↔
    MaxInterval K I ∧ 0 ∉ I ∧ (∃ i j, i ∈ I ∧ j ∈ I ∧ i ≠ j) ∧
    Fits a c 1 ∧ ∃ z, WallParts a b c I z ∧ u = build a c 1 z := by
  constructor
  · intro h
    obtain ⟨fit,chain,parts,lo,start⟩ := read_wall h
    have room := wall_room h.2.1 h.2.2
    exact ⟨band_interval.mp ⟨lo,start.1.2.2.1,start.2⟩,room.1,room.2,fit,
      gaps u,parts,(build_recover fit h.1 chain).symm⟩
  · rintro ⟨maxi,zero,room,fit,z,parts,rfl⟩
    obtain ⟨x,ok,eq⟩ := band_interval.mpr maxi
    obtain ⟨lo,h⟩ := band_start ok eq zero room
    exact build_wall h fit parts

/-- A jam has precisely the indicated alternating isolated gaps and
positive separators, with arbitrary outer compositions of r and s. -/
theorem jam_iff (q : JamKey) :
    JamWord K a b c q u ↔ ValidKey K q ∧ Fits a c q.h ∧ weight q = b ∧
      ∃ z, Exterior a c q z ∧ u = build a c q.h (joinGaps q z) := by
  constructor
  · rintro ⟨con,_,f,l,h,rfl⟩
    obtain ⟨fit,chain,eq,z,ext,gap⟩ := decompose con h
    exact ⟨valid_key h,fit,eq,z,ext,by rw [← gap]; exact (build_recover fit con chain).symm⟩
  · rintro ⟨valid,fit,eq,z,ext,rfl⟩
    exact build_jam valid fit eq ext

/-- The three families, restricted to a single content. -/
def Family (K : Set ℕ) (a b c : ℕ) (x : Classification.Name) : Set Word :=
  {w | Content a b c w ∧ HasClass K w x}

/-- The main family is the complement of every wall and jam among
the admissible vertices of the given content. -/
theorem residual_iff :
    u ∈ Family K a b c .main ↔ Content a b c u ∧ Admissible K u ∧
      (∀ I, ¬ WallWord K a b c I u) ∧ ∀ q, ¬ JamWord K a b c q u := by
  change Content a b c u ∧ Main K u ↔ _
  constructor
  · rintro ⟨con,h,f⟩
    exact ⟨con,h,fun _ t => f (.inl ⟨_,t.2.2⟩),fun _ t => f (.inr ⟨_,t.2.2⟩)⟩
  · rintro ⟨con,h,w,j⟩
    refine ⟨con,h,?_⟩
    rintro (⟨I,x⟩|⟨q,y⟩)
    · exact w I ⟨con,h,x⟩
    · exact j q ⟨con,h,y⟩

/-- A connected component is the set of vertices reachable from a
fixed admissible vertex, including that vertex itself. -/
def Component (K : Set ℕ) (a b c : ℕ) (S : Set Word) :=
  ∃ w, Content a b c w ∧ Admissible K w ∧
    S = {v | Reach (Admissible K) w v}

/-- Membership in a named family implies legality independently of its name. -/
theorem family_good {x : Classification.Name} (h : HasClass K u x) : Admissible K u := by
  cases x <;> exact h.1

/-- The unrestricted reach relation never leaves the content, including
on paths of length zero. -/
theorem family_eq (h0 : 0 ∉ K) {x : Classification.Name} (h : u ∈ Family K a b c x) :
    Family K a b c x = {v | Reach (Admissible K) u v} := by
  have g := family_good h.2
  ext v
  change Content a b c v ∧ HasClass K v x ↔ Reach (Admissible K) u v
  constructor
  · rintro ⟨con,label⟩
    exact (component h0 g (family_good label) (h.1.perm con) h.2).mpr label
  · intro r
    exact ⟨content_step h.1 r.perm,(component h0 g (r.prop g) r.perm h.2).mp r⟩

/-- A nonempty component cannot have two distinct parameter names. -/
theorem family_unique {x y : Classification.Name} (h : u ∈ Family K a b c x)
    (e : Family K a b c x = Family K a b c y) : x = y :=
  name_unique h.2 (show u ∈ Family K a b c y by rwa [← e]).2

/-- Theorem 2.1. Each component is exactly one nonempty parameter
family. The standard word belongs to the residual family for all contents. -/
theorem theorem_2_1 (h0 : 0 ∉ K) (a b c : ℕ) :
    north a b c ∈ Family K a b c .main ∧
    ∀ S, Component K a b c S ↔
      ∃! x, (Family K a b c x).Nonempty ∧ S = Family K a b c x := by
  refine ⟨⟨(corner_counts a b c).1,north_main h0 a b c⟩,?_⟩
  intro S
  constructor
  · rintro ⟨u,hu,gu,rfl⟩
    obtain ⟨x,m,_⟩ := unique_class gu
    have f : u ∈ Family K a b c x := ⟨hu,m⟩
    refine ⟨x,⟨⟨u,f⟩,(family_eq h0 f).symm⟩,?_⟩
    intro y h
    exact (family_unique f ((family_eq h0 f).trans h.2)).symm
  · rintro ⟨x,⟨⟨u,f⟩,rfl⟩,_⟩
    exact ⟨u,f.1,family_good f.2,family_eq h0 f⟩

end PaperII
