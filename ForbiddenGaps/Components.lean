import ForbiddenGaps.Parameters

/-!
# Paper I, Theorem 1.1, in skeleton and gap coordinates

The classification is over actual words with fixed content. A component
name is either main, a band B for a wall, or the four jam parameters
encoded by JamKey. The relation HasClass is functional on admissible
words. Two admissible words of the same content are connected exactly
when their names agree. No finiteness assumption is made on K.
-/
namespace Classification
open Words Words.Letter Gaps Slides Zero Reduction Compartments Packing

variable {K : Set ℕ} {w u v : Word} {i f l g m : ℕ} {B C : Set ℕ} {d e : JamKey}

/-- A wall parameter is intrinsic to a word. -/
theorem wall_unique (a : Wall K B w) (b : Wall K C w) : B = C := by
  obtain ⟨flat,i,bi,_,_,rfl⟩ := a
  obtain ⟨_,j,bj,_,_,rfl⟩ := b
  rw [unique_bond flat bi bj]

/-- The first and last bonds are intrinsic, so the complete jam parameter
is intrinsic, even for a single isolated positive gap. -/
theorem jam_unique (a : Jam K d w) (b : Jam K e w) : d = e := by
  obtain ⟨f,l,x,rfl⟩ := a
  obtain ⟨g,m,y,rfl⟩ := b
  have a := (x.bounds y.start.1).1
  have b := (x.bounds y.finish.1).2
  have c := (y.bounds x.start.1).1
  have d := (y.bounds x.finish.1).2
  rw [Nat.le_antisymm a c,Nat.le_antisymm b d]

/-- In any admissible path starting in a wall, the skeleton remains
sorted and the band at the unique bond is unchanged. -/
theorem wall_preserved (hu : Admissible K u) (a : Wall K B u)
    (p : Reach (Admissible K) u v) : Wall K B v := by
  have path := closed hu (wall_blocked a).1 p
  obtain ⟨flat,i,b,nt,z,eq⟩ := a
  obtain ⟨s,band,_⟩ := slideReach_invariants hu path
  exact ⟨fun j d => flat j (d.congr s.symm),i,isBond_of_skeleton s b,
    fun t => nt ((tight_iff_slideReach hu path i).mpr t),z,eq.trans (band_eq (band i b))⟩

/-- In a jam, every interior gap is fixed along the entire component.
Even offsets are tight and odd offsets lie between two tight slots. -/
theorem Frame.stationary (a : Frame K u f l) (hu : Admissible K u) (p : SlideReach K u v)
    (lo : f ≤ i) (hi : i ≤ l) : gz u i = gz v i := by
  rcases (a.middle i lo hi).2 with ⟨ti,_⟩|⟨di,_⟩
  · exact ((slideReach_invariants hu p).2.2.1 i ti).1.symm
  · exact descent_fixed hu a.terminal p di

/-- A slide path out of a jam retains the same alternating chain. -/
theorem Frame.preserved (a : Frame K u f l) (hu : Admissible K u) (p : SlideReach K u v) :
    Frame K v f l := by
  have s := slideReach_skeleton p
  have eq : bits u = bits v := by unfold bits; rw [s]
  refine ⟨(tight_iff_slideReach hu p f).mp a.start,(tight_iff_slideReach hu p l).mp a.finish,
    a.order,?_,?_,?_⟩
  · rw [← eq]; exact a.left
  · rw [← eq,← s]; exact a.right
  · intro j lo hi
    rw [← a.stationary hu p lo hi]
    obtain ⟨pos,⟨tj,e⟩|⟨dj,e⟩⟩ := a.middle j lo hi
    · exact ⟨pos,.inl ⟨(tight_iff_slideReach hu p j).mp tj,e⟩⟩
    · exact ⟨pos,.inr ⟨dj.congr s,e⟩⟩

/-- The two exterior loads and all internal parameters are invariant. -/
theorem Frame.key_eq (a : Frame K u f l) (hu : Admissible K u) (p : SlideReach K u v) :
    key u f l = key v f l := by
  obtain ⟨_,_,fix,count⟩ := slideReach_invariants hu p
  have front := (fix f a.start).2
  obtain ⟨gap,prior⟩ := fix l a.finish
  have rear : pre v (l+1) = pre u (l+1) := by
    simp only [pre,Finset.sum_range_succ] at prior ⊢
    rw [gap,prior]
  have inner : (key u f l).middle = (key v f l).middle := by
    funext k
    simp only [key]
    have le := a.order
    split_ifs
    · exact a.stationary hu p (by omega) (by omega)
    · rfl
  simp only [key] at inner ⊢
  rw [inner,front,rear,count]

/-- No admissible path can change the jam parameters. -/
theorem jam_preserved (hu : Admissible K u) (a : Jam K d u)
    (p : Reach (Admissible K) u v) : Jam K d v := by
  obtain ⟨f,l,x,rfl⟩ := a
  have path := closed hu x.blocked p
  exact ⟨f,l,x.preserved hu path,x.key_eq hu path⟩

/-- The residual class in the paper, defined without using reachability. -/
def Main (K : Set ℕ) (w : Word) :=
  Admissible K w ∧ ¬ ((∃ B, Wall K B w) ∨ ∃ d, Jam K d w)

/-- Paper I 3.4, stronger first alternative. The packing argument reaches
m₀ for every residual word, whether terminal or not. -/
theorem main_iff (h0 : 0 ∉ K) (hw : Admissible K w) :
    Main K w ↔ Reach (Admissible K) w (normal w) := by
  rw [standard_iff h0 hw,blocked_iff hw]
  exact ⟨And.right,fun h => ⟨hw,h⟩⟩

/-- The standard word belongs to the residual class for every content. -/
theorem standard_main (h0 : 0 ∉ K) (w : Word) : Main K (normal w) := by
  apply (main_iff h0 (normal_good h0 w)).mpr
  rw [← normal_eq (normal_perm w)]
  exact .refl

/-- Exactly the three kinds of names in Paper I. Unused names have no
vertices and do not label components. -/
inductive Name where
  | main
  | wall (B : Set ℕ)
  | jam (d : JamKey)

/-- Name membership, expressed entirely by gaps, particles and admissibility. -/
def HasClass (K : Set ℕ) (w : Word) : Name → Prop
  | .main => Main K w
  | .wall B => Admissible K w ∧ Wall K B w
  | .jam d => Admissible K w ∧ Jam K d w

variable {x y : Name}

/-- Distinct names have disjoint vertex sets. -/
theorem name_unique (a : HasClass K w x) (b : HasClass K w y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact absurd (.inl ⟨_,b.2⟩) a.2
  · exact absurd (.inr ⟨_,b.2⟩) a.2
  · exact absurd (.inl ⟨_,a.2⟩) b.2
  · exact congrArg Name.wall (wall_unique a.2 b.2)
  · exact (disjoint a.2 b.2).elim
  · exact absurd (.inr ⟨_,a.2⟩) b.2
  · exact (disjoint b.2 a.2).elim
  · exact congrArg Name.jam (jam_unique a.2 b.2)

/-- Every admissible word has exactly one component name. -/
theorem unique_class (hw : Admissible K w) : ∃! x, HasClass K w x := by
  by_cases h : (∃ B, Wall K B w) ∨ ∃ d, Jam K d w
  · rcases h with ⟨B,b⟩|⟨d,j⟩
    · have a : HasClass K w (.wall B) := ⟨hw,b⟩
      exact ⟨_,a,fun _ c => name_unique c a⟩
    · have a : HasClass K w (.jam d) := ⟨hw,j⟩
      exact ⟨_,a,fun _ c => name_unique c a⟩
  · have a : HasClass K w .main := ⟨hw,h⟩
    exact ⟨_,a,fun _ c => name_unique c a⟩

/-- A nonempty named class of fixed content is a whole component. -/
theorem component (h0 : 0 ∉ K) (hu : Admissible K u) (hv : Admissible K v)
    (perm : u.Perm v) (a : HasClass K u x) :
    Reach (Admissible K) u v ↔ HasClass K v x := by
  cases x with
  | main =>
    have p := (main_iff h0 hu).mp a
    rw [normal_eq perm] at p
    change Reach (Admissible K) u v ↔ Main K v
    rw [main_iff h0 hv]
    exact ⟨fun t => t.symm.trans p,fun t => p.trans t.symm⟩
  | wall B =>
    constructor
    · exact fun p => ⟨hv,wall_preserved hu a.2 p⟩
    · exact fun b => (SlideClasses.as_edges
        (SlideClasses.realize hu hv (wall_match hu perm a.2 b.2))).reach
  | jam d =>
    constructor
    · exact fun p => ⟨hv,jam_preserved hu a.2 p⟩
    · exact fun b => (SlideClasses.as_edges
        (SlideClasses.realize hu hv (jam_match hu perm a.2 b.2))).reach

/-- Paper I 1.1. The same-content graph has exactly the nonempty
parameter classes as its components, with m₀ in the main class. -/
theorem classification (h0 : 0 ∉ K) (hu : Admissible K u) :
    HasClass K (normal u) .main ∧ u.Perm (normal u) ∧ (∃! x, HasClass K u x) ∧
      ∀ v, Admissible K v → u.Perm v → ∀ x, HasClass K u x →
        (Reach (Admissible K) u v ↔ HasClass K v x) :=
  ⟨standard_main h0 u,normal_perm u,unique_class hu,
    fun _ hv perm _ a => component h0 hu hv perm a⟩

end Classification
