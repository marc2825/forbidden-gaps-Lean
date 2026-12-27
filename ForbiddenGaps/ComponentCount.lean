import ForbiddenGaps.WallCount
import ForbiddenGaps.Coefficients

/-!
# The component count in fixed content (Paper I, Corollary 1.2)

First count the names of inhabited classes. Then transport that count to
the distinct sets of reachable vertices. The latter definition does not
refer to walls, jams, the main component, or the classification.
-/
namespace Counting
open Words Words.Letter Classification Packing
variable {K : Set ℕ} {a b c n lo : ℕ} {w : Word} {x : Classification.Name}

/-- The count of admissible nonsingleton band minima through b. -/
noncomputable def beta (K : Set ℕ) (b : ℕ) : ℕ := by
  classical
  exact ((Finset.range (b+1)).filter (Start K)).card

/-- A name is counted only if it has a witness with this exact content. -/
def Realized (K : Set ℕ) (a b c : ℕ) (x : Classification.Name) :=
  ∃ w, Content a b c w ∧ HasClass K w x

/-- The inhabited wall names. -/
def WallNames (K : Set ℕ) (a b c : ℕ) (x : Classification.Name) :=
  Realized K a b c x ∧ ∃ B, x = .wall B

/-- The inhabited jam names. -/
def JamNames (K : Set ℕ) (a b c : ℕ) (x : Classification.Name) :=
  Realized K a b c x ∧ ∃ d, x = .jam d

/-- A component as a set of vertices reached from a single admissible word. -/
def IsComponent (K : Set ℕ) (a b c : ℕ) (S : Set Word) :=
  ∃ u, Content a b c u ∧ Admissible K u ∧
    ∀ v, v ∈ S ↔ Content a b c v ∧ Admissible K v ∧ Reach (Admissible K) u v

/-- Set of words with a given name and content. -/
def namedSet (K : Set ℕ) (a b c : ℕ) (x : Classification.Name) : Set Word :=
  {w | Content a b c w ∧ HasClass K w x}

/-- An inhabited class consists of vertices of the graph. -/
theorem class_good (cl : HasClass K w x) : Admissible K w := by
  cases x <;> exact cl.1

/-- Counting names is equivalent to counting the distinct reachability sets. -/
theorem count_sets (h0 : 0 ∉ K) (count : Sized (Realized K a b c) n) :
    Sized (IsComponent K a b c) n := by
  apply count.via (namedSet K a b c)
  · rintro x ⟨u,cu,cl⟩
    have hu := class_good cl
    refine ⟨u,cu,hu,fun v => ⟨?_,?_⟩⟩
    · rintro ⟨cv,r⟩
      have hv := class_good r
      exact ⟨cv,hv,(component h0 hu hv (cu.perm cv) cl).mpr r⟩
    · rintro ⟨cv,hv,p⟩
      exact ⟨cv,(component h0 hu hv (cu.perm cv) cl).mp p⟩
  · rintro x y ⟨u,cu,cl⟩ _ eq
    have ux : u ∈ namedSet K a b c x := ⟨cu,cl⟩
    rw [eq] at ux
    exact name_unique cl ux.2
  · rintro S ⟨u,cu,hu,r⟩
    obtain ⟨x,cl,_⟩ := unique_class hu
    refine ⟨x,⟨u,cu,cl⟩,?_⟩
    ext v
    rw [r]
    constructor
    · rintro ⟨cv,hc⟩
      have hv := class_good hc
      exact ⟨cv,hv,(component h0 hu hv (cu.perm cv) cl).mpr hc⟩
    · rintro ⟨cv,hv,p⟩
      exact ⟨cv,(component h0 hu hv (cu.perm cv) cl).mp p⟩

/-- The standard word always supplies the main component, even for empty content. -/
theorem main_exists (h0 : 0 ∉ K) (a b c : ℕ) : Realized K a b c .main := by
  let u : Word := List.replicate a L ++ List.replicate b o ++ List.replicate c R
  have con : Content a b c u := by simp [Content,u,List.count_replicate]
  have p := normal_perm u
  refine ⟨normal u,?_,standard_main h0 u⟩
  unfold Content
  rw [← p.count_eq,← p.count_eq,← p.count_eq]
  exact con

/-- The filtered minima enumerate the first entries of all possible wall bands. -/
theorem starts_size (K : Set ℕ) (b : ℕ) :
    Sized (fun lo => Start K lo ∧ lo ≤ b) (beta K b) := by
  classical
  refine ⟨(Finset.range (b+1)).filter (Start K),?_,rfl⟩
  intro lo
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,and_comm]

/-- The term beta(b) counts wall names once each, regardless of their sizes. -/
theorem wall_names (K : Set ℕ) (b : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Sized (WallNames K a b c) (beta K b) := by
  apply (starts_size K b).via (fun lo => .wall (bandOf K lo))
  · rintro lo ⟨s,le⟩
    have wb : WallBand K (bandOf K lo) lo := ⟨s,rfl⟩
    obtain ⟨w,con,adm,wall⟩ := (wall_nonempty_iff wb).mpr ⟨ha,hc,le⟩
    exact ⟨⟨w,con,adm,wall⟩,_,rfl⟩
  · rintro i j ⟨si,_⟩ ⟨sj,_⟩ eq
    have wb : WallBand K (bandOf K i) i := ⟨si,rfl⟩
    exact wb.unique ⟨sj,Classification.Name.wall.inj eq⟩
  · rintro x ⟨mem,B,rfl⟩
    obtain ⟨w,con,adm,wall⟩ := mem
    have hw : WallWord K a b c B w := ⟨con,adm,wall⟩
    obtain ⟨lo,wb⟩ := (read_wall hw).2.2.2
    have le := ((wall_nonempty_iff wb).mp ⟨w,hw⟩).2.2
    exact ⟨lo,⟨wb.1,le⟩,congrArg Classification.Name.wall wb.2.symm⟩

/-- Each affordable key of an allowed height occurs exactly once as a jam name. -/
theorem jam_names (K : Set ℕ) (a b c : ℕ) :
    Sized (JamNames K a b c) (∑ n ∈ Finset.range (min a c), jamCoeff K n b) := by
  have u := Sized.range (fun n => Keys K n b) (fun n => jamCoeff K n b)
    (n := min a c) (fun n _ => keys_size K n b)
    (fun i j d x y => Nat.succ.inj (x.2.1.symm.trans y.2.1))
  apply u.via Classification.Name.jam
  · rintro d ⟨n,lt,ok,h,e⟩
    have fit : Fits a c d.h := ⟨ok.pos,by omega,by omega⟩
    obtain ⟨w,con,adm,j⟩ := jam_nonempty_iff.mpr ⟨ok,fit,e⟩
    exact ⟨⟨w,con,adm,j⟩,d,rfl⟩
  · exact fun _ _ _ _ eq => Classification.Name.jam.inj eq
  · rintro x ⟨mem,d,rfl⟩
    obtain ⟨ok,⟨pos,ha,hc⟩,e⟩ := (jam_nonempty_iff (d := d) (K := K)
      (a := a) (b := b) (c := c)).mp mem
    exact ⟨d,⟨d.h-1,by omega,ok,by omega,e⟩,rfl⟩

end Counting
