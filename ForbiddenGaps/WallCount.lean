import ForbiddenGaps.WallBands

/-!
# Counting wall words (Paper I, Lemma 3.1)

All gaps other than the unique LR gap are unrestricted. Finiteness of the
alphabet does not imply finiteness of the band, so the two cases are separate.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Reduction Compartments

variable {K : Set ℕ} {w : Word} {B : Set ℕ} {a b c lo hi n : ℕ} {z : List ℕ}

/-- The gap vectors that decode to the wall, for positive particle counts. -/
def WallParts (a b c : ℕ) (B : Set ℕ) (z : List ℕ) :=
  Parts (a+c+1) b z ∧ entry z a ∈ B

/-- A wall necessarily has both species, sorted particles, and the indicated gap. -/
theorem read_wall (h : WallWord K a b c B w) :
    Fits a c 1 ∧ Chain a c 1 w ∧ WallParts a b c B (gaps w) ∧ ∃ lo, WallBand K B lo := by
  obtain ⟨con,adm,wall⟩ := h
  obtain ⟨bond,zero,eq,_⟩ := wall_coordinates wall
  rw [con.1] at bond eq
  obtain ⟨ha,hc,_⟩ := bond_iff.mpr bond
  rw [con.size] at hc
  have good := gz_not_mem adm bond
  refine ⟨⟨le_rfl,ha,by omega⟩,?_,⟨con.parts,?_⟩,band_start good eq zero (wall_room adm wall).2⟩
  · unfold Chain
    rw [show a-1+1 = a by omega,show a+1-1 = a by omega]
    exact wall_pattern wall.1 bond
  · rw [eq]
    exact SameBand.refl good

/-- Conversely, the sorted skeleton is legal for every vector in the wall simplex. -/
theorem build_wall (h : WallBand K B lo) (fit : Fits a c 1) (parts : WallParts a b c B z) :
    WallWord K a b c B (build a c 1 z) := by
  let w := build a c 1 z
  have pat := build_chain fit parts.1.1
  have ha := fit.2.1
  unfold Chain at pat
  rw [show a-1+1 = a by omega,show a+1-1 = a by omega] at pat
  have x : gz w a ∈ B := by rw [gz,show gaps w = z from (build_coords parts.1.1 1).2]; exact parts.2
  obtain ⟨good,be⟩ := h.at_gap x
  have only (i) : IsBond w i ↔ a = i := by rw [pattern_bonds pat ha]; omega
  have adm : Admissible K w := legal fun i bi => by rw [← (only i).mp bi]; exact good
  refine ⟨build_content fit parts.1,adm,?_,a,(only a).mpr rfl,?_,?_,be⟩
  · intro j d
    have := (pattern_descents pat ha (by omega)).mp d
    omega
  · intro ti
    have i := h.first
    have j := h.second
    rw [be] at i j
    have e := pinned ti.2 i
    have g := pinned ti.2 j
    omega
  · intro z0
    have := h.le z0
    have := h.1.1
    omega

/-- Transfer an exact count of sorted gap lists to a count of actual vertices. -/
theorem wall_via (h : WallBand K B lo) (fit : Fits a c 1)
    (count : Sized (WallParts a b c B) n) : Sized (WallWord K a b c B) n := by
  apply count.via (build a c 1)
  · exact fun _ => build_wall h fit
  · intro x y hx hy e
    have ge := congrArg gaps e
    rwa [(build_coords hx.1.1 1).2,(build_coords hy.1.1 1).2] at ge
  · intro v hv
    obtain ⟨_,pat,parts,_⟩ := read_wall hv
    exact ⟨gaps v,parts,build_recover fit hv.1 pat⟩

/-- Feasible budgets allow the gap to be exactly the minimum. The remainder
goes into the left exterior slot even when a=c=1. -/
theorem wall_witness (h : WallBand K B lo) (fit : Fits a c 1) (le : lo ≤ b) :
    ∃ w, WallWord K a b c B w := by
  let j : Fin (a+c+1) := ⟨a,by omega⟩
  let r := bump (0 : Fin (a+c+1)) (b-lo) (fun _ => 0)
  let x := bump j lo r
  refine ⟨_,build_wall h fit (z := List.ofFn x) ⟨⟨List.length_ofFn,?_⟩,?_⟩⟩
  · rw [List.sum_ofFn]
    unfold x r
    rw [bump_total,bump_total]
    simp [Nat.sub_add_cancel le]
  · change entry (List.ofFn x) j.val ∈ B
    have ne : j ≠ 0 := by
      intro eq
      have e : a = 0 := congrArg Fin.val eq
      have := fit.2.1
      omega
    rw [entry_tuple]
    simpa [x,r,bump,ne] using h.first

/-- Paper I, Lemma 3.1. Feasibility includes the cases of absent species. -/
theorem wall_nonempty_iff (h : WallBand K B lo) :
    (∃ w, WallWord K a b c B w) ↔ 1 ≤ a ∧ 1 ≤ c ∧ lo ≤ b := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨fit,_,p,_⟩ := read_wall hw
    exact ⟨fit.2.1,fit.2.2,(above_nonempty (i := a) (m := a+c) (by omega)).mp
      ⟨gaps w,p.1,h.le p.2⟩⟩
  · rintro ⟨ha,hc,le⟩
    exact wall_witness h ⟨le_rfl,ha,hc⟩ le

/-- Paper I, Lemma 3.1, infinite band. Only the lower bound contributes. -/
theorem wall_size_infinite (h : WallBand K B lo) (fit : Fits a c 1)
    (inf : B.Infinite) (b : ℕ) : Sized (WallWord K a b c B) (tailCount (a+c) b lo) := by
  apply wall_via h fit
  apply (above_size (i := a) (m := a+c) (by omega) b lo).congr
  intro z; rw [WallParts,h.infinite inf]; rfl

/-- Paper I, Lemma 3.1, finite band with specified maximum.
WallBand.max_exists supplies such a maximum for every finite wall band. -/
theorem wall_size_finite (h : WallBand K B lo) (fit : Fits a c 1)
    (top : hi ∈ B) (maxi : ∀ k ∈ B, k ≤ hi) (b : ℕ) :
    Sized (WallWord K a b c B) (tailCount (a+c) b lo - tailCount (a+c) b (hi+1)) := by
  apply wall_via h fit
  have counts := above_size (i := a) (m := a+c) (by omega) b
  have le := h.le top
  apply ((counts lo).diff (counts (hi+1)) (fun _ q => ⟨q.1,le.trans (Nat.le_of_lt q.2)⟩)).congr
  intro z
  constructor
  · rintro ⟨⟨parts,low⟩,ex⟩
    exact ⟨parts,h.interval top low (le_of_not_gt (fun gt => ex ⟨parts,gt⟩))⟩
  · rintro ⟨parts,mem⟩
    exact ⟨⟨parts,h.le mem⟩,fun e => Nat.not_lt.mpr (maxi _ mem) e.2⟩

end Counting
