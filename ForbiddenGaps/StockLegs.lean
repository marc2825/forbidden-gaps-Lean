import ForbiddenGaps.StockWords
import ForbiddenGaps.CleanFactor
import ForbiddenGaps.ProtectedEnds

/-!
# From two projection estimates to three legs, Paper II, Theorem 4.7
-/
namespace Stocks
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Gaps Classification

/-- A legal path witness with a non-strict upper bound on its length. -/
def Budget (K : Set ℕ) (u v : Word) (n : ℕ) :=
  ∃ i ≤ n, Steps (edges K) u v i

/-- Concatenation adds the upper bounds. -/
theorem Budget.join (h : Budget K u v i) (d : Budget K v w j) :
    Budget K u w (i+j) := by
  obtain ⟨_,x,a⟩ := h
  obtain ⟨_,y,b⟩ := d
  exact ⟨_,Nat.add_le_add x y,a.join b⟩

/-- Reverse a path without changing its budget. -/
theorem Budget.symm (h : Budget K u v i) : Budget K v u i := by
  obtain ⟨n,d,q⟩ := h
  exact ⟨n,d,q.reverse (fun _ _ e => e.symm)⟩

/-- Mirror a path, exchanging both particle species and exteriors. -/
theorem Budget.mirror (h : Budget K u v i) : Budget K (sigma u) (sigma v) i := by
  obtain ⟨n,d,q⟩ := h
  obtain ⟨_,_,r⟩ := Collar.record q
  exact ⟨_,d,r.mirror.steps⟩

/-- A path preserves the content. -/
theorem Budget.perm (h : Budget K u v i) : u.Perm v := by
  obtain ⟨_,_,q⟩ := h
  obtain ⟨_,_,r⟩ := Collar.record q
  exact r.perm

/-- Admissibility propagates along any such path, including empty walks. -/
theorem Budget.good (h : Budget K u v i) (g : Admissible K u) : Admissible K v := by
  obtain ⟨_,_,q⟩ := h
  exact (show Reach (Admissible K) u v from q.reach).prop g

/-- The ambient distance is at most any legal path budget. -/
theorem Budget.lower (h : Budget K u v i) : distance Swap u v ≤ i := by
  obtain ⟨n,d,q⟩ := h
  have x := q.mono (F := Swap) (fun _ _ e => e.2.2)
  exact ((exact_of_steps x).2 _ x).trans d

/-- The legal distance is at most any witnessed path budget. -/
theorem Budget.bound (h : Budget K u v i) : distance (edges K) u v ≤ i := by
  obtain ⟨n,d,q⟩ := h
  exact ((exact_of_steps q).2 _ q).trans d

/-- One specified active letter in the transport estimate of Lemma 4.6.
This is an explicit hypothesis, with a path witness and a fixed constant. -/
def Leg (K : Set ℕ) (p C : ℕ) (X : Letter) := ∀ {u v : Word},
  u.Perm v → erase X u = erase X v →
  Admissible K (wrap p u) → Admissible K (wrap p v) →
  Budget K (wrap p u) (wrap p v) (distance Swap u v + C*(wrap p u).length)

variable {C : ℕ}

/-- Only the R and vacancy cases require separate constructions. -/
theorem left_leg (right : Leg K p C R) : Leg K p C L := by
  intro u v perm fixed gu gv
  have m : erase R (sigma u) = erase R (sigma v) := by rw [mirror_L,mirror_L,fixed]
  have x := admissible_sigma.mpr gu
  have y := admissible_sigma.mpr gv
  rw [reflect] at x y
  have r := (right (reflect_perm perm) m x y).mirror
  rw [reflect,reflect,sigma_sigma,sigma_sigma,reflect_distance perm] at r
  have e : (wrap p (sigma u)).length = (wrap p u).length := by
    rw [← reflect]
    simp only [sigma,List.length_reverse,List.length_map]
  rwa [e] at r

/-- Permuting the middle factor preserves the full length. -/
theorem size (p : ℕ) (q : u.Perm v) : (wrap p u).length = (wrap p v).length := by
  simp only [wrap,List.length_append,q.length_eq]

/-- A packed intermediate factor is admissible inside the fixed ends. -/
theorem middle (h0 : 0 ∉ K) (p : ℕ) (g : Admissible Scan.positive u) :
    Admissible K (wrap p u) :=
  (legal h0 p).mpr (low_good (Scan.packed_low h0 g))

/-- The three-leg reduction in the proof of Theorem 4.7. Its only
transport assumptions are R and vacancy legs on equal projections.
Cleaning costs at most 4b for the vacancies of the middle factor. -/
theorem three_legs (h0 : 0 ∉ K) (r : Leg K p C R) (z : Leg K p C o)
    (perm : u.Perm v) (gu : Admissible K (wrap p u)) (gv : Admissible K (wrap p v)) :
    Budget K (wrap p u) (wrap p v)
      (distance Swap u v + 4*u.count o + 3*(C*(wrap p u).length)) := by
  obtain ⟨x,y,px,py,cx,cy,hx,hxy,hy,_,lengths,_⟩ := Cleaning.cleaned_factorization perm
  have gx := middle h0 p cx
  have gy := middle h0 p cy
  have d := r px hx gu gx
  have e := z (px.symm.trans py) (by rw [erase_o,erase_o,hxy]) gx gy
  have f := left_leg r (py.symm.trans perm) hy gy gv
  rw [← size p px] at e
  rw [← size p py] at f
  obtain ⟨k,l,w⟩ := (d.join e).join f
  exact ⟨k,by omega,w⟩

end Stocks
