import ForbiddenGaps.PileSweep
import ForbiddenGaps.QuadraticPath

/-!
# Packing to one side with O(bN) moves, Paper II, Corollary A.8
-/
namespace Few
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep Gaps Classification

variable {N B : ℕ}

/-- The reflected packed block still has both particle species. -/
theorem Core.reflect (q : Core u) : Core (sigma u) := by
  obtain ⟨c,l,r⟩ := q
  unfold Core
  rw [← List.count_eq_zero,← List.count_pos_iff,← List.count_pos_iff,
    count_sigma_o,count_sigma_L,count_sigma_R]
  exact ⟨List.count_eq_zero.mpr c,List.count_pos_iff.mpr r,List.count_pos_iff.mpr l⟩

/-- A sweep uses at most 2bN slides and 3bN flips in a word of
length at most N with at most b vacancies. -/
theorem bounded (h0 : 0 ∉ K) (core : Core u) (free : first b ≠ some R)
    (good : Admissible K (a ++ u ++ b))
    (sz : (a ++ u ++ b).length ≤ N) (vac : (a ++ u ++ b).count o ≤ B) :
    ∃ v, Core v ∧ Route K (a ++ u ++ b) (v ++ copies o (a.count o) ++ b)
      (2*(B*N)) (3*(B*N)) := by
  simp only [List.count_append] at vac
  have z : a.count o ≤ B := by omega
  obtain ⟨v,h,d⟩ := sweep h0 core free good sz z
  have le := List.count_le_length (a := L) (l := a)
  simp only [List.length_append] at sz
  refine ⟨v,h,d.weaken ?_ ?_⟩
  · rw [two_mul,Nat.mul_comm (a.count L)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ z)
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)

/-- Reflect after the first sweep. The second one leaves only packed
particles followed by every vacancy, in the orientation of the input. -/
theorem both (h0 : 0 ∉ K) (core : Core u) (free : first b ≠ some R)
    (good : Admissible K (a ++ u ++ b))
    (sz : (a ++ u ++ b).length ≤ N) (vac : (a ++ u ++ b).count o ≤ B) :
    ∃ v, Core v ∧ Route K (sigma (a ++ u ++ b)) (v ++ copies o ((a ++ u ++ b).count o))
      (4*(B*N)) (6*(B*N)) := by
  obtain ⟨w,c,d⟩ := bounded h0 core free good sz vac
  let p := sigma b ++ copies o (a.count o)
  have m : Route K (sigma (a ++ u ++ b)) (p ++ sigma w ++ []) (2*(B*N)) (3*(B*N)) := by
    simpa only [p,copies,sigma_append,sigma_replicate_o,List.append_assoc,List.append_nil]
      using d.mirror
  have s := (m.good (admissible_sigma.mpr good))
  have len : (p ++ sigma w ++ []).length ≤ N := by
    rw [← m.perm.length_eq]
    simpa only [sigma,List.length_reverse,List.length_map] using sz
  have z := m.perm.count_eq o
  rw [count_sigma_o] at z
  obtain ⟨v,t,q⟩ := bounded h0 c.reflect (b := []) (by simp) s len (z ▸ vac)
  have e : p.count o = (a ++ u ++ b).count o := by
    simpa [List.count_eq_zero.mpr c.reflect.1] using z.symm
  rw [List.append_nil (v ++ _),e] at q
  exact ⟨v,t,(m.join q).weaken (by omega) (by omega)⟩

/-- A single preparation of the left cut at an LR contact lets the two
sweeps run. No initial quadratic sort of the packed runs is needed. -/
theorem from_contact (h0 : 0 ∉ K) (good : Admissible K w) (seed : Contact w)
    (sz : w.length ≤ N) (vac : w.count o ≤ B) :
    ∃ v, Core v ∧ Route K w (v ++ copies o (w.count o)) (5*(B*N)) (6*(B*N)) := by
  obtain ⟨a,b,rfl⟩ := seed
  have eq : a ++ L :: R :: b = block a 1 1 b := by simp [block,copies]
  rw [eq] at good sz vac ⊢
  obtain ⟨x,k,hk,hx,d⟩ := prepare_left good
  let t := copies L 1 ++ copies R k
  have c : Core t := by simp [Core,t,copies,List.mem_replicate,hk.ne']
  have free : first (sigma x) ≠ some R := by
    rw [first_sigma]
    cases h : last x with
    | none => simp
    | some y => cases y <;> simp_all
  have e : sigma b ++ t ++ sigma x = sigma (block x k 1 b) := by
    rw [sigma_block]
    simp [t,block]
  have nz : (sigma b ++ t ++ sigma x).count o = (block a 1 1 b).count o := by
    rw [e,count_sigma_o,← d.perm.count_eq]
  have len : (sigma b ++ t ++ sigma x).length ≤ N := by
    rw [e]
    simpa [sigma] using (d.perm.length_eq ▸ sz : (block x k 1 b).length ≤ N)
  have m : Admissible K (sigma b ++ t ++ sigma x) := by rw [e]; exact admissible_sigma.mpr (d.good good)
  obtain ⟨v,h,r⟩ := both h0 c free m len (nz.symm ▸ vac)
  rw [nz,e,sigma_sigma] at r
  have bound : a.count L * a.count o ≤ B*N := by
    rw [Nat.mul_comm]
    simp only [block,List.length_append,List.count_append] at sz vac
    have j := List.count_le_length (a := L) (l := a)
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨v,h,(d.join r).weaken (by omega) (by omega)⟩

/-- From any mixed main word, reach a packed skeleton followed by
all vacancies. The estimate holds for every K that permits contact. -/
theorem access (h0 : 0 ∉ K) (hw : Main K w) (mix : Mixed w) :
    ∃ v, Core v ∧ Route K w (v ++ copies o (w.count o))
      (2*w.count o + 5*(w.count o*w.length)) (1 + 6*(w.count o*w.length)) := by
  obtain ⟨u,seed,p⟩ := seed_route h0 hw mix
  obtain ⟨v,c,d⟩ := from_contact h0 (p.good hw.1) seed
    p.perm.length_eq.symm.le (p.perm.count_eq o).symm.le
  rw [← p.perm.count_eq] at d
  exact ⟨v,c,p.join d⟩

end Few
