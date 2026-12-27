import ForbiddenGaps.EqBinary

/-!
# The two bands for a single forbidden load

A forbidden value r at least two leaves every legal bin flexible.
The upper-band mask therefore determines the entire binary component.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- All loads other than r are permitted. -/
def exceptAt (r n : Nat) := n ≠ r
/-- True precisely for an inner bin using the upper band. -/
def high (k : Nat) (a : Bin) := !a.side && decide (k < a.z)
/-- Band choices including constant false values at the ends. -/
def mask (k : Nat) (u : Row) := u.map (high k)

/-- When the unique forbidden load is at least two, every legal bin is
flexible. This includes zero, both outer positions and any marked bins. -/
theorem noRigid (h : 2 ≤ k) (g : ok (exceptAt k) a) : Loose (exceptAt k) a := by
  by_cases t : a.z+1 = k
  · have p : 0 < a.z := by omega
    refine .inr ⟨a.put (a.z-1),?_,.inr ?_⟩
    · cases a
      simp [put,up] at *
      omega
    · change a.z-1 ≠ k
      omega
  · exact .inl (.inr t)

/-- The flag of an unrestricted outer bin never contributes to the mask. -/
theorem outer_low (ha : a.side = true) (k : Nat) : high k a = false := by
  simp [high,ha]

/-- An unmarked inner bin cannot cross the forbidden load within a band. -/
theorem Band.high_eq (h : Band (exceptAt k) a b) (x : a.x = 0) :
    high k a = high k b := by
  by_cases s : a.side = true
  · rw [outer_low s,outer_low (h.1.symm.trans s)]
  have y : ¬ (min a.z b.z ≤ k ∧ k ≤ max a.z b.z) := by
    rintro ⟨l,r⟩
    have g := h.2.2 k l r
    simp [ok,openBin,put,exceptAt,x,s] at g
  have e : k < a.z ↔ k < b.z := by omega
  simp [high,h.1,e]

/-- Conversely, equal flags and equal mask bits suffice for band
agreement on unmarked legal bins. -/
theorem band_of_bit (g : ok (exceptAt k) a) (t : ok (exceptAt k) b)
    (s : a.side = b.side) (x : a.x = 0) (y : b.x = 0) (e : high k a = high k b) :
    Band (exceptAt k) a b := by
  refine ⟨s,x.trans y.symm,fun n l r => ?_⟩
  by_cases o : a.side = true
  · exact .inl (.inl o)
  have f := Bool.eq_false_iff.mpr o
  have j := s.symm.trans f
  simp [ok,openBin,f,j,x,y,exceptAt] at g t
  simp [high,f,j] at e
  right
  change n ≠ k
  omega

/-- Agreement implies the same mask in the binary case. -/
theorem Agree.mask_eq {t : Int} (h : Agree (exceptAt k) t u v) (m : marks u = 0) :
    mask k u = mask k v := by
  induction u generalizing t v with
  | nil => cases v <;> simp_all [Agree]
  | cons a u ih =>
    cases v with
    | nil => simp [Agree] at h
    | cons b v =>
      rw [Agree] at h
      simp [marks] at m
      simp only [mask,List.map_cons,List.cons.injEq]
      exact ⟨h.1.high_eq m.1,ih h.2.2 m.2⟩

/-- Equal masks and total load imply agreement, using that no bin is rigid. -/
theorem agree_of_mask {t : Int} (h : 2 ≤ k) (g : Good (exceptAt k) u)
    (j : Good (exceptAt k) v) (s : flags u = flags v) (x : marks u = 0)
    (y : marks v = 0) (e : mask k u = mask k v) (z : t+load u = (load v : Int)) :
    Agree (exceptAt k) t u v := by
  induction u generalizing t v with
  | nil =>
    cases v with
    | nil => simpa [Agree,load] using z
    | cons => simp [flags] at s
  | cons a u ih =>
    cases v with
    | nil => simp [flags] at s
    | cons b v =>
      obtain ⟨ga,gu⟩ := good_cons.mp g
      obtain ⟨gb,gv⟩ := good_cons.mp j
      simp [flags,marks,mask,load] at s x y e z
      rw [Agree]
      exact ⟨band_of_bit ga gb s.1 x.1 y.1 e.1,fun n => False.elim (n (noRigid h ga)),
        ih gu gv s.2 x.2 y.2 e.2 (by omega)⟩

/-- Masks classify the components of fixed binary content. -/
theorem mask_iff {U V : Text} (h : 2 ≤ k) (g : Vertex (exceptAt k) p q 0 U)
    (t : Vertex (exceptAt k) p q 0 V) :
    Reach (exceptAt k) U V ↔ mask k (code U) = mask k (code V) := by
  obtain ⟨a,b,c⟩ := counts_iff.mp g.1
  obtain ⟨d,e,f⟩ := counts_iff.mp t.1
  rw [binary_iff g.1.2.2]
  exact ⟨fun s => s.mask_eq c,fun m => agree_of_mask h ((legal_code _).mp g.2)
    ((legal_code _).mp t.2) (a.trans d.symm) c f m (by omega)⟩

end EqualEnds
