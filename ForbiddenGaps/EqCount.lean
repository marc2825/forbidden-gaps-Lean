import ForbiddenGaps.EqMasks

/-!
# Counting actual binary components

Explicit labels are in bijection with the components. The label length
n is m-1 in the paper, and q is the total number of vacant sites.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- A component label omits the two constant outer bits. -/
def Label (k : Nat) (W : Text) (bits : List Bool) :=
  mask k (code W) = false :: (bits ++ [false])

/-- A true bit requires at least k+1 vacancies. -/
theorem mask_cost (k : Nat) (l : Row) : (mask k l).count true * (k+1) ≤ load l := by
  induction l with
  | nil => simp [mask,load]
  | cons a l ih =>
    change (high k a :: mask k l).count true * (k+1) ≤ a.z + load l
    cases t : high k a with
    | false => simp; omega
    | true =>
      simp [high] at t
      rw [List.count_cons_self,Nat.succ_mul]
      omega

/-- Each actual word has a label satisfying the budget and length bounds. -/
theorem label_exists (g : Counts (n+1) q 0 W) (k : Nat) :
    ∃ bits ∈ choices n (min n (q/(k+1))), Label k W bits := by
  obtain ⟨f,z,_⟩ := counts_iff.mp g
  obtain ⟨a,l,b,eq,ha,hb,h⟩ := bookends f
  have len : l.length = n := by simpa [flags] using congrArg List.length h
  have cost := mask_cost k l
  rw [eq,load,load_cat] at z
  refine ⟨mask k l,(choices_iff _ _ _).mpr ⟨by simp [mask,len],?_⟩,?_⟩
  · refine Nat.le_min.mpr ⟨?_,?_⟩
    · have := List.count_le_length (a := true) (l := mask k l)
      simpa [mask,len] using this
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · simp [Label,eq,mask,outer_low ha,outer_low hb]

/-- Use the minimum load for each chosen band. -/
def minimal (k : Nat) (bits : List Bool) : Row :=
  bits.map (fun t => inn (if t then k+1 else 0) 0)

/-- Exact cost, legality and encoding of the minimal interior row. -/
theorem minimal_spec (h : 2 ≤ k) (bits : List Bool) :
    flags (minimal k bits) = List.replicate bits.length false ∧
    marks (minimal k bits) = 0 ∧ load (minimal k bits) = bits.count true * (k+1) ∧
    Good (exceptAt k) (minimal k bits) ∧ mask k (minimal k bits) = bits := by
  induction bits with
  | nil => simp [minimal,flags,marks,load,mask]
  | cons t bits ih =>
    obtain ⟨f,x,z,g,m⟩ := ih
    have eq : minimal k (t :: bits) = inn (if t then k+1 else 0) 0 :: minimal k bits := rfl
    rw [eq,List.length_cons,List.replicate_succ]
    refine ⟨congrArg (List.cons false) f,by simp [marks,inn,x],?_,
      good_cons.mpr ⟨.inr ?_,g⟩,?_⟩
    · cases t <;> simp [load,inn,z,Nat.succ_mul] <;> omega
    · cases t <;> simp [exceptAt,inn] <;> omega
    · change high k _ :: mask k (minimal k bits) = _
      cases t <;> simp [high,inn,m]

/-- Insert excess vacancies in the first bin and render the row. -/
theorem label_realize (h : 2 ≤ k) {bits : List Bool}
    (y : bits ∈ choices n (min n (q/(k+1)))) :
    ∃ W, Vertex (exceptAt k) (n+1) q 0 W ∧ Label k W bits := by
  obtain ⟨len,t⟩ := (choices_iff _ _ _).mp y
  have c : bits.count true * (k+1) ≤ q :=
    (Nat.le_div_iff_mul_le (by omega)).mp (Nat.le_trans t (Nat.min_le_right _ _))
  obtain ⟨f,x,z,g,m⟩ := minimal_spec h bits
  let a := out (q-load (minimal k bits)) 0
  let w := a :: (minimal k bits ++ [out 0 0])
  have cnt : Content (n+1) q 0 w := by
    refine ⟨?_,?_,?_⟩
    · change true :: (minimal k bits ++ [out 0 0]).map Bin.side = _
      rw [List.map_append]
      unfold flags at f
      rw [f,len]
      rfl
    · simp [w,a,out,load,z]; omega
    · simp [w,a,out,marks,x]
  have gw : Good (exceptAt k) w := by simp [w,a,g]
  refine ⟨render w,realize cnt gw,?_⟩
  rw [Label,decode cnt.1]
  unfold mask at m ⊢
  simp [w,List.map_append,m,a,high,out]

/-- A duplicate-free complete enumeration of components. Each vertex
has a listed label, each listed label occurs, and equality of labels
is exactly reachability. -/
def ComponentCount (k n q N : Nat) :=
  ∃ ls : List (List Bool), ls.Nodup ∧ ls.length = N ∧
    (∀ W, Vertex (exceptAt k) (n+1) q 0 W → ∃ l ∈ ls, Label k W l) ∧
    (∀ l ∈ ls, ∃ W, Vertex (exceptAt k) (n+1) q 0 W ∧ Label k W l) ∧
    ∀ U V l r, Vertex (exceptAt k) (n+1) q 0 U → Vertex (exceptAt k) (n+1) q 0 V →
      Label k U l → Label k V r → (Reach (exceptAt k) U V ↔ l = r)

/-- Proposition 6.2, the exact truncated binomial sum for m = n+1 particles. -/
theorem binary_count (h : 2 ≤ k) (n q : Nat) :
    ComponentCount k n q (((List.range (min n (q/(k+1)) + 1)).map (choose n)).sum) := by
  rw [← partial_sum_range]
  refine ⟨_,choices_nodup _ _,choices_length _ _,fun _ g => label_exists g.1 k,
    fun _ t => label_realize h t,?_⟩
  intro U V l r g t a b
  rw [mask_iff h g t,a,b]
  simp

/-- If q is large enough to select every bond, all 2^n components occur. -/
theorem binary_full (h : 2 ≤ k) (large : n*(k+1) ≤ q) : ComponentCount k n q (2^n) := by
  have t := binary_count h n q
  have y : n ≤ q/(k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr large
  rw [← partial_sum_range,Nat.min_eq_left y,full_sum n n (Nat.le_refl _)] at t
  exact t

end EqualEnds
