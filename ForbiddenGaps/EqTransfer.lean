import ForbiddenGaps.EqBins

/-!
# Transfer through a row of flexible bins

An intermediate bin can receive first or lend first. No simultaneous
slack assumption is needed.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- A bin can take at least one neighboring value. -/
def Loose (A : Nat → Prop) (a : Bin) :=
  ok A a.up ∨ ∃ b, a = b.up ∧ ok A b

/-- An isolated allowed load, including the possible left endpoint zero. -/
def Iso (A : Nat → Prop) (n : Nat) := A n ∧ ¬ A (n+1) ∧ (n = 0 ∨ ¬ A (n-1))

/-- Any legal rigid bin has an isolated load. -/
theorem isolated (h : ok A a) (t : ¬ Loose A a) : Iso A a.z := by
  have no : ¬ a.openBin := fun o => t (.inl (.inl o))
  refine ⟨h.resolve_left no,fun u => t (.inl (.inr u)),?_⟩
  cases a with
  | mk s z x =>
    cases z with
    | zero => exact .inl rfl
    | succ z => exact .inr fun h => t (.inr ⟨⟨s,z,x⟩,rfl,.inr h⟩)

/-- Transfer one unit left, restoring the intermediate bins. -/
theorem transfer (ha : ok A a) (hu : ok A a.up) (hb : ok A b) (hv : ok A b.up)
    (g : Good A l) (flex : ∀ c ∈ l, Loose A c) :
    Slides A (a :: (l ++ [b.up])) (a.up :: (l ++ [b])) := by
  induction l generalizing a with
  | nil =>
    exact .edge (by simp [ha,hv]) (by simp [hu,hb]) (.water [] a b [])
  | cons c l ih =>
    obtain ⟨hc,gl⟩ := good_cons.mp g
    have fl : ∀ d ∈ l, Loose A d := fun d m => flex d (by simp [m])
    rcases flex c (by simp) with h | ⟨d,rfl,hd⟩
    · exact .join ((ih hc h gl fl).keep ha)
        (.edge (by simp [ha,h,gl,hb]) (by simp [hu,hc,gl,hb]) (.water [] a c _))
    · exact .join (.edge (by simp [ha,hc,gl,hv]) (by simp [hu,hd,gl,hv]) (.water [] a d _))
        ((ih hd hc gl fl).keep hu)

/-- Move an arbitrary number of units between unrestricted bins. -/
theorem drain (ha : a.openBin) (hb : b.openBin) (g : Good A l)
    (flex : ∀ c ∈ l, Loose A c) (i j n : Nat) :
    Slides A (a.put i :: (l ++ [b.put (j+n)])) (a.put (i+n) :: (l ++ [b.put j])) := by
  have left (k : Nat) : ok A (a.put k) := .inl ha
  have right (k : Nat) : ok A (b.put k) := .inl hb
  induction n generalizing i with
  | zero => exact .stay (by simp [left,right,g])
  | succ n ih =>
    rw [show i + (n+1) = (i+1)+n by omega]
    exact .join (transfer (left i) (left (i+1)) (right (j+n)) (right (j+n+1)) g flex)
      (ih (i+1))

/-- Send all vacancies to the left endpoint. -/
theorem emptyRight (ha : a.openBin) (hb : b.openBin) (g : Good A l)
    (flex : ∀ c ∈ l, Loose A c) :
    Slides A (a :: (l ++ [b])) (a.put (a.z+b.z) :: (l ++ [b.put 0])) := by
  simpa only [Nat.zero_add] using drain ha hb g flex a.z 0 b.z

/-- Send all vacancies to the right endpoint. -/
theorem emptyLeft (ha : a.openBin) (hb : b.openBin) (g : Good A l)
    (flex : ∀ c ∈ l, Loose A c) :
    Slides A (a :: (l ++ [b])) (a.put 0 :: (l ++ [b.put (b.z+a.z)])) := by
  simpa only [Nat.zero_add] using (drain ha hb g flex 0 b.z a.z).back

/-- Specialization to two adjacent unrestricted bins. -/
theorem pairLeft (ha : a.openBin) (hb : b.openBin) :
    Route A [a,b] [a.put (a.z+b.z),b.put 0] :=
  (emptyRight ha hb good_nil (by simp)).full

/-- The corresponding transfer to the right. -/
theorem pairRight (ha : a.openBin) (hb : b.openBin) :
    Route A [a,b] [a.put 0,b.put (b.z+a.z)] :=
  (emptyLeft ha hb good_nil (by simp)).full

end EqualEnds
