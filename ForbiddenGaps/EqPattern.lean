import ForbiddenGaps.EqSplit

/-!
# Attaining the trapping threshold

The alternating construction works with arbitrary excess vacancies and
arbitrarily many unused interior positions.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Alternating walls and occupied bins followed by a prescribed suffix. -/
def bars (i k : Nat) : Nat → Row → Row
  | 0, r => inn i 0 :: r
  | n+1, r => inn i 0 :: inn k 1 :: bars i k n r

/-- All new bins are internal. -/
theorem bars_flags (i k e : Nat) (r : Row) :
    flags (bars i k e r) = List.replicate (2*e+1) false ++ flags r := by
  induction e with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,List.replicate_succ,List.replicate_succ]
    exact congrArg (fun w => false :: false :: w) ih

/-- The construction uses exactly the threshold load and marker count. -/
theorem bars_cost (i k e : Nat) (r : Row) :
    load (bars i k e r) = (e+1)*i+e*k+load r ∧ marks (bars i k e r) = e+marks r := by
  induction e with
  | zero => simp [bars,load,marks,inn]
  | succ n ih =>
    simp only [bars,load,marks,inn,ih.1,ih.2]
    rw [Nat.succ_mul (n+1),Nat.succ_mul n k]
    omega

/-- The alternating chain stays trapped between any two trapped subrows. -/
theorem bars_trapped (hi : Iso A i) (hk : ¬ A k) (e : Nat)
    (hl : Trapped A l) (hr : Trapped A r) : Trapped A (l ++ bars i k e r) := by
  have okW : ok A (inn i 0) := .inr hi.1
  induction e generalizing l with
  | zero => exact lockJoin hl hr okW rfl hi.rigid
  | succ n ih => exact lockJoin hl (ih (lockedOne hk)) okW rfl hi.rigid

/-- Empty internal bins followed by the last outer bin. -/
def spare (n : Nat) := List.replicate n (inn 0 0) ++ [out 0 0]

/-- The unused suffix is legal and has zero cost. -/
theorem spare_stats (zero : A 0) (n : Nat) :
    Trapped A (spare n) ∧ load (spare n) = 0 ∧ marks (spare n) = 0 := by
  induction n with
  | zero => exact ⟨noMarkers (by simp [spare]) rfl,rfl,rfl⟩
  | succ n ih =>
    have eq : spare (n+1) = inn 0 0 :: spare n := by simp [spare,List.replicate_succ]
    rw [eq]
    have g : Good A (inn 0 0 :: spare n) := good_cons.mpr ⟨.inr zero,ih.1.1⟩
    have z : marks (inn 0 0 :: spare n) = 0 := by simp [marks,inn,ih.2.2]
    exact ⟨noMarkers g z,by simp [load,inn,ih.2.1],z⟩

/-- Build an actual trapped row for every feasible content. -/
theorem Budget.realize (h : Budget A p q e) (zero : A 0) :
    ∃ w, Content p q e w ∧ Trapped A w := by
  obtain ⟨pbig,i,k,hi,hk,qbig⟩ := h
  let n := p-(2*e+2)
  let m := q-((e+1)*i+e*k)
  have pp : p = (2*e+1+n)+1 := by unfold n; omega
  obtain ⟨t,z,x⟩ := spare_stats zero n
  have start : Trapped A [out m 0] := noMarkers (by simp) rfl
  refine ⟨out m 0 :: bars i k e (spare n),⟨?_,?_,?_⟩,bars_trapped hi hk e start t⟩
  · change true :: flags (bars i k e (spare n)) = shape p
    rw [pp,shape,bars_flags]
    simp [flags,spare,inn,out,← List.append_assoc,List.replicate_append_replicate]
  · rw [load,(bars_cost i k e (spare n)).1,z]
    change m + _ = q
    unfold m
    omega
  · simp [marks,out,(bars_cost i k e (spare n)).2,x]

/-- Paper I, Lemma 6.5 in the bin graph, in both directions. -/
theorem trapped_iff (zero : A 0) (pos : 0 < e) :
    (∃ w, Content p q e w ∧ Trapped A w) ↔ Budget A p q e := by
  constructor
  · rintro ⟨w,g,h⟩
    exact h.budget g zero pos
  · exact fun h => h.realize zero

/-- With just two walls and singleton end rows, every slide path fixes the
whole row. This is the bin component in Proposition 6.3(c). -/
theorem two_walls (hi : Iso A i) (hj : Iso A j) (s : Slides A [a,inn i 0,b,inn j 0,c] v) :
    v = [a,inn i 0,b,inn j 0,c] := by
  obtain ⟨x,y,rfl,f,t⟩ := s.splitAtWall (l := [a]) (r := [b,inn j 0,c]) rfl hi.rigid
  obtain ⟨z,w,rfl,g,h⟩ := t.splitAtWall (l := [b]) (r := [c]) rfl hj.rigid
  rw [f.singleton,g.singleton,h.singleton]
  rfl

end EqualEnds
