import ForbiddenGaps.ThreeAccess

/-!
# Reduction to three allowed lengths

Paper II, Proposition A.5. The access and transfer bounds are uniform
in all other allowed lengths. They also apply when p is zero.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks hiding Q
open Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- Forbidden lengths for the rule with allowed set {0,p,p+1}. -/
def three (p : ℕ) : Set ℕ := {k | k ≠ 0 ∧ k ≠ p ∧ k ≠ p+1}

/-- The predicate is exactly the complement of the stated allowed set. -/
theorem three_iff (p k : ℕ) : k ∉ three p ↔ k = 0 ∨ k = p ∨ k = p+1 := by
  simp only [three,Set.mem_setOf_eq]
  omega

/-- A packed-bond representative is reached with the affine access
bound, and belongs to the main component for the smaller allowed set. -/
theorem proposition_A_5 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K) (g : Main K u) :
    ∃ v, (∀ i, Slides.IsBond v i → Slides.gz v i = 0) ∧ Main (three p) v ∧
      Budget K u v ((1200*p+19100)*u.length) := by
  obtain ⟨v,d,s⟩ := clean_access ⟨h0,hp,hs⟩ g
  exact ⟨v,Scan.packed_iff.mp d,packed_main ((three_iff p _).mpr (.inl rfl)) d,s⟩

/-- A path using only the three allowed lengths remains legal under K. -/
theorem include_three (r : Rules K p) (d : Budget (three p) u v n) : Budget K u v n := by
  have relax {w : Word} (h : Admissible (three p) w) : Admissible K w := by
    intro k m
    exact h k ⟨fun t => r.zero (t ▸ m),fun t => r.middle (t ▸ m),fun t => r.high (t ▸ m)⟩
  obtain ⟨i,t,s⟩ := d
  exact ⟨i,t,s.mono (fun _ _ e => ⟨relax e.1,relax e.2.1,e.2.2⟩)⟩

/-- Uniform additive distance estimate on every main pair at fixed rule. -/
def Linear (K : Set ℕ) (C : ℕ) :=
  ∀ u v : Word, Main K u → Main K v → u.Perm v →
    distance (edges K) u v ≤ distance Swap u v + C*u.length

/-- A pair estimate for the single rule {0,p,p+1} suffices for all
rules admitting those lengths. The two access costs are each paid twice. -/
theorem transfer_three {C : ℕ} (h : Linear (three p) C) (r : Rules K p) :
    Linear K (C + 4*(1200*p+19100)) := by
  intro u v gu gv e
  obtain ⟨a,_,ga,d⟩ := proposition_A_5 r.zero r.middle r.high gu
  obtain ⟨b,_,gb,f⟩ := proposition_A_5 r.zero r.middle r.high gv
  rw [← e.length_eq] at f
  have k := d.perm.symm.trans (e.trans f.perm)
  have middle : Budget (three p) a b (distance Swap a b + C*a.length) :=
    ⟨_,h _ _ ga gb k,(pair_exact ((three_iff p _).mpr (.inl rfl)) ga gb k).1.1⟩
  rw [← d.perm.length_eq] at middle
  have x := triangle d.perm.symm (e.trans f.perm)
  have y := triangle e f.perm
  have t := d.symm.lower
  have s := f.lower
  have z := ((d.join (include_three r middle)).join f.symm).bound
  rw [Nat.add_mul C,Nat.mul_assoc 4]
  omega

/-- The existence version of the reduction quantifies the constant
before the larger rule, so no hidden dependence on K is introduced. -/
theorem uniform_three (p : ℕ) (h : ∃ C, Linear (three p) C) :
    ∃ C, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K → Linear K C := by
  obtain ⟨C,t⟩ := h
  exact ⟨_,fun _ h0 hp hs => transfer_three t ⟨h0,hp,hs⟩⟩

end Corners
