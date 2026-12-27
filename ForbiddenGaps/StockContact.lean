import ForbiddenGaps.SeedAccess

/-!
# Reserving a single terminal LR and retaining a contact, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- One invocation of Lemma A.3 followed by one swap. -/
def pick (p : ℕ) := 864*p+13753

/-- The pair LR itself is admissible with a free cut on its left. -/
theorem pair_free (h0 : 0 ∉ K) : Pile.Right K [L,R] :=
  after_L ((Flip.admissible_LR [] []).mpr ⟨admissible_nil,h0,admissible_nil⟩)

/-- Two adjacent contacts leave a contact in the residual word. -/
theorem pair_step (rules : Rules K p) (g : Admissible K ([L,L,R,R] ++ v)) :
    Main K ([L,R] ++ v) ∧ Budget K ([L,L,R,R] ++ v) ([L,R] ++ ([L,R] ++ v)) 1 := by
  have gv : Admissible K v := suffix_good g
  have e : Admissible K ([L,R] ++ v) :=
    (Flip.admissible_LR [] v).mpr ⟨admissible_nil,rules.zero,gv⟩
  have h : Admissible K ([L,R] ++ ([L,R] ++ v)) :=
    (Flip.admissible_LR [] _).mpr ⟨admissible_nil,rules.zero,e⟩
  exact ⟨contact_main rules.zero e ⟨[],v,rfl⟩,
    (edge (Flip.edge_RL_LR (u := [L]) (v := R :: v) rules.zero h)).symm⟩

/-- Form two initial contacts at once. Keeping the second one in
view eliminates the need for extra particles in the last extraction. -/
theorem take_pair (rules : Rules K p) (g : Main K u) (hl : 2 ≤ u.count L)
    (hr : 2 ≤ u.count R) :
    ∃ v, Main K ([L,R] ++ v) ∧ Budget K u ([L,R] ++ ([L,R] ++ v)) (pick p*u.length) := by
  obtain ⟨v,d⟩ := Seed.lemma_A_3 rules.zero rules.middle rules.high g hl hr
  obtain ⟨m,f⟩ := pair_step rules (d.good g.1)
  refine ⟨v,m,(d.join f).weaken ?_⟩
  have len := List.count_le_length (a := L) (l := u)
  rw [show pick p = (864*p+13752)+1 by unfold pick; omega,Nat.add_mul (864*p+13752) 1 u.length,Nat.one_mul]
  omega

/-- Reflection makes two terminal contacts. After removing only
the last one the remainder is still main. -/
theorem take_last (rules : Rules K p) (g : Main K u) (hl : 2 ≤ u.count L)
    (hr : 2 ≤ u.count R) :
    ∃ v, Main K (v ++ [L,R]) ∧ Budget K u ((v ++ [L,R]) ++ [L,R]) (pick p*u.length) := by
  obtain ⟨v,h,d⟩ := take_pair rules (mirror_main g) (by rwa [count_sigma_L])
    (by rwa [count_sigma_R])
  have e := d.mirror
  have m := mirror_main h
  simp only [sigma_sigma,sigma_append,show sigma [L,R] = [L,R] by rfl] at e m
  exact ⟨sigma v,m,by simpa only [sigma,List.length_map,List.length_reverse] using e⟩

end Convoy
