import ForbiddenGaps.ParkingSecond

/-!
# Successive right particles, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- A contact anywhere in a word allows parking its first R.
The first case uses a right run. The second uses a small window. -/
theorem seeded (r : Rules K p) (g : Admissible K u) (s : Contact u)
    (sz : u.length ≤ N) (cnt : u.count R ≤ c) :
    ∃ v, Budget K u (R :: v) ((35*c+2*p+24)*N) := by
  rcases locate s with ⟨a,b,h,rfl⟩|⟨a,b,h,rfl,d⟩
  · obtain ⟨v,q,l,_,x⟩ := head r h g sz
    have d := x.perm.count_eq R
    have e : q ≤ c := by rw [d] at cnt; simp [copies] at cnt; omega
    obtain ⟨t,y⟩ := fewer x l
    exact ⟨t,y.weaken (Nat.mul_le_mul_right N (by omega))⟩
  exact behind r h g sz cnt d

/-- With no L present, a first R simply moves past the leading vacancies. -/
theorem first_binary (no : L ∉ u) (mem : R ∈ u) :
    ∃ v, Budget K u (R :: v) u.length := by
  obtain ⟨a,b,d,rfl⟩ := first_R mem
  have z : first a = none := by
    apply first_eq_none_iff.mpr
    intro y e
    cases y with
    | L => exact (no (List.mem_append_left _ e)).elim
    | R => exact (d e).elim
    | o => rfl
  have e := List.eq_replicate_of_mem (first_eq_none_iff.mp z)
  have h : Admissible K b := admissible_of_L_not_mem
    (fun m => no (List.mem_append_right _ (List.mem_cons_of_mem _ m)))
  have q := cost (one (a := []) (p := R) (by decide) (by decide) (by decide)
    (free_right admissible_nil h (by decide)) a.length)
  simp only [List.nil_append,add_zero] at q
  rw [e]
  exact ⟨_,q.weaken (by simp)⟩

/-- First access uses Lemma 3.1 only once. The suffix need not be main
after this step. -/
theorem first_access (r : Rules K p) (g : Main K u) (mem : R ∈ u) :
    ∃ v, Budget K u (R :: v) (rate p (u.count R)*u.length) := by
  by_cases h : L ∈ u
  · have mix : Mixed u := ⟨List.count_pos_iff.mpr h,List.count_pos_iff.mpr mem⟩
    obtain ⟨w,s,z⟩ := seed_route r.zero g mix
    obtain ⟨v,d⟩ := seeded r (z.good g.1) s z.perm.length_eq.symm.le
      (z.perm.count_eq R).symm.le
    have h1 := List.count_le_length (a := o) (l := u)
    have h2 := List.count_le_length (a := R) (l := u)
    have h3 := mix.2
    have cap : 3+(35*u.count R+2*p+24) ≤ rate p (u.count R) := by unfold rate; omega
    have e := Nat.mul_le_mul_right u.length cap
    rw [Nat.add_mul 3] at e
    exact ⟨v,((cost z).join d).weaken (by omega)⟩
  obtain ⟨v,d⟩ := first_binary (K := K) h mem
  have cap : 1 ≤ rate p (u.count R) := by unfold rate; omega
  exact ⟨v,d.weaken (by simpa using Nat.mul_le_mul_right u.length cap)⟩

/-- Keep one R available as a helper. When k further R's arrive,
leave k of the k+1 parked particles in place throughout the recursion. -/
theorem iterate (r : Rules K p) (g : Admissible K (R :: u))
    (sz : (R :: u).length ≤ N) (eq : u.count R = q) :
    ∃ v, Budget K (R :: u) (R :: (copies R q ++ v)) (q*(unitCost p*N)) := by
  induction q using Nat.strong_induction_on generalizing u with
  | h q ih =>
    by_cases pos : 0 < q
    · obtain ⟨t,k,hk,d⟩ := second r g (List.count_pos_iff.mp (by omega)) sz
      have z := d.perm.count_eq R
      have l := d.perm.length_eq
      have sum : k + t.count R = q := by simp [copies] at z; omega
      have size : (R :: t).length ≤ N := by simp [copies] at sz l ⊢; omega
      have sw (w : Word) : R :: (copies R k ++ w) = copies R k ++ R :: w := by
        have e : R :: copies R k = copies R k ++ [R] :=
          (List.replicate_succ (a := R) (n := k)).symm.trans List.replicate_succ'
        simpa using congrArg (fun x => x ++ w) e
      rw [sw] at d
      obtain ⟨v,e⟩ := ih (t.count R) (by omega) (suffix_good (d.good g)) size rfl
      have y := d.join (e.left (parked K k))
      rw [← sw,← List.append_assoc (copies R k),
        show copies R k ++ copies R (t.count R) = copies R (k+t.count R)
          from (List.replicate_add _ _ _).symm,← Nat.add_mul,sum] at y
      exact ⟨v,y⟩
    have z : q = 0 := by omega
    exact ⟨u,by simp [z,copies]; exact Budget.stay _ _⟩

/-- The first operation is charged once, all later operations once
per additional R. This gives a coefficient linear in the R count. -/
theorem total_charge (p c n : ℕ) :
    rate p (c+1)*n + c*(unitCost p*n) ≤ (6*p+95)*(c+1)*n := by
  unfold rate unitCost
  have eq : (6*p+95)*(c+1)*n = (35*(c+1)+6*p+35)*n + c*((6*p+60)*n) + 25*n := by ring
  rw [eq]
  exact Nat.le_add_right _ _

/-- Park all R's in any main word. Every unparked suffix is handled
with the last R available as a helper, even if the suffix is blocked. -/
theorem parking (r : Rules K p) (g : Main K u) :
    ∃ v, R ∉ v ∧ Budget K u (copies R (u.count R) ++ v)
      ((6*p+95)*u.count R*u.length) := by
  by_cases mem : R ∈ u
  · obtain ⟨w,d⟩ := first_access r g mem
    obtain ⟨v,e⟩ := iterate r (d.good g.1) d.perm.length_eq.symm.le rfl
    have cnt : u.count R = w.count R + 1 := by simpa using d.perm.count_eq R
    have f := e.perm.count_eq R
    have no : R ∉ v := List.count_eq_zero.mp (by simp [copies] at f; omega)
    refine ⟨v,no,?_⟩
    rw [cnt,show copies R (w.count R+1) = R :: copies R (w.count R)
      from List.replicate_succ,List.cons_append]
    rw [cnt] at d
    exact (d.join e).weaken (total_charge _ _ _)
  rw [List.count_eq_zero.mpr mem]
  exact ⟨u,mem,by simp [copies]; exact Budget.stay _ _⟩

end Park
