import ForbiddenGaps.PileBlock

/-!
# Moving a pile past any packed word, Paper II, Lemma A.6
-/
namespace Pile
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep

/-- Split off the first ascending block, stopping at the first descent
or at the right end. A terminal all-L block is the other possibility. -/
theorem split (c : o ∉ u) : (∃ k, u = copies L k) ∨
    ∃ i j t, u = copies L i ++ copies R (j+1) ++ t ∧ first t ≠ some R := by
  induction u with
  | nil => exact .inl ⟨0,rfl⟩
  | cons x u ih =>
    obtain ⟨hx,hu⟩ := show o ≠ x ∧ o ∉ u by simpa using c
    cases x with
    | o => exact (hx rfl).elim
    | L =>
      rcases ih hu with ⟨k,rfl⟩|⟨i,j,t,rfl,h⟩
      · exact .inl ⟨k+1,List.replicate_succ.symm⟩
      exact .inr ⟨i+1,j,t,by simp [copies,List.replicate_succ],h⟩
    | R =>
      right
      by_cases h : first u = some R
      · rcases ih hu with ⟨k,rfl⟩|⟨i,j,t,rfl,d⟩
        · cases k <;> simp [copies,List.replicate_succ] at h
        cases i with
        | zero => exact ⟨0,j+1,t,by simp [copies,List.replicate_succ],d⟩
        | succ i => simp [copies,List.replicate_succ] at h
      exact ⟨0,0,u,rfl,h⟩

/-- The pile crosses one initial block ending in R. An initial run
of R alone needs no flips. -/
theorem block_route (h0 : 0 ∉ K) (x : Left K a) (y : Right K b) (i j n : ℕ) :
    Route K (a ++ copies L i ++ copies R (j+1) ++ copies o n ++ b)
      (a ++ copies o n ++ copies L i ++ copies R (j+1) ++ b)
      ((i+(j+1))*n) (2*(i+(j+1))) := by
  cases i with
  | zero =>
    have r := (travel x.1 y.1 x.2 y.2 0 (j+1) n).symm
    simp only [show copies L 0 = [] from rfl,List.append_nil] at r ⊢
    exact r.weaken le_rfl (Nat.zero_le _)
  | succ i => exact (mixed h0 x y i j n).weaken le_rfl (by omega)

/-- Induction across descents. The cuts remain free as the vacancies
move between successive blocks. -/
theorem route {a u : Word} (h0 : 0 ∉ K) (x : Left K a) (y : Right K b) (c : o ∉ u) (n : ℕ) :
    Route K (a ++ u ++ copies o n ++ b) (a ++ copies o n ++ u ++ b)
      (u.length*n) (2*u.length) := by
  rcases split c with ⟨k,rfl⟩|⟨i,j,t,eq,d⟩
  · have r := (travel x.1 y.1 x.2 y.2 k 0 n).symm
    simp only [show copies R 0 = [] from rfl,List.append_nil,copies,List.length_replicate] at r ⊢
    exact r.weaken le_rfl (Nat.zero_le _)
  rw [eq] at c ⊢
  have ct : o ∉ t := fun m => c (List.mem_append_right _ m)
  have xx : Left K (a ++ copies L i ++ copies R (j+1)) := by
    have m := x.seal h0 (u := copies L i ++ copies R j) (by simp [copies])
    rw [show copies R (j+1) = copies R j ++ [R] from List.replicate_succ']
    simpa only [List.append_assoc] using m
  have yy : Right K (t ++ b) := by
    refine ⟨y.add h0 ct,?_⟩
    rw [first_append]
    cases f : first t with
    | none => exact y.2
    | some z => simpa [f] using d
  have r := route h0 xx y ct n
  have s := block_route h0 x yy i j n
  simp only [List.append_assoc] at r s ⊢
  apply (r.join s).weaken
  · simp only [List.length_append,copies,List.length_replicate,← Nat.add_assoc,
      Nat.add_mul]
    omega
  · simp only [List.length_append,copies,List.length_replicate]
    omega
termination_by u.length
decreasing_by rw [eq]; simp [copies]; omega

/-- Paper II, Lemma A.6. Both directions use precisely ts slides and
at most 2s flips, also when the word or the pile is empty. -/
theorem lemma_A_6 (h0 : 0 ∉ K) (ha : Admissible K a) (hb : Admissible K b)
    (ca : last a ≠ some L) (cb : first b ≠ some R) (c : o ∉ u) (n : ℕ) :
    ∃ f ≤ 2*u.length, Counted K (a ++ u ++ copies o n ++ b)
      (a ++ copies o n ++ u ++ b) (u.length*n) f ∧
      Counted K (a ++ copies o n ++ u ++ b) (a ++ u ++ copies o n ++ b) (u.length*n) f := by
  obtain ⟨f,le,p⟩ := exact_slides c (route h0 ⟨ha,ca⟩ ⟨hb,cb⟩ c n)
  have rev {v w : Word} {i j : ℕ} (q : Counted K v w i j) : Counted K w v i j := by
    induction q with
    | nil => exact .nil _
    | slide z => exact .slide ⟨z.2.1,z.1,z.2.2.symm⟩
    | flip z h => exact .flip z.symm h.symm
    | join _ _ a b => simpa only [Nat.add_comm] using b.join a
  exact ⟨f,le,p,rev p⟩

end Pile
