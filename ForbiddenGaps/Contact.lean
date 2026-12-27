import ForbiddenGaps.Grow

/-!
# A contact suffices for membership in the main component

Grow a packed block and collect all exterior vacancies on the left. This is
an alternative to the terminal-word case split in Paper I, Lemma 3.4. It
uses the packing idea of Paper II, Section 3 without its metric bounds.
-/
namespace Packing
open Words Words.Letter

variable {K : Set ℕ} {a b u v w : Word} {k q : ℕ}

/-- The standard word m₀ of the content of w. -/
def normal (w : Word) := copies o (w.count o) ++ copies L (w.count L) ++ copies R (w.count R)

/-- The target depends only on letter counts. -/
theorem normal_eq (p : u.Perm v) : normal u = normal v := by
  unfold normal
  rw [p.count_eq L,p.count_eq R,p.count_eq o]

/-- The standard word really has the prescribed multiset of letters. -/
theorem normal_perm (w : Word) : w.Perm (normal w) := by
  apply List.perm_iff_count.mpr
  intro x
  cases x <;> simp [normal,copies,List.count_replicate]

/-- A string of vacancies is always admissible. -/
theorem vacancies (t : ℕ) (K : Set ℕ) : Admissible K (copies o t) :=
  admissible_of_L_not_mem (by simp [copies])

/-- The standard word is admissible when zero is allowed. -/
theorem normal_good (h0 : 0 ∉ K) (w : Word) : Admissible K (normal w) := by
  rw [normal,List.append_assoc]
  have n : o ∉ copies L (w.count L) ++ copies R (w.count R) := by simp [copies]
  exact (admissible_append _ _).mpr ⟨vacancies _ _,
    (admissible_of_o_not_mem n).mpr (fun e => absurd e h0),
    fun e => absurd e (by
      have f := last_pad [] (w.count o)
      simp only [List.nil_append,last_nil] at f
      rw [f]; decide)⟩

/-- When at least one species is absent, all permutations are legal. -/
theorem binary (K : Set ℕ) (h : L ∉ w ∨ R ∉ w) : Path K w (normal w) := by
  have all : ∀ x, w.Perm x → Admissible K ([] ++ x ++ []) := by
    intro x p
    simp only [List.nil_append,List.append_nil]
    rcases h with hl|hr
    · exact admissible_of_L_not_mem (fun e => hl (p.mem_iff.mpr e))
    · exact admissible_of_R_not_mem (fun e => hr (p.mem_iff.mpr e))
  simpa using reorder (normal_perm w) all

/-- If all particles are already packed, collect both exterior vacancy
strings on the left and sort. -/
theorem finish (h0 : 0 ∉ K) (r s k q : ℕ) :
    Path K (block (copies o r) k q (copies o s)) (normal (block (copies o r) k q (copies o s))) := by
  have ca : last (copies o r) ≠ some L := by
    simpa using (show last ([] ++ copies o r) ≠ some L by rw [last_pad]; decide)
  have cb : first (copies o s) ≠ some R := by
    simpa using (show first (copies o s ++ []) ≠ some R by rw [first_pad]; decide)
  have p := packed h0 (vacancies r K) (vacancies s K) ca cb
    (u := copies L k ++ copies R q) (by simp [copies]) List.perm_append_comm
  have z := (translate (vacancies r K) (b := []) admissible_nil ca (by decide) k q s).symm
  have e : last (copies o r ++ copies o s) ≠ some L := by rw [last_pad]; exact ca
  have t := packed h0 ((admissible_append _ _).mpr
    ⟨vacancies r K,vacancies s K,fun h => absurd h ca⟩) (b := []) admissible_nil e (by decide)
    (u := copies R q ++ copies L k) (by simp [copies]) List.perm_append_comm
  have eq : normal (block (copies o r) k q (copies o s)) =
      copies o r ++ copies o s ++ copies L k ++ copies R q := by
    simp [normal,block,copies,List.count_replicate]
  rw [eq]
  simp only [block,List.append_assoc,List.append_nil] at p z t ⊢
  exact p.trans (z.trans t)

/-- Induction on exterior length packs all particles and reaches m₀. -/
theorem pack (h0 : 0 ∉ K) (hk : 0 < k) (hq : 0 < q)
    (h : Admissible K (block a k q b)) :
    Path K (block a k q b) (normal (block a k q b)) := by
  generalize hn : a.length + b.length = n
  induction n using Nat.strong_induction_on generalizing a b k q with
  | h n ih =>
    by_cases e : last a ≠ none ∨ first b ≠ none
    · obtain ⟨c,d,i,j,hi,hj,le,p⟩ := grow h0 hk hq h e
      rw [normal_eq p.perm]
      exact p.trans (ih _ (le.trans_eq hn) hi hj (p.prop h) rfl)
    · push_neg at e
      have ea := List.eq_replicate_of_mem (first_eq_none_iff.mp (last_eq_none_iff.mp e.1))
      have eb := List.eq_replicate_of_mem (first_eq_none_iff.mp e.2)
      rw [ea,eb]
      exact finish h0 _ _ _ _

/-- A contact means two consecutive letters LR with no intervening vacancy. -/
def Contact (w : Word) := ∃ a b, w = a ++ L :: R :: b

/-- Any contact seeds a mixed packed block and hence reaches m₀. -/
theorem from_contact (h0 : 0 ∉ K) (hw : Admissible K w) (c : Contact w) :
    Path K w (normal w) := by
  obtain ⟨a,b,rfl⟩ := c
  have e : a ++ L :: R :: b = block a 1 1 b := by simp [block,copies]
  rw [e] at hw ⊢
  exact pack h0 (by decide) (by decide) hw

/-- Any word that reaches a contact is in the standard component. -/
theorem via_contact (h0 : 0 ∉ K) (hw : Admissible K w) (p : Path K w v) (c : Contact v) :
    Path K w (normal w) := by
  rw [normal_eq p.perm]
  exact p.trans (from_contact h0 (p.prop hw) c)

end Packing
