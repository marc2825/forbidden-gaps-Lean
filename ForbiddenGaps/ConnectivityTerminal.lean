import ForbiddenGaps.ConnectivityShape

/-!
# Paper I, Lemma 3.3 with the exact indices and separator gaps
-/
namespace PaperI
open Words Words.Letter Gaps Slides Reduction Classification Counting
variable {K : Set ℕ} {w : Word} {a b c f l i : ℕ}

/-- The terminal middle has the same alternating particle pattern as
a jam, even when some of its tight gaps are zero. -/
theorem terminal_pattern
    (start : IsTight K w f) (last : IsTight K w l) (order : f ≤ l)
    (left : ∀ i, 1 ≤ i → i ≤ f → bits w i = true)
    (right : ∀ i, l < i → i ≤ (skeleton w).length → bits w i = false)
    (mid : ∀ i, f ≤ i → i ≤ l →
      (IsTight K w i ∧ (i-f)%2 = 0) ∨
      (Terminal.Descent (bits w) (skeleton w).length i ∧ 0 < gz w i ∧ (i-f)%2 = 1)) :
    Pattern w f l ∧ (l-f)%2 = 0 ∧
    (∀ i, IsTight K w i ↔ IsBond w i) ∧
    (∀ i, f ≤ i → i < l → (i-f)%2 = 1 → 0 < gz w i) := by
  have pos := (bond_iff.mpr start.1).1
  have pat : Pattern w f l := by
    refine ⟨order,(bond_iff.mpr last.1).2.1,?_⟩
    intro j hj le
    by_cases x : j ≤ f
    · simp [x,left j hj x]
    by_cases y : j ≤ l
    · rcases mid j (by omega) y with ⟨t,r⟩|⟨d,_,r⟩
      · simp [(bond_iff.mpr t.1).2.2.1,y,r]
      · simp [d.2.2.1,x,r]
    · simp [right j (by omega) le,x,y]
  refine ⟨pat,((pattern_bonds pat pos).mp last.1).2.2,fun i => ⟨And.left,?_⟩,?_⟩
  · intro e
    obtain ⟨lo,hi,t⟩ := (pattern_bonds pat pos).mp e
    rcases mid i lo hi with ⟨h,_⟩|⟨_,_,k⟩
    · exact h
    · omega
  · intro i lo hi odd
    rcases mid i lo hi.le with ⟨_,k⟩|⟨_,h,_⟩
    · omega
    · exact h

/-- The two alternatives of Lemma 3.3 on actual words. In the second
alternative the first and last indices are p+1 and p+2h−1. Every LR
bond is tight and every internal RL separator has positive gap. -/
theorem lemma_3_3 (con : Content a b c w) (fin : Final K w) :
    ((∀ i, ¬ IsTight K w i) ∧
      skeleton w = List.replicate a L ++ List.replicate c R) ∨
    ∃ p q h : ℕ, 1 ≤ h ∧ a = p+h ∧ c = q+h ∧
      skeleton w = List.replicate p L ++ pairs h ++ List.replicate q R ∧
      (∀ i, IsTight K w i ↔ IsBond w i) ∧
      (∀ i, IsBond w i ↔ ∃ k, 1 ≤ k ∧ k ≤ h ∧ i = p+2*k-1) ∧
      (∀ k, 1 ≤ k → k < h → 0 < gz w (p+2*k)) := by
  rcases Reduction.shape fin with ⟨none,sorted⟩|⟨f,l,x,y,ord,_,left,right,mid⟩
  · exact .inl ⟨none,no_tight con fin sorted⟩
  obtain ⟨pat,even,bonds,sep⟩ := terminal_pattern x y ord left right mid
  have pos := (bond_iff.mpr x.1).1
  have len := con.size
  have bound := pat.2.1
  have total := pattern_count pat
  rw [con.1] at total
  let p := f-1
  let q := a+c-l-1
  let h := (l-f)/2+1
  refine .inr ⟨p,q,h,by omega,by omega,by omega,?_,bonds,?_,?_⟩
  · apply read_runs (by omega)
    intro j hj
    exact (pat.2.2 (j+1) (by omega) hj).trans (by omega)
  · intro i
    rw [pattern_bonds pat pos]
    constructor
    · rintro ⟨lo,hi,r⟩
      exact ⟨(i-f)/2+1,by omega,by omega,by omega⟩
    · rintro ⟨k,lo,hi,rfl⟩
      exact ⟨by omega,by omega,by omega⟩
  · intro k lo hi
    exact sep _ (by omega) (by omega) (by omega)

end PaperI
