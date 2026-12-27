import ForbiddenGaps.TwoRightPaths

/-!
# The necessary crossing in Paper II, Proposition 5.1(c)

Until the first L acquires a low LR gap, either the first two particles
are LL or their intervening gap is above the forbidden value s+1.
The first departure from this region requires an adjacent LR after
the first L. Its distance from the first L is at most s vacancies.
-/
namespace TwoLeft
open Words Words.Letter Compartments
open TwoRight (pad pad_succ pad_last)
variable {u v : Word} {s n : ℕ} {K : Set ℕ}

/-- The zero band ends at s. Values above s+1 remain arbitrary. -/
def Cut (K : Set ℕ) (s : ℕ) := (∀ i ≤ s, i ∉ K) ∧ s+1 ∈ K

/-- The suffix starts with R after at most s vacancies. -/
def Low (s : ℕ) (w : Word) := first w = some R ∧ lead w ≤ s

/-- A word whose first particle is L with no low bond at that particle. -/
def Before (s : ℕ) : Word → Prop
  | [] => False
  | L :: t => ¬ Low s t
  | R :: _ => False
  | o :: t => Before s t

/-- The word just before the crossing has both L particles before any R
when there are exactly two L particles. -/
def Witness (s : ℕ) (w : Word) :=
  ∃ p k t, k ≤ s ∧ w = pad p (L :: pad k (L :: R :: t))

/-- A leading vacancy decreases the residual budget for a low gap by one. -/
theorem low_succ : Low (s+1) (o::u) ↔ Low s u := by simp [Low,lead]

/-- With the first L held fixed, a new low gap must be created by an LR flip.
A single slide cannot cross the forbidden layer. -/
theorem new_low (sw : Swap u v) (h : ¬ Low s u) (g : Low s v)
    (avoid : first u = some R → lead u ≠ s+1) :
    ∃ k t, k ≤ s ∧ u = pad k (L :: R :: t) ∧ v = pad k (R :: L :: t) := by
  obtain ⟨p,q,x,y,ne⟩ := sw
  induction p generalizing s with
  | nil =>
    simp only [List.nil_append] at h g avoid ⊢
    cases x <;> cases y <;> simp [Low,lead] at ne h g avoid
    · exact ⟨0,q,Nat.zero_le _,rfl,rfl⟩
    · omega
  | cons a p ih =>
    simp only [List.cons_append] at h g avoid ⊢
    cases a with
    | L => simp [Low] at g
    | R => simp [Low,lead] at h
    | o =>
      cases s with
      | zero => simp [Low,lead] at g
      | succ s =>
        rw [low_succ] at h g
        obtain ⟨k,t,hk,e,f⟩ := ih h (fun he bad => avoid he (by rw [lead,bad])) g
        exact ⟨k+1,t,by omega,by rw [pad_succ,e],by rw [pad_succ,f]⟩

/-- A swap at the very beginning cannot be the first departure. -/
theorem front_stays {x y : Letter} (cut : s+1 ∈ K) (adm : Admissible K (x::y::u))
    (h : Before s (x::y::u)) : Before s (y::x::u) := by
  cases x <;> cases y <;> simp [Before,Low,lead] at h ⊢
  · intro r
    have avoid := ((admissible_cons L _).mp adm).1 rfl r
    rw [lead] at avoid
    have := h r
    by_contra e
    exact avoid (by rw [show lead u + 1 = s+1 by omega]; exact cut)
  · intro r; have := h r; omega
  · exact h

/-- Every directed edge leaving the region has a crossing witness at its source. -/
theorem crossing (cut : s+1 ∈ K) (e : Edge (Admissible K) u v)
    (h : Before s u) (g : ¬ Before s v) :
    ∃ p k t, k ≤ s ∧ u = pad p (L :: pad k (L :: R :: t)) ∧
      v = pad p (L :: pad k (R :: L :: t)) := by
  obtain ⟨adm,adm2,p,q,x,y,ne⟩ := e
  clear adm2
  induction p with
  | nil => exact (g (front_stays cut adm h)).elim
  | cons a p ih =>
    simp only [List.cons_append] at adm h g ⊢
    cases a with
    | R => exact h.elim
    | o =>
      obtain ⟨i,k,t,le,eq,f⟩ := ih h ((admissible_cons o _).mp adm).2 g
      exact ⟨i+1,k,t,le,by rw [pad_succ,eq],by rw [pad_succ,f]⟩
    | L =>
      rw [Before] at h g
      obtain ⟨k,t,le,eq,f⟩ := new_low (Swap.mk p q x y ne) h (not_not.mp g)
        (fun r bad => ((admissible_cons L _).mp adm).1 rfl r (bad.symm ▸ cut))
      exact ⟨0,k,t,le,by rw [eq]; rfl,by rw [f]; rfl⟩

/-- Forget the endpoint of the forced crossing. -/
theorem exit_edge (cut : s+1 ∈ K) (e : Edge (Admissible K) u v)
    (h : Before s u) (g : ¬ Before s v) : Witness s u := by
  obtain ⟨a,k,t,l,x,_⟩ := crossing cut e h g
  exact ⟨a,k,t,l,x⟩

/-- Split any legal path at a witness. Both lengths count actual swaps. -/
theorem exit_path (cut : s+1 ∈ K) (p : Steps (Edge (Admissible K)) u v n)
    (h : Before s u) (g : ¬ Before s v) :
    ∃ w i j, Witness s w ∧ Steps Swap u w i ∧ Steps Swap w v j ∧ i+j = n := by
  induction p with
  | nil => exact (g h).elim
  | @cons x y z k e p ih =>
    by_cases hy : Before s y
    · obtain ⟨w,i,j,hw,q,r,eq⟩ := ih hy g
      exact ⟨w,i+1,j,hw,.cons e.2.2 q,r,by omega⟩
    · exact ⟨x,0,k+1,exit_edge cut e h hy,.nil _,.cons e.2.2 (p.mono (fun _ _ t => t.2.2)),
        by omega⟩

end TwoLeft
