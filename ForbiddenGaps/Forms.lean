import ForbiddenGaps.MainClass

/-!
# Wall and jam parameters in skeleton and gap coordinates

The skeleton uses the one-based indices of Paper I. A wall is sorted with
its unique LR gap in a nonsingleton band excluding zero. In a jam the
interval from the first LR bond f through the last one l alternates between
positive isolated LR gaps and positive RL separators. Its left and right
runs are unrestricted apart from their prescribed vacancy totals.
-/
namespace Classification
open Words Words.Letter Gaps Slides Zero Reduction Compartments Packing

variable {K : Set ℕ} {w u v : Word} {i f l : ℕ} {B : Set ℕ}

/-- The maximal interval of allowed values containing an allowed gap z. -/
def bandOf (K : Set ℕ) (z : ℕ) := {k | SameBand K z k}

/-- The wall with parameter B. No descent means the skeleton is sorted.
A nontight bond has a nonsingleton band. -/
def Wall (K : Set ℕ) (B : Set ℕ) (w : Word) :=
  (∀ j, ¬ Down w j) ∧ ∃ i, IsBond w i ∧ ¬ IsTight K w i ∧
    0 ∉ B ∧ B = bandOf K (gz w i)

/-- The alternating middle of a jam. The outer runs end at particle f
and start at particle l+1, respectively. For a single block f = l. -/
structure Frame (K : Set ℕ) (w : Word) (f l : ℕ) : Prop where
  start : IsTight K w f
  finish : IsTight K w l
  order : f ≤ l
  left : ∀ i, 1 ≤ i → i ≤ f → bits w i = true
  right : ∀ i, l < i → i ≤ (skeleton w).length → bits w i = false
  middle : ∀ i, f ≤ i → i ≤ l → 0 < gz w i ∧
    ((IsTight K w i ∧ (i-f)%2 = 0) ∨ (Down w i ∧ (i-f)%2 = 1))

/-- The paper's h, interleaved block and separator gaps, r and s.
The middle function is padded by zero after its 2h-1 meaningful entries,
so two different paddings cannot give different names for one jam. -/
structure JamKey where
  h : ℕ
  middle : ℕ → ℕ
  r : ℕ
  s : ℕ

/-- Read a jam parameter from a frame, with offsets starting at 0. -/
def key (w : Word) (f l : ℕ) : JamKey where
  h := (l-f)/2+1
  middle := fun k => if k ≤ l-f then gz w (f+k) else 0
  r := pre w f
  s := w.count o - pre w (l+1)

/-- The jam with the given parameters. Content is fixed separately. -/
def Jam (K : Set ℕ) (d : JamKey) (w : Word) :=
  ∃ f l, Frame K w f l ∧ d = key w f l

/-- The final bond is at even offset, and h determines the complete span. -/
theorem Frame.span (h : Frame K w f l) :
    l = f + 2 * ((key w f l).h - 1) := by
  have le := h.order
  rcases (h.middle l le le_rfl).2 with ⟨_,even⟩|⟨d,_⟩
  · simp only [key]; omega
  · exact absurd h.finish.1 d.free

/-- Every bond lies inside the displayed chain. -/
theorem Frame.bounds (h : Frame K w f l) (b : IsBond w i) : f ≤ i ∧ i ≤ l := by
  obtain ⟨pos,lt,x,y⟩ := bond_iff.mpr b
  constructor
  · by_contra! e
    have := h.left (i+1) (by omega) e
    simp [y] at this
  · by_contra! e
    have := h.right i e lt.le
    simp [x] at this

/-- Every LR position of the frame is a tight bond of positive load. -/
theorem Frame.bond (h : Frame K w f l) (b : IsBond w i) :
    IsTight K w i ∧ 0 < gz w i := by
  obtain ⟨hi,le⟩ := h.bounds b
  obtain ⟨pos,⟨ti,_⟩|⟨d,_⟩⟩ := h.middle i hi le
  · exact ⟨ti,pos⟩
  · exact absurd b d.free

/-- Every descent is a positive separator strictly between the two ends. -/
theorem Frame.separator (h : Frame K w f l) (d : Down w i) :
    f < i ∧ i < l ∧ 0 < gz w i ∧ (i-f)%2 = 1 := by
  obtain ⟨pos,lt,x,y⟩ := down_iff.mpr d
  have a : f < i := by
    by_contra! ge
    have := h.left _ pos ge
    simp [x] at this
  have b : i < l := by
    by_contra! ge
    have := h.right (i+1) (by omega) lt
    simp [y] at this
  obtain ⟨p,⟨t,_⟩|⟨_,odd⟩⟩ := h.middle i a.le b.le
  · exact absurd t.1 d.free
  · exact ⟨a,b,p,odd⟩

/-- Every jam is terminal because its descent compartments are singletons. -/
theorem Frame.terminal (h : Frame K w f l) : Final K w := by
  intro i d
  obtain ⟨a,b,pos,odd⟩ := h.separator d
  have t (k : ℕ) (le : f ≤ k) (ge : k ≤ l) (e : (k-f)%2 = 0) : IsTight K w k := by
    rcases (h.middle k le ge).2 with u|u
    · exact u.1
    · have := u.2; omega
  refine ⟨pos,?_⟩
  intro j _ _ same
  rcases lt_trichotomy j i with lt|eq|gt
  · exact absurd (t (i-1) (by omega) (by omega) (by omega)) (same _ (by omega) (by omega))
  · exact eq
  · exact absurd (t (i+1) (by omega) (by omega) (by omega)) (same _ (by omega) (by omega))

/-- The positive isolated gaps exclude the zero band. -/
theorem Frame.blocked (h : Frame K w f l) : Blocked K w := by
  refine ⟨h.terminal,⟨f,h.start.1⟩,?_⟩
  rintro i ⟨b,lo⟩
  obtain ⟨ti,pos⟩ := h.bond b
  exact (Nat.ne_of_gt pos) (pinned ti.2 lo)

/-- With no descent there is no R to the left of an L. -/
theorem sorted_bits (flat : ∀ j, ¬ Down w j) {a b : ℕ} (ha : 1 ≤ a)
    (hb : b ≤ (skeleton w).length) (lt : a < b)
    (r : bits w a = false) (s : bits w b = true) : False := by
  obtain ⟨i,_,_,d⟩ := Terminal.intervenes ha hb lt r s
  exact flat i (down_iff.mp d)

/-- A sorted skeleton has at most one LR bond. -/
theorem unique_bond (flat : ∀ j, ¬ Down w j) {i j : ℕ}
    (a : IsBond w i) (b : IsBond w j) : i = j := by
  have le {i j : ℕ} (p : IsBond w i) (q : IsBond w j) : j ≤ i := by
    obtain ⟨_,_,_,r⟩ := bond_iff.mpr p
    obtain ⟨_,lt,x,_⟩ := bond_iff.mpr q
    by_contra! e
    rcases Nat.eq_or_lt_of_le e with eq|n
    · simp [show i+1 = j from eq,x] at r
    · exact sorted_bits flat (by omega) lt.le n r x
  exact Nat.le_antisymm (le b a) (le a b)

/-- Wall bands really contain two distinct allowed values. -/
theorem wall_room (hw : Admissible K w) (h : Wall K B w) :
    0 ∉ B ∧ ∃ a b, a ∈ B ∧ b ∈ B ∧ a ≠ b := by
  obtain ⟨_,i,b,nt,zero,rfl⟩ := h
  have ok := gz_not_mem hw b
  have nt' : ¬ Isolated K (gz w i) := fun a => nt ⟨b,a⟩
  refine ⟨zero,gz w i,?_⟩
  rcases room ok nt' with up|⟨pos,lo⟩
  · exact ⟨_,SameBand.refl ok,SameBand.of_close ok up (by omega),by omega⟩
  · exact ⟨_,SameBand.refl ok,SameBand.of_close ok lo (by omega),by omega⟩

/-- Every wall excludes all flips and has no tight bond. -/
theorem wall_blocked (h : Wall K B w) : Blocked K w ∧ ∀ i, ¬ IsTight K w i := by
  obtain ⟨flat,i,b,nt,z,rfl⟩ := h
  refine ⟨⟨fun j d => absurd d (flat j),⟨i,b⟩,?_⟩,?_⟩
  · rintro j ⟨bj,lo⟩
    rw [unique_bond flat bj b] at lo
    exact z lo
  · intro j tj
    rw [unique_bond flat tj.1 b] at tj
    contradiction

/-- A wall and a jam can never share a word, even for h = 1. -/
theorem disjoint {d : JamKey} (h : Wall K B w) (j : Jam K d w) : False := by
  obtain ⟨f,_,a,_⟩ := j
  exact (wall_blocked h).2 f a.start

/-- Exhaustiveness of the two exceptional shapes. This is the point at
which the terminal-word shape lemma enters the classification. -/
theorem blocked_iff (hw : Admissible K w) :
    Blocked K w ↔ (∃ B, Wall K B w) ∨ ∃ d, Jam K d w := by
  constructor
  · rintro ⟨f,⟨i,b⟩,high⟩
    rcases shape f with ⟨none,sorted⟩|⟨p,q,tp,tq,le,_,left,right,mid⟩
    · left
      refine ⟨bandOf K (gz w i),?_,i,b,none i,fun e => high i ⟨b,e⟩,rfl⟩
      intro j d
      obtain ⟨pos,lt,x,y⟩ := down_iff.mpr d
      have := sorted j (j+1) pos (by omega) lt x
      simp [y] at this
    · right
      refine ⟨key w p q,p,q,⟨tp,tq,le,left,right,?_⟩,rfl⟩
      intro j lo hi
      rcases mid j lo hi with ⟨tj,e⟩|⟨d,pos,e⟩
      · refine ⟨Nat.pos_of_ne_zero ?_,.inl ⟨tj,e⟩⟩
        intro z
        apply high j
        exact ⟨tj.1,by rw [← z]; exact SameBand.refl (gz_not_mem hw tj.1)⟩
      · exact ⟨pos,.inr ⟨down_iff.mp d,e⟩⟩
  · rintro (⟨_,h⟩|⟨_,_,_,frame,_⟩)
    · exact (wall_blocked h).1
    · exact frame.blocked

end Classification
