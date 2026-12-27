import ForbiddenGaps.WalkFront

/-!
# Connectivity in the absence of a three-arc walk

Sweep one distinguished marker to the right. Before passing a vacancy,
reorder the packed prefix by selecting sinks among the letters still
present. Its order need not be canonical. At the end all permutations
of the packed part are connected.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- A letter can be placed first if it starts no arc to the remainder. -/
def FirstOK (C : Arcs P) (t : Letter P) (v : Word P) : Prop :=
  ∀ p q, atom p = t → atom q ∈ v → ¬ C p q

/-- No arc points from an earlier particle to a later one. -/
def Ordered (C : Arcs P) : Word P → Prop
  | [] => True
  | t :: v => FirstOK C t v ∧ Ordered C v

/-- Ordered words are legal for every choice of allowed gaps. -/
theorem Ordered.legal (h : Ordered C w) (A : Rule P) : Legal C A w := by
  induction w with
  | nil => exact empty_ok
  | cons t w ih =>
    change FirstOK C t w ∧ Ordered C w at h
    refine (legal_cons _ _).mpr ⟨?_,ih h.2⟩
    intro p q e c f
    obtain ⟨v,hv⟩ := (entry q (lead w) w).mpr ⟨f,rfl⟩
    exact False.elim (h.1 p q e (by rw [← hv]; simp) c)

/-- Inserting a vacancy anywhere preserves the order condition. -/
theorem ordered_insert (a b : Word P) (h : Ordered C (a ++ b)) :
    Ordered C (a ++ o :: b) := by
  induction a with
  | nil => exact ⟨by simp [FirstOK],h⟩
  | cons t a ih =>
    change FirstOK C t (a ++ b) ∧ Ordered C (a ++ b) at h
    exact ⟨fun p q e m => h.1 p q e (by simpa using m),ih h.2⟩

/-- In any nonempty word some letter is a sink relative to that word.
Otherwise three consecutive choices of a successor give a forbidden walk. -/
theorem sink (h : ¬ Three C) (ne : w ≠ []) :
    ∃ t ∈ w, FirstOK C t w := by
  apply Classical.byContradiction
  intro bad
  have next (t : Letter P) (m : t ∈ w) : ∃ p q, atom p = t ∧ atom q ∈ w ∧ C p q := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨t,m,fun p q e v c => no ⟨p,q,e,v,c⟩⟩
  obtain ⟨t,mt⟩ : ∃ t, t ∈ w := by
    cases w with
    | nil => contradiction
    | cons t w => exact ⟨t,by simp⟩
  obtain ⟨p,q,_,mq,c⟩ := next t mt
  obtain ⟨q',r,e,mr,d⟩ := next _ mq
  obtain ⟨r',s,f,_,g⟩ := next _ mr
  cases e
  cases f
  exact h ⟨p,q,r,s,c,d,g⟩

/-- Each finite multiset has an ordering with no forward arc. Only the
species in the given word matter, so the ambient type need not be finite. -/
theorem arrange (h : ¬ Three C) (w : Word P) : ∃ v, w.Perm v ∧ Ordered C v := by
  suffices aux : ∀ n (t : Word P), t.length = n → ∃ v, t.Perm v ∧ Ordered C v from
    aux _ w rfl
  intro n
  induction n with
  | zero =>
    intro t len
    have eq := List.length_eq_zero_iff.mp len
    subst t
    exact ⟨[],.refl _,True.intro⟩
  | succ n ih =>
    intro t len
    obtain ⟨s,m,ok⟩ := sink h (w := t) (by intro eq; simp [eq] at len)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem m
    have len' : (l ++ r).length = n := by simp at len ⊢; omega
    obtain ⟨u,p,ord⟩ := ih _ len'
    refine ⟨s :: u,List.perm_middle.trans (.cons s p),?_,ord⟩
    intro a b e mb
    apply ok a b e
    have := p.mem_iff.mpr mb
    simp only [List.mem_append,List.mem_cons] at this ⊢
    exact this.imp_right Or.inr

/-- A vacancy can cross an ordered block by actual adjacent swaps. -/
theorem shift (a : Word P) : ∀ b, Ordered C (a ++ b) →
    Path C A (a ++ o :: b) (o :: (a ++ b)) := by
  induction a using from_right with
  | empty =>
    intro b h
    exact .stay ((ordered_insert [] b h).legal A)
  | snoc a t ih =>
    intro b h
    have ord : Ordered C (a ++ t :: b) := by simpa using h
    have target := ih _ ord
    by_cases e : t = o
    · subst t
      simpa using target
    have move : Path C A ((a ++ [t]) ++ o :: b) (a ++ o :: t :: b) :=
      .edge ((ordered_insert _ _ h).legal A) target.ends.1
        (exchange_iff.mpr ⟨a,b,t,o,e,by simp,rfl⟩)
    simpa using move.join target

/-- Freely permute a vacancy-free segment after the initial vacancies. -/
theorem shuffle (z : Zero C A) (n : Nat) (no : o ∉ a) (e : a.Perm b) :
    Path C A (holes n ++ a) (holes n ++ b) := by
  have ok (y : Word P) (p : a.Perm y) : Legal C A (holes n ++ y ++ []) := by
    rw [List.append_nil]
    exact add_left _ (packed z (fun m => no (p.mem_iff.mpr m)))
  simpa using reorder (a := holes n) (b := []) e ok

/-- A path remains legal after prepending a vacancy. -/
theorem Path.withHole (h : Path C A v w) : Path C A (o :: v) (o :: w) := by
  have ok (y : Word P) (t : Legal C A y) : Legal C A ([o] ++ y ++ []) := by
    rw [List.append_nil]
    exact add_left 1 t
  simpa using h.frame [o] [] ok

/-- Sweep the marker through a suffix. Every vacancy goes to the left
end. Every other letter joins the packed portion, including extra markers. -/
theorem sweep (z : Zero C A) (h : ¬ Three C) (no : o ∉ a) (ok : Legal C A b) :
    ∃ n v, o ∉ v ∧ Path C A (a ++ x :: b) (holes n ++ v) := by
  induction b generalizing a with
  | nil =>
    have last : o ∉ a ++ [x] := by simp [no]
    exact ⟨0,_,last,.stay (packed z last)⟩
  | cons t b ih =>
    by_cases e : t = o
    · subst t
      obtain ⟨u,perm,ord⟩ := arrange h a
      have nu : o ∉ u := fun m => no (perm.mem_iff.mpr m)
      have sort : Path C A a u := by simpa [holes] using shuffle z 0 no perm
      have step := (pass (t := o) (add_right 1 (packed z nu)) ok).back
      have jump : Path C A (u ++ [o]) (o :: u) := by
        simpa using shift (A := A) u [] (by simpa using ord)
      have advance := (sort.onLeft ok).join (step.join (jump.onLeft ok.tail))
      obtain ⟨n,v,nv,rest⟩ := ih nu ok.tail
      exact ⟨n+1,v,nv,by simpa [holes,List.replicate_succ] using advance.join rest.withHole⟩
    · have nt : o ∉ a ++ [t] := by simp [no,Ne.symm e]
      obtain ⟨n,v,nv,rest⟩ := ih nt ok.tail
      exact ⟨n,v,nv,(pass (packed z nt) ok).back.join rest⟩

/-- A marker suffices to collect every vacancy at the beginning. -/
theorem normalize (z : Zero C A) (h : ¬ Three C) (ok : Legal C A w) (m : x ∈ w) :
    ∃ n v, o ∉ v ∧ Path C A w (holes n ++ v) := by
  obtain ⟨b,path⟩ := bring z h ok m
  obtain ⟨n,v,no,q⟩ := sweep z h (a := []) (by simp) path.ends.2.tail
  exact ⟨n,v,no,path.join q⟩

/-- Two normalized permutations have identical initial vacancy counts
and permuted packed parts. -/
theorem cancel_holes (i j : Nat) (na : o ∉ a) (nb : o ∉ b)
    (e : (holes i ++ a).Perm (holes j ++ b)) : i = j ∧ a.Perm b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,e⟩
    | succ j => exact False.elim (na (e.mem_iff.mpr (by simp [holes,List.replicate_succ])))
  | succ i ih =>
    cases j with
    | zero => exact False.elim (nb (e.mem_iff.mp (by simp [holes,List.replicate_succ])))
    | succ j =>
      simp only [holes,List.replicate_succ,List.cons_append] at e
      obtain ⟨eq,p⟩ := ih j e.cons_inv
      exact ⟨congrArg Nat.succ eq,p⟩

/-- Paper I, Theorem 5.1, sufficiency. Legal words of any fixed content
with a marker are connected when there is no three-arc walk. -/
theorem connected (z : Zero C A) (h : ¬ Three C) (hv : Legal C A v)
    (hw : Legal C A w) (p : v.Perm w) (m : x ∈ v) : Path C A v w := by
  obtain ⟨i,a,na,pa⟩ := normalize z h hv m
  obtain ⟨j,b,nb,pb⟩ := normalize z h hw (p.mem_iff.mp m)
  obtain ⟨rfl,t⟩ := cancel_holes i j na nb (pa.perm.symm.trans (p.trans pb.perm))
  exact pa.join ((shuffle z i na t).join pb.back)

end NeutralWalk
