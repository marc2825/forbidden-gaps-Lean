import ForbiddenGaps.EqExact

/-!
# Reading the component of Proposition 6.3(c)

The internal order of the unique marked bin is the only information
that the bin encoding forgets in this component.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

abbrev run (n : Nat) : Text := List.replicate n o

/-- Read through an unmarked first bin and its delimiter. -/
theorem readPure (h : rest W = a :: r) (z : (first W).x = 0) :
    ∃ V, W = run (first W).z ++ dot :: V ∧ body V = a :: r := by
  induction W with
  | nil => simp [rest] at h
  | cons t W ih =>
    cases t with
    | atom => exact ⟨W,rfl,h⟩
    | x => simp [first,mark] at z
    | o =>
      obtain ⟨V,e,f⟩ := ih h z
      refine ⟨V,?_,f⟩
      rw [first,up,run,List.replicate_succ]
      exact congrArg (List.cons o) e

/-- A first bin with one marker has precisely one free choice of position. -/
theorem readOne (h : rest W = a :: r) (z : (first W).x = 1) :
    ∃ i j V, i+j = (first W).z ∧ W = run i ++ x :: (run j ++ dot :: V) ∧
      body V = a :: r := by
  induction W with
  | nil => simp [rest] at h
  | cons t W ih =>
    cases t with
    | atom => simp [first,inn] at z
    | x =>
      obtain ⟨V,e,f⟩ := readPure (W := W) h (by simpa [first,mark] using z)
      exact ⟨0,(first W).z,V,Nat.zero_add _,congrArg (List.cons x) e,f⟩
    | o =>
      obtain ⟨i,j,V,s,e,f⟩ := ih h z
      refine ⟨i+1,j,V,by simp [first,up]; omega,?_,f⟩
      rw [run,List.replicate_succ]
      exact congrArg (List.cons o) e

/-- No letters occur in a sole bin with zero loads. -/
theorem empty_body (h : body W = [out 0 0]) : W = [] := by
  cases W with
  | nil => rfl
  | cons t W => cases t <;> simp [body,first,out,inn,up,mark] at h

/-- The full version permits two different isolating gaps of sizes p
and q, and k vacancies in the marked gap. -/
def framed (p q k i : Nat) : Text :=
  dot :: (run p ++ dot :: (run i ++ x :: (run (k-i) ++ dot :: (run q ++ [dot]))))

/-- The row with the marker between the two specified walls. -/
def enclosure (p q k : Nat) := [out 0 0,inn p 0,inn k 1,inn q 0,out 0 0]

/-- The encoding forgets the position within the marked bin. -/
theorem code_framed (p q : Nat) (t : i ≤ k) : code (framed p q k i) = enclosure p q k := by
  simp only [framed,code,rest,first,run,(read_holes _ _).1,(read_holes _ _).2]
  simp [enclosure,inn,out,mark]
  omega

/-- No other word has this encoding. -/
theorem enclosure_read (h : code W = enclosure p q k) : ∃ i, i ≤ k ∧ W = framed p q k i := by
  simp only [code,enclosure,List.cons.injEq,out,Bin.mk.injEq] at h
  obtain ⟨U,u,z⟩ := readPure (W := W) h.2 h.1.2.2
  rw [h.1.2.1] at u
  obtain ⟨a,b⟩ := List.cons.inj z
  obtain ⟨V,v,t⟩ := readPure (W := U) b (by rw [a]; rfl)
  rw [a] at v
  obtain ⟨a,b⟩ := List.cons.inj t
  obtain ⟨i,j,R,s,y,hk⟩ := readOne (W := V) b (by rw [a]; rfl)
  rw [a] at s
  change i+j = k at s
  obtain ⟨c,d⟩ := List.cons.inj hk
  obtain ⟨S,r,f⟩ := readPure (W := R) d (by rw [c]; rfl)
  rw [c,empty_body f] at r
  have eq : j = k-i := by omega
  exact ⟨i,by omega,by rw [u,v,y,r,eq]; rfl⟩

/-- The first vacancy run before a marker uniquely determines its index. -/
theorem lead_run (i : Nat) (W : Text) : NeutralWalk.lead (run i ++ x :: W) = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,List.replicate_succ]
    exact congrArg Nat.succ ih

/-- The marker position distinguishes all k+1 words. -/
theorem framed_injective (h : framed p q k i = framed p q k j) : i = j := by
  unfold framed at h
  have eq := (List.cons.inj (List.append_cancel_left (List.cons.inj h).2)).2
  simpa only [lead_run] using congrArg NeutralWalk.lead eq

/-- The symmetric family of Proposition 6.3(c). -/
def family (n i : Nat) := framed n n (n-1) i
/-- The common row in Proposition 6.3(c). -/
def pocket (n : Nat) := enclosure n n (n-1)

/-- All admissible indices give the same row. -/
theorem code_family (t : i < n) : code (family n i) = pocket n :=
  code_framed _ _ (by omega : i ≤ n-1)

/-- Only the listed n words give the symmetric enclosure. -/
theorem pocket_read (pos : 0 < n) (h : code W = pocket n) : ∃ i, i < n ∧ W = family n i := by
  obtain ⟨i,y,g⟩ := enclosure_read h
  exact ⟨i,by omega,g⟩

/-- The symmetric family also has distinct entries. -/
theorem family_injective (h : family n i = family n j) : i = j := framed_injective h

end EqualEnds
