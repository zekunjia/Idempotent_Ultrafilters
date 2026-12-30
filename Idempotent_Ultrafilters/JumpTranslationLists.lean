module

public import Idempotent_Ultrafilters.JumpTranslation

/-! # Oracle search with separate positive and negative query lists

At stage s the machine tries witness fst(s) for snd(s) steps. On a
successful numerical return it reads the positive list, then the
negative list. A wrong answer sends it to the next stage. No success
is inferred from a timeout or from a finite search bound.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump.Lists

open Encodable Denumerable Nat.Partrec
open Truth (Rel)

abbrev Block := List ℕ × List ℕ

def agrees (B : Rel) (l : Block) : Prop :=
  (∀ i ∈ l.1, B i) ∧ (∀ i ∈ l.2, ¬ B i)

def accept (B : Rel) (e x s : ℕ) : Prop :=
  ∃ n ∈ Code.evaln s.unpair.2 (ofNat Code e) (Nat.pair x s.unpair.1),
    agrees B (ofNat Block n)

def stops (B : Rel) (e x : ℕ) : Prop :=
  ∃ s, accept B e x s ∧ ∀ t < s, ¬ accept B e x t

theorem stops_iff (B : Rel) (e x : ℕ) :
    stops B e x ↔ ∃ w n, n ∈ (ofNat Code e).eval (Nat.pair x w) ∧ agrees B (ofNat Block n) := by
  classical
  constructor
  · rintro ⟨s,⟨n,h,a⟩,_⟩
    exact ⟨_,n,Code.evaln_sound h,a⟩
  · rintro ⟨w,n,h,a⟩
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp h
    have ex : ∃ s, accept B e x s :=
      ⟨Nat.pair w k,n,by simpa only [Nat.unpair_pair] using hk,a⟩
    exact ⟨Nat.find ex,Nat.find_spec ex,fun _ lt => Nat.find_min ex lt⟩

def split : Trace → Block := List.foldr
  (fun h s => if h.2 = 1 then (h.1 :: s.1,s.2) else (s.1,h.1 :: s.2)) ([],[])

def join (l : Block) : Trace := l.1.map (·,1) ++ l.2.map (·,0)

theorem split_pr : Primrec split := by
  have a : Primrec (fun p : Trace × (ℕ × ℕ) × Block => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have b : Primrec (fun p : Trace × (ℕ × ℕ) × Block => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.list_foldr Primrec.id (Primrec.const _) (Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp a) (Primrec.const 1))
    ((Primrec.list_cons.comp (Primrec.fst.comp a) (Primrec.fst.comp b)).pair
      (Primrec.snd.comp b))
    ((Primrec.fst.comp b).pair
      (Primrec.list_cons.comp (Primrec.fst.comp a) (Primrec.snd.comp b)))).to₂

theorem join_pr : Primrec join :=
  Primrec.list_append.comp
    (Primrec.list_map (g := fun _ i => (i,1)) Primrec.fst (Primrec.snd.pair (Primrec.const _)).to₂)
    (Primrec.list_map (g := fun _ i => (i,0)) Primrec.snd (Primrec.snd.pair (Primrec.const _)).to₂)

theorem split_spec (B : Rel) (l : Trace) : agrees B (split l) ↔ Matches B l := by
  induction l with
  | nil => simp [agrees,split,matches_nil]
  | cons h l ih =>
    obtain ⟨i,b⟩ := h
    rw [matches_cons,← ih]
    by_cases t : b = 1 <;> simp [agrees,split,t,and_assoc,and_left_comm]

theorem join_spec (B : Rel) (l : Block) : Matches B (join l) ↔ agrees B l := by
  obtain ⟨p,n⟩ := l
  induction p with
  | nil =>
    induction n with
    | nil => simp [agrees,join,matches_nil]
    | cons i n ih => simpa [join,agrees,matches_cons] using and_congr (Iff.rfl (a := ¬ B i)) ih
  | cons i p ih =>
    simpa [join,agrees,matches_cons,and_assoc] using and_congr (Iff.rfl (a := B i)) ih

noncomputable def convert {f : ℕ → ℕ} (h : Primrec f) (e : ℕ) : ℕ :=
  encode (Code.comp (program h) (ofNat Code e))

theorem convert_pr {f : ℕ → ℕ} (h : Primrec f) : Primrec (convert h) :=
  Primrec.encode.comp (Code.primrec₂_comp.comp (Primrec.const _) (Primrec.ofNat Code))

theorem convert_spec {f : ℕ → ℕ} (h : Primrec f) (e i n : ℕ) :
    n ∈ (ofNat Code (convert h e)).eval i ↔
      ∃ m ∈ (ofNat Code e).eval i, f m = n := by
  rw [convert,ofNat_encode,Code.eval]
  refine Iff.trans Part.mem_bind_iff (exists_congr fun m => and_congr Iff.rfl ?_)
  rw [program_eval,Part.mem_some_iff]
  exact eq_comm

theorem translates :
    ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧ ∀ B e x,
      (stops B (f e) x ↔ Halts B e x) ∧ (Halts B (g e) x ↔ stops B e x) := by
  let a := Primrec.encode.comp (split_pr.comp (Primrec.ofNat Trace))
  let b := Primrec.encode.comp (join_pr.comp (Primrec.ofNat Block))
  refine ⟨_,_,convert_pr a,convert_pr b,fun B e x => ?_⟩
  simp only [stops_iff,Halts,convert_spec]
  constructor
  · constructor
    · rintro ⟨w,_,⟨n,h,rfl⟩,t⟩
      rw [ofNat_encode,split_spec] at t
      exact ⟨w,_,by rw [encode_ofNat]; exact h,t⟩
    · rintro ⟨w,l,h,t⟩
      exact ⟨w,_,⟨_,h,rfl⟩,by rw [ofNat_encode,ofNat_encode,split_spec]; exact t⟩
  · constructor
    · rintro ⟨w,l,⟨n,h,r⟩,t⟩
      obtain rfl := encode_injective r
      exact ⟨w,n,h,(join_spec _ _).mp t⟩
    · rintro ⟨w,n,h,t⟩
      exact ⟨w,_,⟨n,h,rfl⟩,(join_spec _ _).mpr t⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump.Lists
