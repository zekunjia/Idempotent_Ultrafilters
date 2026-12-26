module

public import Idempotent_Ultrafilters.LawSingleReflect
public import Idempotent_Ultrafilters.SampleCardCodes

/-!
# Open tests for finite observations in a larger model

A positive or negative observation on a name has a finite witness on the
ground filter. Reinterpreting the order in a larger universe does not
change the decisions, including the negative ones.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {G : Set I}

structure Verifies (T : Site W I) (G : Set I) (Q : V → Prop) (P : Prop) : Prop where
  mono : ∀ p q : I, q ≤ p → Q (T.code p) → Q (T.code q)
  hit : (∃ p ∈ G, Q (T.code p)) ↔ P

namespace Verifies

variable {T : Site W I} {Q U : V → Prop} {P R : Prop}

theorem and (a : T.Verifies G Q P) (b : T.Verifies G U R) (hg : IsFilter G) :
    T.Verifies G (fun x => Q x ∧ U x) (P ∧ R) := by
  refine ⟨fun p q le e => ⟨a.mono p q le e.1,b.mono p q le e.2⟩,?_⟩
  rw [← a.hit,← b.hit]
  constructor
  · exact fun ⟨p,hp,e⟩ => ⟨⟨p,hp,e.1⟩,p,hp,e.2⟩
  rintro ⟨⟨p,hp,e⟩,q,hq,f⟩
  obtain ⟨r,hr,rp,rq⟩ := hg.common hp hq
  exact ⟨r,hr,a.mono p r rp e,b.mono q r rq f⟩

theorem exists_mem {α : Type*} {D : Set α} {A : α → V → Prop} {F : α → Prop}
    (a : ∀ i ∈ D, T.Verifies G (A i) (F i)) :
    T.Verifies G (fun x => ∃ i ∈ D, A i x) (∃ i ∈ D, F i) := by
  refine ⟨?_,?_⟩
  · rintro p q e ⟨i,hi,w⟩
    exact ⟨i,hi,(a i hi).mono p q e w⟩
  constructor
  · rintro ⟨p,hp,i,hi,w⟩
    exact ⟨i,hi,(a i hi).hit.mp ⟨p,hp,w⟩⟩
  rintro ⟨i,hi,w⟩
  obtain ⟨p,hp,h⟩ := (a i hi).hit.mpr w
  exact ⟨p,hp,i,hi,h⟩

theorem exists_any {α : Type*} {A : α → V → Prop} {F : α → Prop}
    (a : ∀ i, T.Verifies G (A i) (F i)) :
    T.Verifies G (fun x => ∃ i, A i x) (∃ i, F i) := by
  simpa using (exists_mem (D := Set.univ) (A := A) (F := F) fun i _ => a i)

theorem below (hg : IsFilter G) {A : ℕ → V → Prop} {F : ℕ → Prop} {n : ℕ}
    (a : ∀ i, T.Verifies G (A i) (F i)) :
    T.Verifies G (fun x => ∀ i < n, A i x) (∀ i < n, F i) := by
  induction n with
  | zero =>
    obtain ⟨p,hp⟩ := hg.inhabited
    exact ⟨by simp,by simp; exact ⟨p,hp⟩⟩
  | succ n ih =>
    simp only [Nat.forall_lt_succ_right]
    exact ih.and (a n) hg

end Verifies

def Reports (T : Site W I) (A a : V) (P : Prop) (x : V) :=
  T.Settled (T.region A a) x ∧ (x ∈ T.down (T.region A a) ↔ P)

theorem reports_def (T : Site W I) (h : TransitiveZF W)
    {k} {a x : Env k → V} {A : V} {P : Env k → Prop}
    (m : A ∈ W) (ma : Term W a) (d : Definable W P) (mx : Term W x) :
    Definable W fun v => T.Reports A (a v) (P v) (x v) := by
  have reg := T.region_term h (Term.param m) ma
  exact (T.settled_def h reg mx).and ((mx.mem (T.down_term h reg)).iff d)

private theorem reports_iff (T : Site W I) (A a : V) (p : I) (b : Bool) :
    T.Reports A a (b = true) (T.code p) ↔ T.Says (T.region A a) p b := by
  have val (c : Bool) (h : T.Says (T.region A a) p c) :
      T.code p ∈ T.down (T.region A a) ↔ c = true := by
    cases c
    · exact iff_of_false (h p le_rfl) Bool.false_ne_true
    · exact iff_of_true h rfl
  rw [Reports,T.settled_iff]
  constructor
  · rintro ⟨⟨c,e⟩,t⟩
    rwa [← Bool.eq_iff_iff.mpr ((val c e).symm.trans t)]
  exact fun e => ⟨⟨b,e⟩,val b e⟩

theorem GroundGeneric.reports (hg : S.GroundGeneric G)
    (h : TransitiveZF B) (hw : TransitiveZF W) (sub : B ⊆ W)
    {A a : V} (ma : A ∈ B) (mx : a ∈ B) (P : Prop) :
    let T := S.rebase h hw sub
    T.Verifies G (T.Reports A a P) (SampleNames.Hit S G A a ↔ P) := by
  classical
  intro T
  let b := Decidable.decide P
  have pe : P = (b = true) := propext decide_eq_true_iff.symm
  have dn (p) : T.code p ∈ T.down (T.region A a) ↔ S.code p ∈ S.down (S.region A a) := by
    rw [T.code_down,S.code_down]
    rfl
  have eq (p) : T.Reports A a P (T.code p) ↔ S.Says (S.region A a) p b := by
    rw [pe,reports_iff]
    cases b
    · exact forall_congr' fun q => imp_congr_right fun _ => (dn q).not
    · exact dn p
  refine ⟨fun p q le e => (eq q).mpr (S.says_mono le ((eq p).mp e)),?_⟩
  exact (exists_congr fun p => and_congr_right fun _ => eq p).trans
    ((hg.says_region h ma mx b).trans (iff_congr Iff.rfl (Iff.of_eq pe.symm)))

end Idempotent_Ultrafilters.Universe.Site
