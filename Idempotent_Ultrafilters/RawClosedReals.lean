module

public import Idempotent_Ultrafilters.RawClosedFusion
public import Idempotent_Ultrafilters.RawConstant

/-! # Countably closed forcing adds no reals

For a ground name, deciding its individual natural-number membership
statements gives a definable sequence of dense open sets. Closure and
internal dependent choice allow the generic filter to contain one
condition deciding all the statements. Ground separation then recovers
the real from that condition and the name.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P} {x : V} {n : ℕ}

def Decided (x : V) (n : ℕ) (p : V) :=
  S.memberAt p (S.standard (nat n)) x ∨
    ∀ q ∈ S.carrier, S.refines q p → ¬S.memberAt q (S.standard (nat n)) x

theorem decided_def (h : TransitiveZF M) (hx : x ∈ M) :
    Definable M (fun v : Env 2 => S.Decided x (num (v 0)) (v 1)) := by
  let hp := Term.var M (1 : Fin 2)
  have hy := S.standard_term h ((first M 1).num h)
  apply (S.memberAt_def h hp hy (Term.param hx)).or
  apply Tower.ball h (Term.param S.inside)
  let hq := first M 2
  exact (S.test hq hp.weaken).imp (S.memberAt_def h hq hy.weaken (Term.param hx)).neg

noncomputable def bitTest (x : V) (n : ℕ) : Assertion P :=
  (S.unpack (S.standard (nat n))).membership (S.unpack x)

theorem bit_forces (h : TransitiveZF M) (hx : x ∈ M) (n : ℕ) (p : P) :
    S.memberAt (S.code p) (S.standard (nat n)) x ↔ (S.bitTest x n).forces p :=
  S.member_iff h (S.standard_mem h (nat_mem_model h n)) hx p

theorem decided_iff (h : TransitiveZF M) (hx : x ∈ M) (n : ℕ) (p : P) :
    S.Decided x n (S.code p) ↔
      (S.bitTest x n).forces p ∨ ∀ q ≤ p, ¬(S.bitTest x n).forces q := by
  rw [Decided,S.bit_forces h hx]
  apply or_congr_right
  constructor
  · intro hn q hq hq'
    exact hn _ (S.point q) ((S.law _ _).mpr hq) ((S.bit_forces h hx n q).mpr hq')
  · intro hn r hr hle hr'
    obtain ⟨q,rfl⟩ := (S.elements _).mp hr
    exact hn q ((S.law _ _).mp hle) ((S.bit_forces h hx n q).mp hr')

theorem decide_all (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    (hg : S.GroundGeneric G) (hx : x ∈ M) : ∃ p ∈ G, ∀ n, S.Decided x n (S.code p) := by
  apply S.meet_sequence h hc hcl hg (S.decided_def h hx)
  · intro n p
    by_cases he : ∃ q ≤ p, (S.bitTest x n).forces q
    · obtain ⟨q,hq,hf⟩ := he
      exact ⟨q,hq,(S.decided_iff h hx n q).mpr (Or.inl hf)⟩
    exact ⟨p,le_rfl,(S.decided_iff h hx n p).mpr
      (Or.inr fun q hq hf => he ⟨q,hq,hf⟩)⟩
  · intro n p q hq hd
    apply (S.decided_iff h hx n q).mpr
    rcases (S.decided_iff h hx n p).mp hd with hf|hn
    · exact Or.inl ((S.bitTest x n).stronger hq hf)
    · exact Or.inr fun r hr => hn r (hr.trans hq)

theorem bit_value (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (hx : x ∈ M) {p : P} (hp : p ∈ G) (hd : S.Decided x n (S.code p)) :
    nat n ∈ S.value G x ↔ S.memberAt (S.code p) (S.standard (nat n)) x := by
  have he := S.atomic_mem_truth hg.1 (S.meets h hg)
    (S.standard_mem h (nat_mem_model h n)) hx
  rw [S.standard_value hg.1.inhabited] at he
  rw [S.bit_forces h hx,he]
  constructor
  · rintro ⟨q,hq,hf⟩
    obtain ⟨r,_,hrp,hrq⟩ := hg.1.common hp hq
    exact ((S.decided_iff h hx n p).mp hd).resolve_right
      (fun hn => hn r hrp ((S.bitTest x n).stronger hrq hf))
  · exact fun hf => ⟨p,hp,hf⟩

/-- Even for a name not forced to be a real, its natural-number trace
is a real in the ground model. -/
theorem natural_trace (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    (hg : S.GroundGeneric G) (hx : x ∈ M) :
    {n | nat n ∈ S.value G x} ∈ reals M := by
  obtain ⟨p,hp,hd⟩ := S.decide_all h hc hcl hg hx
  have he : {n | nat n ∈ S.value G x} =
      {n | S.memberAt (S.code p) (S.standard (nat n)) x} :=
    Set.ext fun n => S.bit_value h hg hx hp (hd n)
  rw [he]
  have ht := realAbstraction h
    (fun _ : Env 0 => fun n => S.memberAt (S.code p) (S.standard (nat n)) x)
    (S.memberAt_def h (Term.param (S.internal h p))
      (S.standard_term h ((first M 0).num h)) (Term.param hx))
  exact ht.closed Fin.elim0 (fun i => Fin.elim0 i)

theorem no_reals (h : TransitiveZF M) (hc : DependentChoice M) (hc' : S.Closed)
    {G : Set P} (hg : S.GroundGeneric G) : reals M = reals (S.ext G) := by
  ext A
  constructor
  · exact fun ha => S.includes h hg.1 ha
  · intro ha
    obtain ⟨x,hx,he⟩ := (S.mem_ext G (real A)).mp ha
    have hm := S.natural_trace h hc hc' hg hx
    simpa [he] using hm

end Idempotent_Ultrafilters.Universe.Site
