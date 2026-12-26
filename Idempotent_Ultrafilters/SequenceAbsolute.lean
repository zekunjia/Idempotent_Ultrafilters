module

public import Idempotent_Ultrafilters.SequenceAbsoluteCode
public import Idempotent_Ultrafilters.SequenceSeparation

/-!
# Absoluteness of end extension of countable real sequences

Two transitive universes with the same reals recover the same enumeration
of the domain of a condition. The sequence of reals read along that
enumeration is a real code too. This gives literal equality of the
carriers and an order isomorphism preserving each condition's code.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M N : Set V} {d f z : V}

theorem Code.transfer (h : TransitiveZF M) (hn : TransitiveZF N)
    (same : reals M = reals N) (p : Code M (family (reals M)) z) :
    Code N (family (reals N)) z := by
  obtain ⟨d,md,f,mf,v,rfl⟩ := p
  obtain ⟨E,me,F,cover,edge⟩ := CountableCode.encode h (v.small.insert h md)
  have ne := same ▸ me
  have tr := (ZFSet.isOrdinal_succ v.ord).isTransitive
  obtain ⟨C,mc,fc,cc⟩ := CountableCode.recover h me tr cover edge
  obtain ⟨D,nd,fd,cd⟩ := CountableCode.recover hn ne tr cover edge
  obtain ⟨k,hk⟩ := cover d (ZFSet.mem_insert _ _)
  have dm : d ∈ N := pair_value_mem hn nd (cd d (ZFSet.mem_insert _ _) k hk)
  have ds : SmallSet N d := by
    refine ⟨D,nd,fd,fun x hx => ?_⟩
    have hy := ZFSet.mem_insert_of_mem d hx
    obtain ⟨i,hi⟩ := cover x hy
    exact ⟨i,cd _ hy _ hi⟩
  let values (i : ℕ) := asReal (applyGraph f (applyGraph C (nat i)))
  have mv : omegaGraph (fun i => real (values i)) ∈ M := by
    have t := (Term.param mc).app ((first M 0).num h) h (fun _ _ => fc)
    exact omegaGraph_of_term h (((Term.param mf).app t h (fun _ _ => v.func)).toReal h)
  have nv := (arrays_iff h hn same values).mp mv
  let R (x y : V) := ∃ i, Bases.cell i k ∈ E ∧ ZFSet.pair (nat i) x ∈ D ∧ real (values i) = y
  have test : Definable N (fun a : Env 2 => R (a 0) (a 1)) := by
    unfold R
    apply exNat hn
    have i := (first N 2).num hn
    have e : RealTerm N (fun _ : Env 3 => E) := Term.param ne
    have n : Number N (fun _ : Env 3 => k) := Term.param (nat_mem_model hn k)
    exact (FilterTest.digit (numbered hn i n) e).and
      (((Term.param nd).relation i (first N 1).weaken hn).and
        ((omegaReal hn nv i).eq (first N 0).weaken.weaken))
  obtain ⟨g,ng,eg⟩ := relation_set hn dm (reals_mem hn) (R := R) test
  have read (x : V) (hx : x ∈ d) (i : ℕ) (hi : F i = x) :
      ZFSet.pair x (real (values i)) ∈ f := by
    obtain ⟨y,hy,hit⟩ := v.total x hx
    obtain ⟨Y,_,rfl⟩ := mem_family_iff.mp hy
    unfold values
    rw [fc.apply_eq (cc x (ZFSet.mem_insert_of_mem d hx) i hi),
      v.func.apply_eq hit,asReal_real]
    exact hit
  have eq : g = f := by
    apply ZFSet.ext
    intro a
    rw [eg]
    constructor
    · rintro ⟨x,hx,y,_,⟨i,hi,hit,rfl⟩,rfl⟩
      have mem := (edge i k).mp hi
      rw [hk] at mem
      have idx := fd (cd _ (ZFSet.mem_insert_of_mem d mem) i rfl) hit
      exact read x hx i idx
    · intro ha
      obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (v.sub ha)
      obtain ⟨i,hi⟩ := cover x (ZFSet.mem_insert_of_mem d hx)
      rw [same] at hy
      exact ⟨x,hx,y,hy,⟨i,(edge i k).mpr (by rwa [hi,hk]),
        cd _ (ZFSet.mem_insert_of_mem d hx) _ hi,v.func (read x hx i hi) ha⟩,rfl⟩
  refine ⟨d,dm,f,eq ▸ ng,?_,rfl⟩
  rw [← same]
  exact ⟨v.ord,ds,v.func,v.sub,v.total⟩

theorem carrier_eq (h : TransitiveZF M) (hn : TransitiveZF N) (same : reals M = reals N) :
    (realSite h).carrier = (realSite hn).carrier := by
  apply ZFSet.ext
  intro z
  exact ((carrier_spec h (reals_mem h)).2 z).trans
    ((Iff.intro (Code.transfer h hn same) (Code.transfer hn h same.symm)).trans
      ((carrier_spec hn (reals_mem hn)).2 z).symm)

/-- The two small Lean types for the conditions may differ. The
isomorphism is the identity on the set-theoretic codes. -/
theorem absolute (h : TransitiveZF M) (hn : TransitiveZF N) (same : reals M = reals N) :
    (realSite h).carrier = (realSite hn).carrier ∧
    ∃ e : P M (family (reals M)) ≃o P N (family (reals N)),
      ∀ p, (e p).code = p.code := by
  have eq := carrier_eq h hn same
  have pick (p : P M (family (reals M))) :
      ∃ q : P N (family (reals N)), q.code = p.code := by
    apply (P.codes _).mp
    exact (show p.code ∈ (realSite hn).carrier from eq ▸ p.code_mem)
  choose f hf using pick
  have inj : Function.Injective f := fun i j hij =>
    P.inj ((hf i).symm.trans ((congrArg P.code hij).trans (hf j)))
  have onto : Function.Surjective f := by
    intro q
    have m : q.code ∈ (realSite h).carrier := eq.symm ▸ q.code_mem
    obtain ⟨p,hp⟩ := (P.codes _).mp m
    exact ⟨p,P.inj ((hf p).trans hp)⟩
  refine ⟨eq,⟨Equiv.ofBijective f ⟨inj,onto⟩,?_⟩,hf⟩
  intro i j
  change (f j).graph ⊆ (f i).graph ↔ j.graph ⊆ i.graph
  rw [P.graph,P.graph,hf,hf]
  rfl

theorem absolute_adjoins (h : TransitiveZF M) {U : Mixed.Family} (a : Adjoins M N U) :
    (realSite h).carrier = (realSite a.zf).carrier ∧
    ∃ e : P M (family (reals M)) ≃o P N (family (reals N)),
      ∀ p, (e p).code = p.code :=
  absolute h a.zf a.same

end Idempotent_Ultrafilters.Universe.SequenceSite
