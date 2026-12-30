module

public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.RawOrdinals
public import Idempotent_Ultrafilters.UniverseSetTerms

/-!
# Coding a real together with a countable stage

A code has three tracks: a real, the domain of a partial enumeration,
and the pullback of membership along that enumeration. The enumeration
need not be one-to-one. The domain track distinguishes an unused index
from one naming the empty ordinal, and allows the stage itself to be zero.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Bases

variable {M : Set V} {k : ℕ}

namespace StageCode

def active (c g : V) : Set ℕ :=
  {i | ∃ x ∈ c, ZFSet.pair (nat i) x ∈ g}

def edges (c g : V) : Set ℕ :=
  {n | ∃ i j, cell i j = n ∧ ∃ x ∈ c, ∃ y ∈ c,
    ZFSet.pair (nat i) x ∈ g ∧ ZFSet.pair (nat j) y ∈ g ∧ x ∈ y}

def pack (c g : V) (r : Set ℕ) : Set ℕ :=
  {n | ∃ i, (cell 0 i = n ∧ i ∈ r) ∨ (cell 1 i = n ∧ i ∈ active c g) ∨
    (cell 2 i = n ∧ i ∈ edges c g)}

theorem tracks (c g : V) (r : Set ℕ) (j i : ℕ) :
    cell j i ∈ pack c g r ↔ (0 = j ∧ i ∈ r) ∨ (1 = j ∧ i ∈ active c g) ∨
      (2 = j ∧ i ∈ edges c g) := by
  have e (a b : ℕ) : cell a b = cell j i ↔ a = j ∧ b = i :=
    ⟨cell_injective,fun ⟨x,y⟩ => by rw [x,y]⟩
  simp only [pack,Set.mem_ofPred_eq,e]
  constructor
  · rintro ⟨_,⟨⟨u,rfl⟩,t⟩|⟨⟨u,rfl⟩,t⟩|⟨⟨u,rfl⟩,t⟩⟩
    · exact Or.inl ⟨u,t⟩
    · exact Or.inr (Or.inl ⟨u,t⟩)
    · exact Or.inr (Or.inr ⟨u,t⟩)
  · rintro (⟨u,t⟩|⟨u,t⟩|⟨u,t⟩)
    · exact ⟨i,Or.inl ⟨⟨u,rfl⟩,t⟩⟩
    · exact ⟨i,Or.inr (Or.inl ⟨⟨u,rfl⟩,t⟩)⟩
    · exact ⟨i,Or.inr (Or.inr ⟨⟨u,rfl⟩,t⟩)⟩

variable {c g : Env k → V} {r : Env k → Set ℕ}

theorem active_term (h : TransitiveZF M) (hc : Term M c) (hg : Term M g) :
    RealTerm M fun v => active (c v) (g v) := by
  apply realAbstraction h (fun v i => ∃ x ∈ c v, ZFSet.pair (nat i) x ∈ g v)
  apply bex h hc.weaken
  exact hg.weaken.weaken.relation ((first M k).num h).lift (first M (k+1)) h

theorem edges_term (h : TransitiveZF M) (hc : Term M c) (hg : Term M g) :
    RealTerm M fun v => edges (c v) (g v) := by
  apply realAbstraction h (fun v n => n ∈ edges (c v) (g v))
  apply exNat h
  apply exNat h
  have i := ((first M (k+1)).num h).lift
  have j := (first M (k+2)).num h
  apply (eqNat (numbered h i j) ((first M k).num h).lift.lift).and
  apply bex h hc.weaken.weaken.weaken
  apply bex h hc.weaken.weaken.weaken.weaken
  have x := (first M (k+3)).weaken
  have y := first M (k+4)
  have t := hg.weaken.weaken.weaken.weaken.weaken
  exact (t.relation i.lift.lift x h).and ((t.relation j.lift.lift y h).and (x.mem y))

theorem pack_term (h : TransitiveZF M) (hc : Term M c) (hg : Term M g) (hr : RealTerm M r) :
    RealTerm M fun v => pack (c v) (g v) (r v) := by
  apply realAbstraction h (fun v n => n ∈ pack (c v) (g v) (r v))
  apply exNat h
  have n := ((first M k).num h).lift
  have i := (first M (k+1)).num h
  have e (a : ℕ) := eqNat (numbered h (a := fun _ => a) (Term.param (nat_mem_model h a)) i) n
  have d := active_term h hc hg
  have b := edges_term h hc hg
  exact ((e 0).and (FilterTest.digit i hr.weaken.weaken)).or
    (((e 1).and (FilterTest.digit i d.weaken.weaken)).or
      ((e 2).and (FilterTest.digit i b.weaken.weaken)))

end StageCode

/-- A real together with the ordinal stage and its actual enumeration.
Only the four membership fields depend on the model. -/
structure Payload (M : Set V) (z : Set ℕ) (c g : V) (r : Set ℕ) : Prop where
  mz : z ∈ reals M
  mc : c ∈ M
  mg : g ∈ M
  mr : r ∈ reals M
  ord : c.IsOrdinal
  func : Functional g
  sub : g ⊆ ZFSet.prod ZFSet.omega c
  cover : ∀ x ∈ c, ∃ i : ℕ, ZFSet.pair (nat i) x ∈ g
  code : z = StageCode.pack c g r

theorem payload_def (h : TransitiveZF M) {z r : Env k → Set ℕ} {c g : Env k → V}
    (hz : RealTerm M z) (hc : Term M c) (hg : Term M g) (hr : RealTerm M r) :
    Definable M fun v => Payload M (z v) (c v) (g v) (r v) := by
  have cov : Definable M fun v => ∀ x ∈ c v, ∃ i : ℕ, ZFSet.pair (nat i) x ∈ g v := by
    apply ball h hc
    apply exNat h
    exact hg.weaken.weaken.relation ((first M (k+1)).num h) (first M k).weaken h
  have code := (hz.eq (StageCode.pack_term h hc hg hr)).congr fun _ _ => real_inj.eq_iff
  apply ((Hierarchy.ordinal_def h hc).and ((functional_def h hg).and
    ((Tower.sub h hg ((Term.param h.infinity).product hc h)).and (cov.and code)))).congr
  exact fun v hv => ⟨fun ⟨o,f,s,d,e⟩ => ⟨hz.closed v hv,hc.closed v hv,hg.closed v hv,
    hr.closed v hv,o,f,s,d,e⟩,fun a => ⟨a.ord,a.func,a.sub,a.cover,a.code⟩⟩

theorem payload_exists (h : TransitiveZF M) {c : V} {r : Set ℕ} (mc : c ∈ M)
    (o : c.IsOrdinal) (s : SmallSet M c) (mr : r ∈ reals M) :
    ∃ z ∈ reals M, ∃ g ∈ M, Payload M z c g r := by
  obtain ⟨f,mf,fn,cover⟩ := s
  let g := f ∩ ZFSet.prod ZFSet.omega c
  have mg : g ∈ M := ((Term.param mf).intersection
    ((Term.param h.infinity).product (Term.param mc) h) h).closed Fin.elim0 (fun i => Fin.elim0 i)
  have mz : StageCode.pack c g r ∈ reals M :=
    (StageCode.pack_term h (Term.param mc) (Term.param mg) (r := fun _ => r)
      (Term.param mr)).closed Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨_,mz,g,mg,mz,mc,mg,mr,o,?_,?_,?_,rfl⟩
  · exact fun _ _ _ ha hb => fn (ZFSet.mem_inter.mp ha).1 (ZFSet.mem_inter.mp hb).1
  · exact fun _ ha => (ZFSet.mem_inter.mp ha).2
  · intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨i,ZFSet.mem_inter.mpr ⟨hi,ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega i,hx⟩⟩⟩

end Idempotent_Ultrafilters.Universe.Tower
