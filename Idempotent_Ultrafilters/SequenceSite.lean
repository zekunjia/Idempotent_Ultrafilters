module

public import Idempotent_Ultrafilters.UniverseHeredCode
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.RawGather

/-!
# End extension of countable sequences

A condition consists of a countable ordinal and the graph of a total
function from that ordinal into the alphabet. No injectivity condition
is imposed. All graphs are in the ground universe, which supplies the
enumeration witnessing countability of each domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SequenceSite

open ForcingName

variable {M : Set V} {A d f : V}

structure Valid (M : Set V) (A d f : V) : Prop where
  ord : d.IsOrdinal
  small : SmallSet M d
  func : Functional f
  sub : f ⊆ ZFSet.prod d A
  total : ∀ i ∈ d, ∃ a ∈ A, ZFSet.pair i a ∈ f

theorem valid_def (h : TransitiveZF M) (ma : A ∈ M) {k : ℕ} {d f : Env k → V}
    (td : Term M d) (tf : Term M f) :
    Definable M fun v => Valid M A (d v) (f v) := by
  have total : Definable M fun v => ∀ i ∈ d v, ∃ a ∈ A, ZFSet.pair i a ∈ f v := by
    apply Tower.ball h td
    apply Tower.bex h (Term.param ma)
    exact tf.weaken.weaken.relation (first M k).weaken (first M (k+1)) h
  apply ((Hierarchy.ordinal_def h td).and ((small_def h td).and ((functional_def h tf).and
    ((Tower.sub h tf (td.product (Term.param ma) h)).and total)))).congr
  exact fun _ _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun v => ⟨v.ord,v.small,v.func,v.sub,v.total⟩⟩

def Code (M : Set V) (A p : V) : Prop :=
  ∃ d ∈ M, ∃ f ∈ M, Valid M A d f ∧ ZFSet.pair d f = p

/-- The class of hereditarily countable objects bounds the sequence
lengths without any assumption of choice. -/
theorem bounded (h : TransitiveZF M) (ma : A ∈ M) :
    ∃ C ∈ M, ∀ p, p ∈ C ↔ Code M A p := by
  obtain ⟨H,mh,her⟩ := hered_set h
  have prod := ((Term.param mh).product (Term.param ma) h).closed Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨C,mc,ec⟩ := relation_set h mh (internalPower_mem h prod) (R := Valid M A)
    (valid_def h ma (first M 1) (first M 0).weaken)
  refine ⟨C,mc,fun p => (ec p).trans ?_⟩
  constructor
  · rintro ⟨D,mD,g,mg,v,e⟩
    exact ⟨D,h.transitive mh mD,g,(mem_internalPower.mp mg).1,v,e⟩
  · rintro ⟨D,mD,g,mg,v,e⟩
    have hd := HeredSmall.of_subset h mD mD v.small v.ord.isTransitive (subset_refl _)
    refine ⟨D,(her D).mpr hd,g,mem_internalPower.mpr ⟨mg,?_⟩,v,e⟩
    intro z hz
    obtain ⟨i,hi,a,ha,rfl⟩ := ZFSet.mem_prod.mp (v.sub hz)
    exact ZFSet.pair_mem_prod.mpr ⟨(her i).mpr (hd.down hi),ha⟩

open scoped Classical in
noncomputable def carrier (M : Set V) (A : V) : V :=
  if t : TransitiveZF M ∧ A ∈ M then (bounded t.1 t.2).choose else ∅

theorem carrier_spec (h : TransitiveZF M) (ma : A ∈ M) :
    carrier M A ∈ M ∧ ∀ p, p ∈ carrier M A ↔ Code M A p := by
  rw [carrier,dite_eq_left (show TransitiveZF M ∧ A ∈ M from ⟨h,ma⟩)]
  exact (bounded h ma).choose_spec

def P (M : Set V) (A : V) : Type := Shrink.{0} ↥(carrier M A)

namespace P

noncomputable def code (p : P M A) : V := ((equivShrink.{0} ↥(carrier M A)).symm p).val

theorem code_mem (p : P M A) : p.code ∈ carrier M A :=
  ((equivShrink.{0} ↥(carrier M A)).symm p).property

theorem inj : Function.Injective (code (M := M) (A := A)) :=
  fun _ _ e => (equivShrink.{0} ↥(carrier M A)).symm.injective (Subtype.ext e)

theorem codes (z : V) : z ∈ carrier M A ↔ ∃ p : P M A, p.code = z := by
  constructor
  · intro hz
    exact ⟨(equivShrink.{0} ↥(carrier M A)) ⟨z,hz⟩,by simp [code]⟩
  · rintro ⟨p,rfl⟩
    exact p.code_mem

noncomputable def length (p : P M A) := leftPart p.code

noncomputable def graph (p : P M A) := rightPart p.code

theorem spec (p : P M A) (h : TransitiveZF M) (ma : A ∈ M) :
    p.length ∈ M ∧ p.graph ∈ M ∧ Valid M A p.length p.graph ∧
      ZFSet.pair p.length p.graph = p.code := by
  obtain ⟨d,md,f,mf,v,e⟩ := ((carrier_spec h ma).2 _).mp p.code_mem
  simp only [length,graph,← e,leftPart_pair,rightPart_pair]
  exact ⟨md,mf,v,trivial⟩

theorem valid (p : P M A) (h : TransitiveZF M) (ma : A ∈ M) :
    Valid M A p.length p.graph := (p.spec h ma).2.2.1

theorem realize (h : TransitiveZF M) (ma : A ∈ M) (md : d ∈ M) (mf : f ∈ M)
    (v : Valid M A d f) : ∃ p : P M A, p.length = d ∧ p.graph = f := by
  obtain ⟨p,e⟩ := (codes _).mp (((carrier_spec h ma).2 _).mpr ⟨d,md,f,mf,v,rfl⟩)
  exact ⟨p,by rw [length,e,leftPart_pair],by rw [graph,e,rightPart_pair]⟩

instance : Preorder (P M A) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := subset_refl _
  le_trans _ _ _ u v := fun _ e => u (v e)

theorem le_iff {p q : P M A} : p ≤ q ↔ q.graph ⊆ p.graph := Iff.rfl

theorem length_mono (h : TransitiveZF M) (ma : A ∈ M) {p q : P M A}
    (e : p ≤ q) : q.length ⊆ p.length := by
  intro i hi
  obtain ⟨a,_,ea⟩ := (q.valid h ma).total i hi
  exact (ZFSet.pair_mem_prod.mp ((p.valid h ma).sub (le_iff.mp e ea))).1

end P

noncomputable def site (h : TransitiveZF M) (ma : A ∈ M) : Site M (P M A) where
  carrier := carrier M A
  code := P.code
  inj := P.inj
  inside := (carrier_spec h ma).1
  elements := P.codes
  refines u v := rightPart v ⊆ rightPart u
  law _ _ := Iff.rfl
  test := fun tx ty => Tower.sub h (ty.rightPart h) (tx.rightPart h)

theorem nonempty (h : TransitiveZF M) (ma : A ∈ M) : Nonempty (P M A) := by
  have v : Valid M A ∅ ∅ := ⟨ZFSet.isOrdinal_empty,SmallSet.empty h,
    fun _ _ _ e => (ZFSet.notMem_empty _ e).elim,ZFSet.empty_subset _,
    fun _ e => (ZFSet.notMem_empty _ e).elim⟩
  obtain ⟨p,_⟩ := P.realize h ma h.empty h.empty v
  exact ⟨p⟩

end Idempotent_Ultrafilters.Universe.SequenceSite
