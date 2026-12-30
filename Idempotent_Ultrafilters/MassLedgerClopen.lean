module

public import Idempotent_Ultrafilters.MassLedgerFast
public import Idempotent_Ultrafilters.MassLedgerRetract
public import Idempotent_Ultrafilters.MassObserveFinite

/-! # Compiling finite event patterns using origin answers only -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V}

set_option synthInstance.maxSize 512

namespace Realization

open Circuit Words

variable {d : Model N} (z : Realization d) (u : Member d.B)

namespace Express

include u

theorem seed_bit (i : ℕ) : z.Express {y | z.raw y (.inl i) = true} := by
  obtain ⟨P,op,p⟩ := Program.atom d.model 1 i le_rfl
  refine ⟨P,∅,1,d.model.empty,(z.body_meaning u P d.model.empty 1).congr ?_⟩
  apply Eventually.of_forall
  intro y
  simp only [body,mem_ofPred_eq,P.reads_eq _ 1,op,p,Realization.seed,
    Equiv.apply_symm_apply,one_ne_zero,ite_false,ite_true]

theorem zero : z.Express ∅ := by
  obtain ⟨P,op,_⟩ := Program.atom d.model 0 0 (by decide)
  refine ⟨P,∅,1,d.model.empty,(z.body_meaning u P d.model.empty 1).congr ?_⟩
  exact Eventually.of_forall fun y => by simp only [body,mem_ofPred_eq,P.reads_eq _ 1,
    op,ite_true,notMem_empty]

theorem answer_bit (a : Member d.B) :
    z.Express {y | z.raw y (.inr (origin d.model,a)) = true} := by
  obtain ⟨P⟩ := Program.nonempty d.model
  have mb := constant_mem d.model (d.model.transitive d.mb a.property)
  refine ⟨P,_,0,mb,(z.body_meaning u P mb 0).congr ?_⟩
  apply Eventually.of_forall
  intro y
  have ge : 3 ≤ opcode P.raw 0 := P.root
  have m (i : ℕ) (hi : i < 3) : opcode P.raw 0 ≠ i := by omega
  simp only [body,mem_ofPred_eq,P.reads_eq _ 0,ite_eq_right (m 0 (by decide)),
    ite_eq_right (m 1 (by decide)),ite_eq_right (m 2 (by decide)),readAt_constant,
    answers,Syntax.lookup,dite_eq_left a.property]

theorem coord_bit {ν : ProbabilityMeasure (Signals N d.B)}
    (law : z.law.map z.raw = ν.map (flatten d.model)) {a : V} (ha : a ∈ coords N d.B) :
    z.Express {y | z.eval (constant (bit N (coords N d.B) a)) y = true} := by
  rcases mem_coords.mp ha with ⟨i,rfl⟩|⟨g,hg,t,ht,rfl⟩
  · exact seed_bit z u i
  refine (answer_bit z u ⟨t,ht⟩).congr ?_
  filter_upwards [z.flat_answer law ⟨g,hg⟩ ⟨t,ht⟩] with y e
  exact iff_of_eq (congrArg (· = true) e.symm)

omit u

variable {z} (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set d.Sample,
      (∀ i, z.Meaning (x i) (P i)) → (∀ i, z.Express (P i)) → z.Express (⋃ i, P i)ᶜ)

include nor

private theorem compl {A : Set (d.Sample)} (a : z.Express A) : z.Express Aᶜ := by
  obtain ⟨P,b₁,k,m₁,m⟩ := a
  simpa only [iUnion_const] using nor _ (constant_mem d.model m.event.1)
    (fun _ => A) (fun _ => m) (fun _ => ⟨P,b₁,k,m₁,m⟩)

private theorem union {A B : Set (d.Sample)} (a : z.Express A) (b : z.Express B) :
    z.Express (A ∪ B) := by
  obtain ⟨P,b₁,k,m₁,m⟩ := a
  obtain ⟨Q,b₂,j,m₂,n⟩ := b
  let x := fun i : ℕ => if i = 0 then
    d.output ∅ b₁ (Layout.Graft.Native.bank P d.model).raw (Layout.Graft.twice k) else
    d.output ∅ b₂ (Layout.Graft.Native.bank Q d.model).raw (Layout.Graft.twice j)
  let U := fun i : ℕ => if i = 0 then A else B
  have h := d.model
  have mx : omegaGraph x ∈ N := omegaGraph_of_term h
    (switch_term h ((first N 0).num h) 0 (Term.param m.event.1) (Term.param n.event.1))
  have q := nor x mx U (fun i => by
    by_cases e : i = 0
    · simpa only [x,U,ite_eq_left e] using m
    simpa only [x,U,ite_eq_right e] using n) (fun i => by
      unfold U
      split
      · exact ⟨P,b₁,k,m₁,m⟩
      exact ⟨Q,b₂,j,m₂,n⟩)
  have eq : (⋃ i, U i) = A ∪ B := by
    ext y
    rw [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hy⟩
      unfold U at hy
      split at hy
      · exact Or.inl hy
      exact Or.inr hy
    · exact fun e => e.elim (fun ha => ⟨0,ha⟩) (fun hb => ⟨1,hb⟩)
  simpa only [compl_compl,eq] using compl nor q

include u

private theorem finiteOr {ι : Type*} [Finite ι] {P : ι → d.Sample → Prop}
    (p : ∀ i, z.Express {y | P i y}) : z.Express {y | ∃ i, P i y} := by
  have a (F : Set ι) (fin : F.Finite) : z.Express {y | ∃ i ∈ F, P i y} := by
    induction F,fin using Set.Finite.induction_on with
    | empty => simpa using zero z u
    | @insert i s _ _ ih =>
      have eq : {y | ∃ j ∈ insert i s, P j y} = {y | P i y} ∪ {y | ∃ j ∈ s, P j y} := by
        ext y
        simp
      rw [eq]
      exact union nor (p i) ih
  simpa using a univ (Set.finite_univ)

private theorem finiteAnd {ι : Type*} [Finite ι] {P : ι → d.Sample → Prop}
    (p : ∀ i, z.Express {y | P i y}) : z.Express {y | ∀ i, P i y} := by
  have a := finiteOr u nor (P := fun i y => ¬ P i y) (fun i => compl nor (p i))
  have eq : {y | ∃ i, ¬ P i y}ᶜ = {y | ∀ i, P i y} := by ext; simp
  rw [← eq]
  exact compl nor a

/-- A finite pattern of already compiled bits is expressible, including
the case of no satisfying patterns. -/
theorem pattern {ι : Type*} [Finite ι] (f : d.Sample → ι → Bool)
    (p : ∀ i, z.Express {y | f y i = true}) (A : Set (ι → Bool)) :
    z.Express (f ⁻¹' A) := by
  have eq : f ⁻¹' A = {y | ∃ a : A, ∀ i, f y i = a.val i} := by
    ext y
    constructor
    · exact fun e => ⟨⟨_,e⟩,fun _ => rfl⟩
    rintro ⟨a,r⟩
    exact show f y ∈ A by rw [funext r]; exact a.property
  rw [eq]
  apply finiteOr u nor
  intro a
  apply finiteAnd u nor
  intro i
  cases e : a.val i
  · simpa using (show z.Express {y | ¬ f y i = true} from compl nor (p i))
  exact p i

end Express

/-- The support is a finite set of seed and translated answer coordinates.
The retracted law makes each translated answer an origin answer almost surely. -/
theorem express_clopen (z : Realization d) (u : Member d.B)
    {ν : ProbabilityMeasure (Signals N d.B)} (law : z.law.map z.raw = ν.map (flatten d.model))
    (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set d.Sample,
      (∀ i, z.Meaning (x i) (P i)) → (∀ i, z.Express (P i)) → z.Express (⋃ i, P i)ᶜ)
    {A : V} (ma : A ∈ d.stage.C) :
    ∃ Q, z.Meaning (constant A) Q ∧ z.Express Q := by
  obtain ⟨F,sub,fin,dep⟩ := finite_support d.model (coords_mem d.model d.mb)
    (show A ∈ active N d.B d.B from ma)
  have : Finite (Member F) := fin.to_subtype
  let f (y : d.Sample) (j : Member F) := z.eval (constant (bit N (coords N d.B) j.val)) y
  have cf : Continuous f := continuous_pi fun j => z.continuous_eval _
  have a (j : Member F) : j.val ∈ coords N d.B := (ZFSet.mem_inter.mp (sub j.property)).1
  have p (j : Member F) : z.Express {y | f y j = true} := Express.coord_bit z u law (a j)
  refine ⟨_,?_,Express.pattern u nor f p (System.patterns A F)⟩
  apply z.meaning_of_read (d.stage.constant_event ma)
    ((isClopen_discrete (System.patterns A F)).preimage cf)
  intro i x hx
  have b (j : Member F) : f (d.bits i x) j = true ↔ j.val ∈ x := by
    unfold f
    rw [z.eval_bits (d.bit_event (a j)),readAt_constant,mem_bit]
    exact and_iff_right hx
  rw [readAt_constant]
  constructor
  · rintro ⟨w,hw,e⟩
    refine (dep w (d.stage.alg.sub _ ma hw) x hx ?_).mp hw
    ext t
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    exact and_congr_left fun ht => (e ⟨t,ht⟩).symm.trans (b ⟨t,ht⟩)
  · exact fun e => ⟨x,e,b⟩

/-- Two layers of ground NOR gates recover the almost sure limit of a
summably accurate subsequence of the cylinder approximations. -/
theorem express (z : Realization d) (u : Member d.B)
    {ν : ProbabilityMeasure (Signals N d.B)} (law : z.law.map z.raw = ν.map (flatten d.model))
    (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set d.Sample,
      (∀ i, z.Meaning (x i) (P i)) → (∀ i, z.Express (P i)) → z.Express (⋃ i, P i)ᶜ)
    {s : V} (ev : d.stage.Event s) : z.Express {y | z.eval s y = true} :=
  Express.from_limit nor (z.meaning ev) fun i => z.express_clopen u law nor (ev.2.2.1 i)

theorem express_sample_clopen (z : Realization d) (u : Member d.B)
    {ν : ProbabilityMeasure (Signals N d.B)} (law : z.law.map z.raw = ν.map (flatten d.model))
    (nor : ∀ x : ℕ → V, omegaGraph x ∈ N → ∀ P : ℕ → Set d.Sample,
      (∀ i, z.Meaning (x i) (P i)) → (∀ i, z.Express (P i)) → z.Express (⋃ i, P i)ᶜ)
    {A : Set d.Sample} (ha : IsClopen A) : z.Express A := by
  obtain ⟨J,S,_,rfl⟩ := (mem_measurableCylinders _).mp (Law.Cube.clopen_cylinder ha)
  apply Express.pattern u nor J.restrict _ S
  intro i
  have e := (d.mem_events _).mp i.val.property
  apply (z.express u law nor e).congr
  exact Eventually.of_forall fun y => by rw [mem_ofPred_eq,z.eval_of_event e]; rfl

end Realization

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
