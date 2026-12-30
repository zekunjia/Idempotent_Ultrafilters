module

public import Idempotent_Ultrafilters.LawReindexTransfer
public import Idempotent_Ultrafilters.BasisStructureTests
public import Idempotent_Ultrafilters.MassStreamsSmall

/-! # The outer enumeration of all ground test programs

The well-foundedness test uses only sets in the smaller universe.
Testing all its nonempty subsets is sufficient by absoluteness of
minimal elements.  The outer enumeration includes every compiled
term code, regardless of the choice of Boolean codes for its tests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set Collapse Words

variable {M D N : Set V} {K : V} {G : Set (P K)}

namespace Program

private noncomputable def matrixOf (p : V) (i j : ℕ) := num (readAt (readAt p i) j)

private theorem matrixOf_code (f : ℕ → ℕ → ℕ) : matrixOf (code f) = f := by
  funext i j
  simp [matrixOf,code]

theorem raw_inj : Function.Injective (fun P : Program N => P.raw) := by
  rintro ⟨u,_,_,_⟩ ⟨v,_,_,_⟩ h
  have e : u = v := (matrixOf_code u).symm.trans
    ((congrArg matrixOf h).trans (matrixOf_code v))
  cases e
  rfl

private def Founded (N : Set V) (p : V) :=
  ∀ X ∈ reals N, (∃ i, i ∈ X) → ∃ i ∈ X, ∀ j ∈ X, ¬ edge p j i

private theorem absolute (h : TransitiveZF N) {p : V} (mp : p ∈ N)
    (hf : Founded N p) : WellFounded (edge p) := by
  let r := {n : ℕ | ∃ i j, Bases.cell i j = n ∧ edge p i j}
  have mr : r ∈ reals N := by
    refine (realAbstraction h (fun _ : Env 0 => fun n => n ∈ r) ?_).closed
      Fin.elim0 (fun i => Fin.elim0 i)
    apply exNat h
    apply exNat h
    have i := ((first N 1).num h).lift
    have j := (first N 2).num h
    exact (eqNat (numbered h i j) ((first N 0).num h).lift.lift).and
      (edge_def h (Term.param mp) i j)
  have eq : BasisStructure.edge r = edge p := by
    funext i j
    apply propext
    refine ⟨?_,fun e => ⟨i,j,rfl,e⟩⟩
    rintro ⟨a,b,e,q⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
    exact q
  rw [← eq,BasisStructure.founded_iff h mr |>.symm,BasisStructure.Founded,eq]
  exact hf

private theorem founded_def (h : TransitiveZF N) :
    Definable N fun v : Env 1 => Founded N (v 0) := by
  unfold Founded
  apply FilterTest.forallReal h
  have x := (first N 1).toReal h
  have i := (first N 2).num h
  apply (exNat h (fun z i => i ∈ asReal (z 0)) (FilterTest.digit i x.weaken)).imp
  apply exNat h
  apply (FilterTest.digit i x.weaken).and
  apply allNat h
  have j := (first N 3).num h
  exact (FilterTest.digit j x.weaken.weaken).imp
    (edge_def h (first N 0).weaken.weaken.weaken j i.lift).neg

/-- The set of valid internal programs, not a set of arbitrary external
sequences of internal instructions. -/
theorem library (h : TransitiveZF N) :
    ∃ A ∈ N, A ⊆ pool N ∧ ∀ p, p ∈ A ↔ ∃ P : Program N, P.raw = p := by
  have normal : Term N fun v : Env 1 => code (matrixOf (v 0)) := by
    unfold code
    apply Term.graph_by h
    apply Term.graph_by h
    exact (((first N 0).weaken.weaken.readAt ((first N 1).num h).lift h).readAt
      ((first N 2).num h) h).num h
  have root := Diagonal.le (a := fun _ => 3) (Term.param (nat_mem_model h 3))
    (opcode_term h (first N 0) (i := fun _ => 0) (Term.param (nat_mem_model h 0)))
  obtain ⟨A,mA,e⟩ := (((first N 0).eq normal).and (root.and (founded_def h))).separate h
    (pool_mem h)
  refine ⟨A,mA,fun _ a => ((e _).mp a).1,fun p => ?_⟩
  rw [e]
  constructor
  · rintro ⟨mp,eq,r,f⟩
    have inside := (mem_internalPower.mp mp).1
    have wf := absolute h inside f
    exact ⟨⟨matrixOf p,eq ▸ inside,by rwa [← eq],by rwa [← eq]⟩,eq.symm⟩
  rintro ⟨P,rfl⟩
  exact ⟨code_mem h P.inside,by rw [raw,matrixOf_code],P.root,
    fun X _ ne => P.founded.has_min X ne⟩

theorem atom (h : TransitiveZF N) (a n : ℕ) (ha : a ≤ 1) :
    ∃ P : Program N, opcode P.raw 1 = a ∧ port P.raw 1 0 = n := by
  let f := fun i j : ℕ => if i = 0 then (if j = 0 then 3 else 1)
    else if j = 0 then a else n
  have m : code f ∈ N := by
    apply omegaGraph_of_term h
    apply Term.graph_by h
    have i := ((first N 0).num h).lift
    have j := (first N 1).num h
    have t := switch_term h i 0
      (switch_term h j 0 (Term.param (nat_mem_model h 3)) (Term.param (nat_mem_model h 1)))
      (switch_term h j 0 (Term.param (nat_mem_model h a)) (Term.param (nat_mem_model h n)))
    simpa only [f,apply_ite nat] using t
  have op (i) : opcode (code f) i = if i = 0 then 3 else a := by simp [opcode,Circuit.code,f]
  have wf : WellFounded (edge (code f)) := by
    refine Subrelation.wf (r := fun i j : ℕ => (if i = 0 then 1 else 0 : ℕ) <
      (if j = 0 then 1 else 0 : ℕ)) ?_
      (InvImage.wf (fun i : ℕ => if i = 0 then 1 else 0 : ℕ → ℕ) wellFounded_lt)
    rintro _ j ⟨b,k,rfl⟩
    rw [op] at b
    split at b
    · subst j
      simp [port,Circuit.code,f]
    omega
  exact ⟨⟨f,m,wf,by simp [op]⟩,by simp [Program.raw,op],by simp [Program.raw,port,Circuit.code,f]⟩

theorem nonempty (h : TransitiveZF N) : Nonempty (Program N) := by
  obtain ⟨P,_⟩ := atom h 0 0 (by decide)
  exact ⟨P⟩

theorem enumerate (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
    (cn : InternalChoice N) :
    ∃ f : ℕ → Program N, omegaGraph (fun i => (f i).raw) ∈ (site h e.height).ext G ∧
      Function.Surjective f := by
  let W := (site h e.height).ext G
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  obtain ⟨A,ma,_,ok⟩ := library m.zf
  let B := sequences N ZFSet.omega
  have mb : B ∈ N := sequences_mem m.zf m.zf.infinity
  have sb : SmallSet W B := small_streams e h hc hg m cn m.zf.infinity (SmallSet.omega hw)
    (fun _ a => mem_sequences.mp a)
  have sa : SmallSet W A := by
    apply small_streams e h hc hg m cn mb sb
    intro p hp
    obtain ⟨P,rfl⟩ := (ok p).mp hp
    refine ⟨P.inside,congrArg omegaGraph (funext fun i => by simp [raw,code]),fun i => ?_⟩
    have t := (Term.param (n := 0) P.inside).readAt (i := fun _ => i)
      (Term.param (nat_mem_model m.zf i))
      m.zf
    refine mem_sequences.mpr ⟨t.closed Fin.elim0 (fun i => Fin.elim0 i),?_⟩
    simp only [raw,code,readAt_graph]
    exact ⟨congrArg omegaGraph (funext fun j => by simp),fun _ => nat_mem_omega _⟩
  obtain ⟨P⟩ := nonempty m.zf
  obtain ⟨u,mu,hu,onto⟩ := sa.listing hw dc (m.sub hg ma) ((ok P.raw).mpr ⟨P,rfl⟩)
  choose f eq using fun i => (ok _).mp (hu i)
  refine ⟨f,by simpa only [eq,show (fun i => u i) = u by rfl] using mu,fun Q => ?_⟩
  obtain ⟨i,hi⟩ := onto Q.raw ((ok Q.raw).mpr ⟨Q,rfl⟩)
  exact ⟨i,raw_inj ((eq i).trans hi)⟩

end Program

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
