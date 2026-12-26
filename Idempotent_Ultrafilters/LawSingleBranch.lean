module

public import Idempotent_Ultrafilters.LawSingleRequest

/-! # Reflecting a compact observation while preserving all-label returns -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set Words Universe.Dyadic
open scoped Classical

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  (D : Board N) {s : ℕ → V} {K : Mixed.Family} {X : Set ℕ} {c : Word ≃ ℕ}
  {G : Set I} {z : Law.Sample}

theorem prefixes_iff (seed : ∀ i, z.1 (c.symm i) = true ↔ i ∈ N.row G D.maskLabel)
    (profile : ∀ i, z.2 i = true ↔ SampleNames.Hit S G N.yes (s i)) :
    z ∈ samples (weave c) K ↔ ∀ n, D.Prefixes s K G n := by
  have even (i) : i+i ∈ sampleCode (weave c) z ↔ i ∈ N.row G D.maskLabel := by
    rw [sampleCode_weave,SeedCode.zip_even]
    exact seed i
  have odd (i) : i+i+1 ∈ sampleCode (weave c) z ↔ SampleNames.Hit S G N.yes (s i) := by
    rw [sampleCode_weave,SeedCode.zip_odd]
    exact profile i
  rw [samples,mem_preimage,body,mem_iInter]
  constructor
  · intro e n
    obtain ⟨A,a,u⟩ := e (n+n)
    refine ⟨A,a,fun i hi => ?_⟩
    exact ⟨(even i).symm.trans (u ⟨i+i,by omega⟩).symm,
      (odd i).symm.trans (u ⟨i+i+1,by omega⟩).symm⟩
  intro e n
  obtain ⟨A,a,u⟩ := e n
  refine ⟨A,a,?_⟩
  intro i
  change i.val ∈ A ↔ i.val ∈ sampleCode (weave c) z
  obtain ⟨j,hj⟩ := i
  by_cases b : j%2 = 0
  · have q := ((u (j/2) (by omega)).1.symm).trans (even (j/2)).symm
    simpa only [show j/2 + j/2 = j by omega] using q
  · have q := ((u (j/2) (by omega)).2.symm).trans (odd (j/2)).symm
    simpa only [show j/2 + j/2 + 1 = j by omega] using q

theorem coded_observation (hw : TransitiveZF W) (hb : TransitiveZF B)
    (sub : B ⊆ W) (ms : omegaGraph s ∈ W) (mg : S.labels G ∈ W)
    (c : Word ≃ ℕ) :
    ∃ z : Law.Sample, sampleCode (weave c) z ∈ reals W ∧
      (∀ i, z.1 (c.symm i) = true ↔ i ∈ N.row G D.maskLabel) ∧
      ∀ i, z.2 i = true ↔ SampleNames.Hit S G N.yes (s i) := by
  have hit {A : V} (ma : A ∈ B) {x : Env 1 → V} (mx : Term W x) :
      Definable W fun v => SampleNames.Hit S G A (x v) := by
    simp only [SampleNames.hit_iff]
    apply Tower.bex hw (Term.param mg)
    exact (Term.param (sub ma)).relation (first W 1) mx.weaken hw
  have seed : N.row G D.maskLabel ∈ reals W :=
    (realAbstraction hw (fun _ : Env 0 => fun i => i ∈ N.row G D.maskLabel)
      (hit N.rows_mem ((Term.param (sub (hb.transitive N.labels_mem D.mask_mem))).pair
        ((first W 0).num hw) hw))).closed Fin.elim0 (fun i => Fin.elim0 i)
  have yes : {i | SampleNames.Hit S G N.yes (s i)} ∈ reals W :=
    (realAbstraction hw (fun _ : Env 0 => fun i => SampleNames.Hit S G N.yes (s i))
      (hit N.yes_mem (Diagonal.term hw ms ((first W 0).num hw)))).closed Fin.elim0
        (fun i => Fin.elim0 i)
  let p : Law.Sample := (fun w => Decidable.decide (c w ∈ N.row G D.maskLabel),
    fun i => Decidable.decide (SampleNames.Hit S G N.yes (s i)))
  have a (i) : p.1 (c.symm i) = true ↔ i ∈ N.row G D.maskLabel := by simp [p]
  have b (i) : p.2 i = true ↔ SampleNames.Hit S G N.yes (s i) := decide_eq_true_iff
  refine ⟨p,?_,a,b⟩
  rw [sampleCode_weave,show {i | p.1 (c.symm i) = true} = N.row G D.maskLabel from Set.ext a,
    show {i | p.2 i = true} = {i | SampleNames.Hit S G N.yes (s i)} from Set.ext b]
  exact SeedCode.zip_mem hw seed yes

variable {D}

theorem Indexed.compact_return (idx : D.Indexed W)
    (hb : TransitiveZF B) (hw : TransitiveZF W) (dc : DependentChoice W) (sub : B ⊆ W)
    (ms : omegaGraph s ∈ W) (es : ∀ i, s i ∈ N.labels)
    (mk : family K ∈ W) (mx : X ∈ reals W)
    (hg : S.GroundGeneric G) (hz : z ∈ samples (weave c) K)
    (seed : ∀ i, z.1 (c.symm i) = true ↔ i ∈ N.row G D.maskLabel)
    (profile : ∀ i, z.2 i = true ↔ SampleNames.Hit S G N.yes (s i))
    (ret : ∀ n, D.ReturnAt X G n) :
    ∃ H, S.GroundGeneric H ∧ S.labels H ∈ W ∧
      (∀ n, D.ReturnAt X H n) ∧
      ∃ t ∈ samples (weave c) K, sampleCode (weave c) t ∈ reals W ∧
        (∀ i, t.1 (c.symm i) = true ↔ i ∈ N.row H D.maskLabel) ∧
        ∀ i, t.2 i = true ↔ SampleNames.Hit S H N.yes (s i) := by
  have pref := (D.prefixes_iff seed profile).mp hz
  obtain ⟨H,gen,mh,e⟩ := idx.reflect_generic hb hw dc sub
    (Q := D.Ticket (S.rebase hb hw sub) s K X)
    (fun n x => D.ticket_def _ hw sub idx hb ms mk mx n x) hg
    (fun n => (D.ticket_iff hb hw sub es hg n).mpr ⟨pref n,ret n⟩)
  have good := fun i => (D.ticket_iff hb hw sub es gen i).mp (e i)
  obtain ⟨t,mt,a,b⟩ := D.coded_observation hw hb sub ms mh c
  exact ⟨H,gen,mh,fun n => (good n).2,t,(D.prefixes_iff a b).mpr fun i => (good i).1,mt,a,b⟩

end Idempotent_Ultrafilters.Universe.Sample.Board
