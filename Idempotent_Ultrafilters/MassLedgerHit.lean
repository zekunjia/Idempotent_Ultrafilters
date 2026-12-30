module

public import Idempotent_Ultrafilters.MassLedgerMeaning
public import Idempotent_Ultrafilters.MassLedgerAction
public import Idempotent_Ultrafilters.MassLedgerSpaceLaw
public import Idempotent_Ultrafilters.MassHit

/-! # Pointwise reading of ledger tests along generic filters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

/-- Null streams are not conditions; intersect the internal family with
the forcing carrier before interpreting its least upper bound. -/
theorem hit_merge (d : Model N) (hm : N.Countable)
    {G : Set d.stage.P} (gen : d.stage.site.GroundGeneric G)
    {x : V} (mx : x ∈ N) (ev : ∀ j, d.stage.Event (readAt x j)) :
    d.stage.Hit G (d.merge x) ↔ ∃ j, d.stage.Hit G (readAt x j) := by
  let A := d.parts x ∩ d.stage.site.carrier
  have mp := (d.parts_term (Term.param mx)).closed Fin.elim0 (fun i => Fin.elim0 i)
  have ma : A ∈ N := ((Term.param mp).intersection (Term.param d.stage.site.inside)
    d.model).closed Fin.elim0 (fun i => Fin.elim0 i)
  have sub : A ⊆ d.stage.site.carrier := fun _ m => (ZFSet.mem_inter.mp m).2
  have orig := d.merge_least mx
  have least : d.stage.Least A (d.merge x) := by
    refine ⟨orig.1,fun _ m => orig.2.1 _ (ZFSet.mem_inter.mp m).1,fun t et ut => ?_⟩
    apply orig.2.2 _ et
    intro s ms
    have es := d.part_event ms
    apply (d.stage.below_iff_hits hm es et).mpr
    intro H _ hit
    obtain ⟨p,ep⟩ := d.stage.of_stream es.1 es.2 (hit.pos es)
    have m : s ∈ A := ZFSet.mem_inter.mpr ⟨ms,(d.stage.site.elements _).mpr ⟨p,ep⟩⟩
    exact hit.mono es et (ut _ m)
  constructor
  · intro hit
    obtain ⟨p,hp,pa⟩ := (d.stage.hit_least ma sub least gen).mp hit
    obtain ⟨j,ej⟩ := (ZFSet.mem_sep.mp (ZFSet.mem_inter.mp pa).1).2
    exact ⟨j,ej.symm ▸ (d.stage.hit_code gen p).mpr hp⟩
  rintro ⟨j,hj⟩
  exact hj.mono (ev j) orig.1 (orig.2.1 _ (ZFSet.mem_sep.mpr
    ⟨(d.mem_events _).mpr (ev j),j,rfl⟩))

theorem hit_test (d : Model N) (hm : N.Countable) (q : Syntax N d.B)
    {G : Set d.stage.P} (gen : d.stage.site.GroundGeneric G) (x : Signals N d.B)
    (seed : ∀ i, x (.inl i) = true ↔ d.stage.Hit G (d.atom (nat i)))
    (ans : ∀ t : Member d.B, x (.inr (origin d.model,t)) = true ↔
      d.stage.Hit G (d.atom (ZFSet.pair ∅ t.val)))
    (t : Member d.B) (m : ℕ) : q.test (origin d.model) t m x = true ↔
      d.stage.Hit G (d.test q (ZFSet.pair ∅ t.val) m) := by
  let z := d.realize hm
  let P := q.program t
  have mb := (q.input_term (Term.param (d.model.transitive d.mb t.property))).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨u,mu,e⟩ := d.solution d.model.empty mb P.inside P.founded
  have ev (i) := (z.at_gate q (origin d.model) t mu e i).event
  have empty : ¬d.stage.Hit G (constant ∅) := by
    have a := z.meaning_empty.event
    exact fun hit => (hit.pos a).ne
      (a.2.volume_zero d.model d.stage.alg d.charge (fun _ => readAt_constant _ _)).symm
  have lookup (a : V) : Syntax.lookup (origin d.model) x a = true ↔ d.stage.Hit G (d.answer ∅ a) := by
    by_cases b : a ∈ d.B
    · rw [Syntax.lookup,answer,dite_eq_left b,ite_eq_left b]
      exact ans ⟨a,b⟩
    simp [Syntax.lookup,answer,b,empty]
  simp only [Model.test,leftPart_pair,rightPart_pair,← q.program_eq t,Syntax.test,decide_eq_true_eq]
  rw [d.output_eq d.model.empty mb P.inside P.founded mu e _ (ev _)]
  suffices ∀ i, P.reads (q.arguments (origin d.model) t x) i ↔ d.stage.Hit G (readAt u i)
    from this _
  intro i
  induction i using P.founded.induction with
  | h i ih =>
    rw [Program.reads_eq,e i,step]
    by_cases a : opcode P.raw i = 0
    · rw [ite_eq_left a,ite_eq_left a]
      exact iff_of_false id empty
    rw [ite_eq_right a,ite_eq_right a]
    by_cases b : opcode P.raw i = 1
    · rw [ite_eq_left b,ite_eq_left b]
      simp only [Syntax.arguments,Equiv.apply_symm_apply,Syntax.shifted_origin,
        flip,ZFSet.notMem_empty,ite_false]
      exact seed _
    rw [ite_eq_right b,ite_eq_right b]
    by_cases c : opcode P.raw i = 2
    · have mv := inputs_mem d.model P.inside mu i
      have events (j) : d.stage.Event (readAt (inputs P.raw i u) j) := by
        rw [input_at]
        exact ev _
      rw [ite_eq_left c,ite_eq_left c,d.stage.hit_compl gen (d.merge_least mv).1,
        d.hit_merge hm gen mv events]
      apply not_congr
      apply exists_congr
      intro j
      rw [input_at]
      exact ih _ ⟨c.ge,j,rfl⟩
    rw [ite_eq_right c,ite_eq_right c]
    exact lookup _

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model
