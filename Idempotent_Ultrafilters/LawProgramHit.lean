module

public import Idempotent_Ultrafilters.LawProgramListing
public import Idempotent_Ultrafilters.LawBorelGeneric

/-!
# Pointwise interpretation of a program at a generic filter

The supremum of a sequence can have null inputs. Discard those
inputs before applying the generic interpretation of a supremum of
conditions. This makes each NOR gate correct at every generic filter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set Words Law.Orbit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

theorem System.hit_merge (d : System N W v R) (hm : N.Countable)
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

namespace Circuit.Program

variable (P : Program N) (d : System N W v R)

theorem tree_hit (hm : N.Countable) {G : Set d.stage.P} (gen : d.stage.site.GroundGeneric G)
    {i : ℕ} (op : 3 ≤ opcode P.raw i) (z : Law.Sample)
    (seed : ∀ n, z.1 (numbers.symm n) = true ↔ d.stage.Hit G (d.seed n))
    (ans : ∀ j, P.below i j → (z.2 j = true ↔ d.stage.Hit G (d.answer (P.gateLabel d j).val)))
    (m : ℕ) :
    (P.tree i).test (z,m) = true ↔
      d.stage.Hit G (row N (coords N d.H) (P.gateLabel d i).val m) := by
  have rowEq := ((P.result d).label P.inside (P.values_mem d) P.founded i).2 m
  change row N (coords N d.H) (P.gateLabel d i).val m = _ at rowEq
  rw [P.tree_test,test,decide_eq_true_eq,rowEq]
  suffices ∀ j, Relation.TransGen (edge P.raw) j i →
      (P.reads z j ↔ d.stage.Hit G (readAt (P.values d) j)) from
    this _ (.single ⟨le_trans (by decide : 2 ≤ 3) op,m,rfl⟩)
  intro j hj
  induction j using P.founded.induction with
  | h j ih =>
    rw [reads_eq,P.result d j,step]
    by_cases a : opcode P.raw j = 0
    · rw [ite_eq_left a,ite_eq_left a]
      have e := d.visible_empty.event
      exact iff_of_false id fun hit =>
        (hit.pos e).ne (e.2.volume_zero d.model d.stage.alg d.charge
          (fun _ => readAt_constant _ _)).symm
    rw [ite_eq_right a,ite_eq_right a]
    by_cases b : opcode P.raw j = 1
    · rw [ite_eq_left b,ite_eq_left b]
      exact seed _
    rw [ite_eq_right b,ite_eq_right b]
    by_cases c : opcode P.raw j = 2
    · have mx := inputs_mem d.model P.inside (P.values_mem d) j
      have ev (k) : d.stage.Event (readAt (inputs P.raw j (P.values d)) k) := by
        rw [input_at]
        exact (P.result d).event P.inside (P.values_mem d) P.founded _
      rw [ite_eq_left c,ite_eq_left c,d.stage.hit_compl gen (d.merge_least mx).1,
        d.hit_merge hm gen mx ev]
      apply not_congr
      apply exists_congr
      intro k
      rw [input_at]
      have e : edge P.raw (port P.raw j k) j := ⟨c.ge,k,rfl⟩
      exact ih _ e ((Relation.TransGen.single e).trans hj)
    rw [ite_eq_right c,ite_eq_right c]
    exact ans j ⟨hj,by omega⟩

end Circuit.Program

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
