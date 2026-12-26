module

public import Idempotent_Ultrafilters.RawOpenLogic
public import Idempotent_Ultrafilters.RawOpenQuant

/-!
# An open test for idempotence of a family read from a name

A second application of the membership test needs a real describing all
the first applications. In a generic extension this trace is obtained by
separation on ω. Preservation of the reals allows the trace to be chosen
among ground reals, where the tests quantify.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem readTrace_mem (h : TransitiveZF M) (hc : DependentChoice M)
    {x : V} (hx : x ∈ M) {G : Set (Reservoir M)} (hg : Generic G)
    {A : Set ℕ} (ha : A ∈ reals M) :
    {n | {m | m + n ∈ A} ∈ readFamily h x G} ∈ reals M := by
  have adj := hg.adjoins h hc
  let N := (reservoirSite h).ext G
  have a : RealTerm N (fun _ : Env 0 => A) := Term.param (adj.includes (mem_reals.mp ha))
  have hv : (reservoirSite h).value G x ∈ N := (Site.mem_ext _ _ _).mpr ⟨x,hx,rfl⟩
  rw [adj.same]
  exact (reads adj.zf a (Term.param hv)).closed Fin.elim0 (fun i => Fin.elim0 i)

private theorem trace_witness (h : TransitiveZF M) (hc : DependentChoice M)
    {x : V} (hx : x ∈ M) {G : Set (Reservoir M)} (hg : Generic G)
    {A : Set ℕ} (ha : A ∈ reals M) :
    (∃ B ∈ reals M, B ∈ readFamily h x G ∧
      ∀ n, n ∈ B ↔ {m | m + n ∈ A} ∈ readFamily h x G) ↔
      {n | {m | m + n ∈ A} ∈ readFamily h x G} ∈ readFamily h x G := by
  constructor
  · rintro ⟨B,_,hb,e⟩
    have eq : B = {n | {m | m + n ∈ A} ∈ readFamily h x G} := Set.ext e
    rwa [← eq]
  · exact fun he => ⟨_,readTrace_mem h hc hx hg ha,he,fun _ => Iff.rfl⟩

theorem test_idem (h : TransitiveZF M) (hc : DependentChoice M)
    {x : V} (hx : x ∈ M) {k : ℕ} :
    OpenTest M (fun (_ : Env k) G => Mixed.IdempotentOn (reals M) (readFamily h x G)) := by
  have hd : OpenTest M fun (_ : Env k) G =>
      ∀ A ∈ reals M, A ∈ readFamily h x G ↔
        ∃ B ∈ reals M, B ∈ readFamily h x G ∧
          ∀ n, n ∈ B ↔ {m | m + n ∈ A} ∈ readFamily h x G := by
    apply OpenTest.allReal h
    have a := (first M k).toReal h
    refine (OpenTest.read h hx a).iff ?_ h
    apply OpenTest.exReal h
    have b := (first M (k+1)).toReal h
    refine (OpenTest.read h hx b).and ?_ h
    apply OpenTest.allNat h
    have i := (first M (k+2)).num h
    exact (OpenTest.const (FilterTest.digit i b.weaken)).iff
      (OpenTest.read h hx (shifted h a.weaken.weaken i)) h
  apply hd.congr
  intro _ _ G hg
  unfold Mixed.IdempotentOn
  exact forall_congr' fun A => forall_congr' fun ha =>
    iff_congr Iff.rfl (trace_witness h hc hx hg ha)

end Idempotent_Ultrafilters.Universe
