module

public import Idempotent_Ultrafilters.LawRegularWeights
public import Idempotent_Ultrafilters.MassOptions
public import Idempotent_Ultrafilters.MassApproxStable
public import Idempotent_Ultrafilters.SampleBoardCode
public import Idempotent_Ultrafilters.SampleBoardRealize
public import Idempotent_Ultrafilters.SampleDiagramMass

/-! # Dyadic approximation from a decision board and a fair name -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Sample Rel.Profile Mass
open scoped Classical

variable {M W : Set V} {d : Space M} {N : SampleNames d.site} {D : Sample.Board N}

private theorem reports (D : Sample.Board N) {H} (hg : d.site.GroundGeneric H) :
    ∃ b R, D.diagram.Pass b (N.row H D.maskLabel) R (D.p ⁻¹' H) := by
  let b := Decidable.decide (∃ q ∈ H, d.site.code q ∈ D.positive)
  let R := {x | ∃ j m, Bases.cell j m = x ∧ D.agrees H j m}
  refine ⟨b,R,(Sample.Board.pass_iff d.model hg).mpr ⟨decide_eq_true_iff.symm,rfl,?_⟩⟩
  intro j m
  constructor
  · rintro ⟨j',m',e,a⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
    exact a
  · exact fun a => ⟨j,m,rfl,a⟩

theorem weighted_of_board (hc : InternalChoice M) (hm : M.Countable)
    (hw : TransitiveZF W) (cw : InternalChoice W) (sub : M ⊆ W) (ix : D.Indexed W)
    {t : ℕ → V} {w : Weights} (law : Realized d t w)
    (read : ∀ H, d.site.GroundGeneric H → ∀ n, d.Hit H (t n) ↔ n ∈ N.row H D.maskLabel)
    {A : Mixed.Family} (sign : ∀ H, d.site.GroundGeneric H → d.site.labels H ∈ W →
      ((∃ q ∈ H, d.site.code q ∈ D.positive) ↔ N.row H D.maskLabel ∈ A)) :
    Weighted W A w := by
  intro ε he
  obtain ⟨r,er⟩ := (tendsto_frac_one.eventually (gt_mem_nhds he)).exists
  obtain ⟨k,mk,hit⟩ := Space.deadlines hc hw (cw.dependentChoice hw) sub ix r
  let T := fun b i => D.diagram.Check b i (k i)
  have hd (b) : LocalTest W (T b) := (ix.coded d.model hw sub).local_test hw mk b
  have hf (b) : FiniteTest (T b) := D.diagram.finite_test k b
  refine ⟨fun b => projection W (T b),fun b => projection_closed hw cw (hd b) (hf b),?_,?_⟩
  · rintro b X ⟨_,R,_,U,mu,p⟩
    obtain ⟨hg,e,eq,_⟩ := Sample.Board.recover d.model
      (D := D) (Diagram.pass_of_checks (k := k) p)
    rw [eq,← sign _ hg (ix.labels_mem hw mu),e]
  · intro n
    obtain ⟨m,em⟩ := saturation hw cw hd hf n
    obtain ⟨u,hu,v,a⟩ := hit m
    choose V' ev wt see using law n
    refine ((sub_lt_sub_left er 1).trans v).trans_le ?_
    simp_rw [← wt]
    apply d.volume_le_cover hm hu V' _ ev
    intro H hg g
    obtain ⟨b,R,p⟩ := reports D hg
    obtain ⟨w,mw,aw⟩ := em b _ _ _ (fun i hi => Diagram.check_of_pass p (a H hg g i hi))
    exact ⟨w,mw,(see w H hg).mpr (fun i => (read H hg i.val).trans (aw i))⟩

theorem of_board (hc : InternalChoice M) (hm : M.Countable)
    (hw : TransitiveZF W) (cw : InternalChoice W) (sub : M ⊆ W) (ix : D.Indexed W)
    {t : ℕ → V} (fair : d.Fair t)
    (read : ∀ H, d.site.GroundGeneric H → ∀ n, d.Hit H (t n) ↔ n ∈ N.row H D.maskLabel)
    {A : Mixed.Family} (sign : ∀ H, d.site.GroundGeneric H → d.site.labels H ∈ W →
      ((∃ q ∈ H, d.site.code q ∈ D.positive) ↔ N.row H D.maskLabel ∈ A)) :
    Regular W A :=
  (weighted_uniform W A).mp (weighted_of_board hc hm hw cw sub ix fair read sign)

end Idempotent_Ultrafilters.Universe.Dyadic
