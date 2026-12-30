module

public import Idempotent_Ultrafilters.MassLedgerSyntax
public import Idempotent_Ultrafilters.MassLedgerSpaceRaw

/-! # Reading ground cylinders from the coordinate choices of a generic -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model

open ForcingName Set

variable {N W : Set V} (d : Model N) {G : Set d.stage.P} {s A y : V}

/-- Even when the full assignment is external, each finite pattern of
the generic is realized inside any event hit by the generic. -/
private theorem match_finite (hg : d.stage.site.GroundGeneric G)
    (e : d.stage.Event s) (hit : d.stage.Hit G s)
    {F : Set V} (fin : F.Finite) (sub : ∀ a ∈ F, a ∈ coords N d.B) :
    ∃ i, ∃ x ∈ readAt s i, ∀ a ∈ F, a ∈ x ↔ d.stage.Hit G (d.atom a) := by
  induction F, fin using Set.Finite.induction_on generalizing s with
  | empty =>
    by_contra no
    apply (hit.pos e).ne
    symm
    apply e.2.volume_zero d.model d.stage.alg d.charge
    intro i
    ext x
    exact iff_of_false (fun hx => no ⟨i,x,hx,by simp⟩) (ZFSet.notMem_empty x)
  | @insert a F _ _ ih =>
    have ea : d.stage.Event (d.atom a) := d.bit_event (sub a (mem_insert _ _))
    have sf : ∀ b ∈ F, b ∈ coords N d.B := fun b hb => sub b (mem_insert_of_mem _ hb)
    by_cases ha : d.stage.Hit G (d.atom a)
    · obtain ⟨i,x,hx,ok⟩ := ih (e.meet ea) ((d.stage.hit_meet hg e ea).mpr ⟨hit,ha⟩) sf
      rw [readAt_meet,ZFSet.mem_inter,atom,readAt_constant,mem_bit] at hx
      refine ⟨i,x,hx.1,?_⟩
      rw [Set.forall_mem_insert]
      exact ⟨iff_of_true hx.2.2 ha,ok⟩
    · obtain ⟨i,x,hx,ok⟩ := ih (e.diff ea) ((d.stage.hit_diff hg e ea).mpr ⟨hit,ha⟩) sf
      rw [readAt_diff,ZFSet.mem_sdiff,atom,readAt_constant,mem_bit] at hx
      refine ⟨i,x,hx.1,?_⟩
      rw [Set.forall_mem_insert]
      exact ⟨iff_of_false (fun ax => hx.2 ⟨d.stage.alg.sub _ (e.2.2.1 i) hx.1,ax⟩) ha,ok⟩

/-- A finite restriction is compared to a ground point, without requiring
the entire assignment to belong to the ground point space. -/
def Accepts (y A : V) :=
  ∃ F ∈ d.stage.X, FiniteV F ∧ Depends d.stage.X F A ∧ ∃ x ∈ A, x ∩ F = y ∩ F

theorem accepts_def (h : TransitiveZF W) (inc : N ⊆ W) (my : y ∈ W)
    {k} {a : Env k → V} (ha : Term W a) :
    Definable W fun v => d.Accepts y (a v) := by
  have x : Term W (fun _ : Env k => d.stage.X) := Term.param (inc d.stage.alg.space)
  apply Tower.bex h x
  have f := first W k
  apply (finiteV_def h f).and
  apply (depends_def h x.weaken f ha.weaken).and
  apply Tower.bex h ha.weaken
  exact ((first W (k+1)).intersection f.weaken h).eq
    ((Term.param my).intersection f.weaken h)

theorem hit_cylinder (hg : d.stage.site.GroundGeneric G)
    (bits : ∀ a ∈ coords N d.B, a ∈ y ↔ d.stage.Hit G (d.atom a)) (ha : A ∈ d.stage.C) :
    d.stage.Hit G (constant A) ↔ d.Accepts y A := by
  have e := d.stage.constant_event ha
  have matchOn {s F : V} (es : d.stage.Event s) (hit : d.stage.Hit G s)
      (ff : FiniteV F) (sub : F ⊆ coords N d.B) :
      ∃ i, ∃ x ∈ readAt s i, x ∩ F = y ∩ F := by
    obtain ⟨i,x,hx,r⟩ := d.match_finite hg es hit ff (fun _ a => sub a)
    refine ⟨i,x,hx,?_⟩
    ext a
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    exact and_congr_left fun af => (r a af).trans (bits a (sub af)).symm
  constructor
  · intro hit
    obtain ⟨_,_,F,sub,ff,dep⟩ := mem_cylinder.mp (mem_supported.mp ha).1
    have mf := finiteV_mem d.model ff
      (fun _ a => d.model.transitive (coords_mem d.model d.mb) (sub a))
    obtain ⟨i,x,hx,eq⟩ := matchOn e hit ff sub
    rw [readAt_constant] at hx
    exact ⟨F,mem_internalPower.mpr ⟨mf,sub⟩,ff,dep,x,hx,eq⟩
  rintro ⟨F,mf,ff,dep,x,hx,eq⟩
  by_contra no
  obtain ⟨i,z,hz,ez⟩ := matchOn (d.stage.compl_event e) ((d.stage.hit_compl hg e).mpr no)
    ff (mem_internalPower.mp mf).2
  rw [readAt_diff,readAt_constant,readAt_constant,ZFSet.mem_sdiff] at hz
  exact hz.2 ((dep x (d.stage.alg.sub _ ha hx) z hz.1 (eq.trans ez.symm)).mp hx)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model
