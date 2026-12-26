module

public import Idempotent_Ultrafilters.UniformSelect
public import Idempotent_Ultrafilters.UniformPersist
public import Idempotent_Ultrafilters.UniformSmall
public import Idempotent_Ultrafilters.UniformSpread
public import Idempotent_Ultrafilters.CollapseLabels

/-! # Uniform witnesses on a Mathias neighborhood -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem local_table (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (n : RealModel ((site h e.height).ext G) N)
    (ha : a ∈ K) {x : V} (hx : x ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (φ : Formula 2)
    {H : Set (Mathias.Condition ((site h (h.transitive e.height ha)).ext (trace a G)))}
    (hh : (Mathias.site (stage_zf e h hg ha)).GroundGeneric H)
    (hy : Mathias.path H ∈ reals ((site h e.height).ext G))
    {Y : Set ℕ} (hY : Y ∈ reals ((site h e.height).ext G))
    (ht : φ.sat ((site h e.height).ext G)
      (args x (ZFSet.pair (real (Mathias.path H)) (real Y)))) :
    let W := (site h e.height).ext G
    ∃ s : Set ℕ, s.Finite ∧ s ⊆ Mathias.path H ∧ ∃ C ∈ reals N, C ⊆ Mathias.path H ∧
      C.Infinite ∧ (∀ i ∈ s, ∀ j ∈ C, i < j) ∧ ∃ k ∈ N, Functional k ∧
        ∀ E ∈ reals N, E ⊆ C → E.Infinite → ∃ Z ∈ reals N,
          ZFSet.pair (real (s ∪ E)) (real Z) ∈ k ∧
          φ.sat W (args x (ZFSet.pair (real (s ∪ E)) (real Z))) := by
  intro W
  let X := Mathias.path H
  have hw := (site h e.height).generic_extension h hg
  have hn := n.zf
  have hr : reals N = reals W := n.same
  have ha' := stage_zf e h hg ha
  have ag := trace_generic h e.height (h.transitive e.height ha) (e.ordinal.subset_of_mem ha) hg
  have hk := (site h (h.transitive e.height ha)).includes h ag.1 e.height
  obtain ⟨b₀,hb₀,hX⟩ := real_stage e h hc hg hy
  obtain ⟨b₁,hb₁,hY₁⟩ := real_stage e h hc hg hY
  obtain ⟨c,hc',ac,bc⟩ := common_bound e ha hb₀
  obtain ⟨b,hb,cb,bb⟩ := common_bound e hc' hb₁
  obtain ⟨d,hd,small,hF,eq⟩ := interval_rows e h hg ha hb (fun _ hx => cb (ac hx))
  let S := site ha' hd
  let F := trace d (trace b G)
  have fX : X ∈ reals (S.ext F) := by
    rw [show S.ext F = _ from eq]
    exact stage_up e h hg hb₀ hb (fun _ h => cb (bc h)) hX
  have fY : Y ∈ reals (S.ext F) := by
    rw [show S.ext F = _ from eq]
    exact stage_up e h hg hb₁ hb bb hY₁
  have fL : S.labels F ∈ W := by
    have m := S.generic_mem ha' hF.1
    rw [show S.ext F = _ from eq] at m
    exact trace_subset h e.height (h.transitive e.height hb) hg m
  obtain ⟨ψ,spec⟩ := possible_formula φ
  have characterize (J) (hj : S.GroundGeneric J) (hl : S.labels J ∈ W)
      (A B : Set ℕ) (i : A ∈ reals (S.ext J)) (j : B ∈ reals (S.ext J)) :
      ψ.sat (S.ext J) (Fin.cons (ZFSet.pair (real A) (real B)) (args K x)) ↔
        φ.sat W (args x (ZFSet.pair (real A) (real B))) := by
    have tj := S.generic_extension ha' hj
    have jx := S.includes ha' hj.1 hx
    have jz := ordered_mem tj i j
    exact (spec _ tj _ (S.includes ha' hj.1 hk) _ jx _ jz).trans
      (labels_transfer e h hm hc hg ha S (e.carrier h hb) small hj hl φ _ jx _ jz)
  obtain ⟨p,hp,U,hu,Z,hz,us,zs,read,_,closed,persists⟩ :=
    S.persist_pair ha' hF ψ hk hx fX fY ((characterize F hF fL X Y fX fY).mpr ht)
  obtain ⟨B,hB,eb⟩ := Board.dense_book S ha'
  have ord : ∀ p q, p ≤ q ↔ S.code q ⊆ S.code p := fun _ _ => Iff.rfl
  have sub : ∀ d ∈ B, d ⊆ S.carrier := fun d m => ((eb d).mp m).2.1
  have haX : Board.Admits W S.carrier B (S.code p) U (real X) :=
    ⟨_,fL,(Board.covers_iff S ha' ord eb p _).mpr ⟨_,hF,hp,rfl⟩,read⟩
  obtain ⟨s,hs,ss,C,hC,cs,ci,lt,all⟩ :=
    spread_board e h hm hc hg ha hh hy S.inside hB (S.internal ha' p) hu haX
  obtain ⟨mA,sA,mB,sB,tables⟩ :=
    board_small e h hc hg n ha hb small S.inside hB sub
  obtain ⟨k,hk',fk,out⟩ := Board.select_pair hw n mA sA mB sB sub (S.point p)
    (tables _ hu us) (tables _ hz zs) (closed B eb ord N)
  refine ⟨s,hs,ss,C,hr.symm ▸ hC,cs,ci,lt,k,hk',fk,?_⟩
  intro E he ec ei
  have se := union_real hn (Two.finite_real hn hs) he
  obtain ⟨R,mR,kr,J,hJ,cov,inR,outR⟩ :=
    out _ se (all E (n.sub he) ec ei)
  obtain ⟨L,hL,pl,rfl⟩ := (Board.covers_iff S ha' ord eb p J).mp cov
  obtain ⟨li,lo,sat⟩ := persists L hL pl (s ∪ E) R inR outR
  exact ⟨R,mR,kr,(characterize L hL hJ _ _ li lo).mp sat⟩

end Collapse

end Idempotent_Ultrafilters.Universe
