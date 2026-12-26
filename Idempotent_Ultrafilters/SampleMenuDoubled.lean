module

public import Idempotent_Ultrafilters.SampleMenuTable
public import Idempotent_Ultrafilters.UniverseTrackLift

/-! # Lifting menu tables along the projection of paired request labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.MenuTable

open ForcingName Track

variable {B : Set V} {T : MenuTable} {U : V}

/-- Forget the auxiliary coordinate of the request, retaining the choice number. -/
private noncomputable def project (x : V) :=
  ZFSet.pair (leftPart (leftPart x)) (rightPart x)

private theorem project_term (h : TransitiveZF B) {k : ℕ} {x : Env k → V}
    (hx : Term B x) : Term B (fun v => project (x v)) :=
  ((hx.leftPart h).leftPart h).pair (hx.rightPart h) h

private theorem lift_menu (h : TransitiveZF B) (ht : T.Internal B) {Z : V} (hz : Z ∈ B) :
    ∃ T' : MenuTable, T'.Internal B ∧
      ∀ s : ℕ → V, (∀ i, s i ∈ Z) → T'.menu s = T.menu (firsts s) := by
  obtain ⟨D,hd,ed⟩ := cross_mem h hz h.infinity
  have unary {E : V} (he : E ∈ B) :
      ∃ F ∈ B, ∀ x ∈ D, x ∈ F ↔ project x ∈ E := by
    obtain ⟨F,hf,ef⟩ :=
      ((project_term h (first B 0)).mem (Term.param he)).separate h hd
    exact ⟨F,hf,fun x hx => (ef x).trans (and_iff_right hx)⟩
  obtain ⟨L,hl,el⟩ := unary ht.mask
  obtain ⟨R,hr,er⟩ := unary ht.row
  obtain ⟨J,hj,ej⟩ := unary ht.bit
  obtain ⟨C,hc,ec⟩ := relation_set h hd hd
    (R := fun x y => ZFSet.pair (project x) (project y) ∈ T.compat)
    (((project_term h (first B 1)).pair
      (project_term h (Term.var B (1 : Fin 2))) h).mem (Term.param ht.compat))
  have co (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
      ZFSet.pair x y ∈ C ↔ ZFSet.pair (project x) (project y) ∈ T.compat := by
    rw [ec]
    refine ⟨?_,fun e => ⟨x,hx,y,hy,e,rfl⟩⟩
    rintro ⟨a,_,b,_,e,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact e
  refine ⟨⟨C,L,J,R⟩,⟨hc,hl,hj,hr⟩,?_⟩
  intro s hs
  have changeKey (n : ℕ) {P Q : V → Prop} (e : ∀ x ∈ D, P x ↔ Q (project x)) :
      atKey s n P ↔ atKey (firsts s) n Q := by
    refine exists_congr fun i => exists_congr fun k => and_congr_right fun _ => ?_
    simpa only [project,leftPart_pair,rightPart_pair,firsts] using
      e _ ((ed _).mpr ⟨_,hs i,_,nat_mem_omega k,rfl⟩)
  unfold menu
  congr 1
  · funext n m
    exact propext (changeKey n fun x hx => changeKey m (co x hx))
  · exact funext fun n => propext (changeKey n el)
  · exact funext fun n => propext (changeKey n ej)
  · exact funext fun n => propext (changeKey n er)

/-- Add an independent numerical tag to each request. It may encode membership
in a set without affecting the menu read from the original requests. -/
theorem doubled (h : TransitiveZF B) (ht : T.Internal B) (hu : U ∈ B) :
    ∃ Z ∈ B, ∃ A ∈ B, ∃ T' : MenuTable, T'.Internal B ∧
      (∀ x, x ∈ Z ↔ ∃ a ∈ U, ∃ b ∈ ZFSet.omega, ZFSet.pair a b = x) ∧
      ∀ s : ℕ → V, (∀ i, s i ∈ Z) → T'.menu s = T.menu (firsts s) ∧
        ∀ i, s i ∈ A ↔ seconds s i = nat 1 := by
  obtain ⟨Z,hz,ez⟩ := cross_mem h hu h.infinity
  obtain ⟨A,ha,ea⟩ :=
    (((first B 0).rightPart h).eq (Term.param (nat_mem_model h 1))).separate h hz
  obtain ⟨T',ht',e⟩ := lift_menu h ht hz
  exact ⟨Z,hz,A,ha,T',ht',ez,
    fun s hs => ⟨e s hs,fun i => (ea (s i)).trans (and_iff_right (hs i))⟩⟩

end Idempotent_Ultrafilters.Universe.Sample.MenuTable
