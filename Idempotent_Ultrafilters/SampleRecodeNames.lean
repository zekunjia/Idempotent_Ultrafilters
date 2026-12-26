module

public import Idempotent_Ultrafilters.SampleRecode
public import Idempotent_Ultrafilters.SampleCardTwins

/-! # Complete readings and paired generics under a change of condition labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Sample.Card

variable {M : Set V} {I : Type} [Preorder I] (S T : Site M I)

theorem recode_generic (h : TransitiveZF M) (iso : S.GroundIso T (OrderIso.refl I))
    {G : Set I} (hg : S.GroundGeneric G) : T.GroundGeneric G := by
  have e : (OrderIso.refl I) '' G = G := Set.image_id _
  rw [← e]
  exact S.map_generic T h _ iso hg

theorem recode_names (h : TransitiveZF M) (iso : S.GroundIso T (OrderIso.refl I))
    (t : SampleNames S) (ht : t.Complete) {z : V} (hz : z ∈ t.labels) {w : Mixed.Family}
    (tw : Twins t z w) :
    ∃ t' : SampleNames T, t'.labels = t.labels ∧ t'.Complete ∧ Twins t' z w := by
  obtain ⟨P,mp,ep⟩ := cross_mem h t.labels_mem h.infinity
  obtain ⟨Y,my,ey⟩ := S.recode_table T h iso t.yes_mem t.labels_mem
  obtain ⟨R,mr,er⟩ := S.recode_table T h iso t.rows_mem mp
  let t' : SampleNames T := ⟨t.labels,Y,R,t.labels_mem,my,mr⟩
  have row (G : Set I) (a) (ha : a ∈ t.labels) : t'.row G a = t.row G a := by
    apply Set.ext
    intro i
    exact exists_congr fun p => and_congr_right fun _ =>
      er p _ ((ep _).mpr ⟨a,ha,_,nat_mem_omega i,rfl⟩)
  have read (G : Set I) (a) (ha : a ∈ t.labels) (m : ℕ) :
      Sample.Card.correct t' G a m ↔ Sample.Card.correct t G a m := by
    unfold Sample.Card.correct
    rw [row G a ha]
    exact iff_congr (exists_congr fun p => and_congr_right fun _ => ey p a ha) Iff.rfl
  refine ⟨t',rfl,?_,?_⟩
  · intro H mh _
    have inv : T.GroundIso S (OrderIso.refl I) := S.map_inverse T _ iso
    obtain ⟨K,mk,ek⟩ := T.recode_table S h inv mh h.infinity
    obtain ⟨D,md,ed⟩ := cross_mem h S.inside h.infinity
    obtain ⟨H',mh',eh⟩ := ((first M 0).mem (Term.param mk)).separate h md
    obtain ⟨a,ha,eval⟩ := ht H' mh' fun x hx => (ed x).mp ((eh x).mp hx).1
    refine ⟨a,ha,fun G hg n => ?_⟩
    rw [row G a ha,eval G (T.recode_generic S h inv hg) n]
    apply exists_congr
    intro p
    apply and_congr_right
    intro _
    rw [eh,and_iff_right ((ed _).mpr ⟨_,S.point p,_,nat_mem_omega n,rfl⟩)]
    exact ek p _ (nat_mem_omega n)
  · intro X hx A ha
    obtain ⟨G,H,hg,hh,masks,good⟩ := tw X hx A ha
    refine ⟨G,H,S.recode_generic T h iso hg,S.recode_generic T h iso hh,?_,?_⟩
    · rwa [row G z hz,row H z hz]
    · intro F hf k
      obtain ⟨m,mk,mx,r⟩ := good F hf k
      exact ⟨m,mk,mx,fun a ea => (and_congr (read G a (hf a ea) m)
        (read H a (hf a ea) m)).mpr (r a ea)⟩

end Idempotent_Ultrafilters.Universe.Site
