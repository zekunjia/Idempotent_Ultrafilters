module

public import Idempotent_Ultrafilters.RawProduct

/-!
# Factoring the product extension

The two coordinate filters recover one another's product by directedness,
and their ground codes can be separated back out of its code. The two
extension models therefore agree by minimality.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M N : Set V} {P Q : Type} [Preorder P] [Preorder Q]
  (S : Site M P) (T : Site M Q) {G : Set (P × Q)}

theorem labels_sub (F : Set P) : S.labels F ⊆ S.carrier := by
  intro x hx
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hx
  exact S.point p.val

theorem code_mem_labels {F : Set P} {p : P} (hp : p ∈ F) : S.code p ∈ S.labels F :=
  ZFSet.mem_range.mpr ⟨⟨p,hp⟩,rfl⟩

theorem prod_labels (h : TransitiveZF M) (hg : IsFilter G) (z : V) :
    z ∈ (S.prod T h).labels G ↔
      ∃ a ∈ S.labels (Prod.fst '' G), ∃ b ∈ T.labels (Prod.snd '' G), ZFSet.pair a b = z := by
  constructor
  · intro hz
    obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,S.code_mem_labels (Set.mem_image_of_mem Prod.fst hp),
      _,T.code_mem_labels (Set.mem_image_of_mem Prod.snd hp),rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨⟨u,hu⟩,rfl⟩ := ZFSet.mem_range.mp ha
    obtain ⟨⟨v,hv⟩,rfl⟩ := ZFSet.mem_range.mp hb
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv
    obtain ⟨r,hr,rp,rq⟩ := hg.common hp hq
    have hm : (p.1,q.2) ∈ G := hg.upward hr ⟨rp.1,rq.2⟩
    exact (S.prod T h).code_mem_labels hm

theorem prod_label_pair (h : TransitiveZF M) (hg : IsFilter G) (a b : V) :
    ZFSet.pair a b ∈ (S.prod T h).labels G ↔
      a ∈ S.labels (Prod.fst '' G) ∧ b ∈ T.labels (Prod.snd '' G) := by
  rw [S.prod_labels T h hg]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨hx,hy⟩
  · exact fun e => ⟨a,e.1,b,e.2,rfl⟩

theorem prod_labels_iff (h : TransitiveZF M) (hg : IsFilter G)
    (hn : TransitiveZF N) (sub : M ⊆ N) :
    (S.prod T h).labels G ∈ N ↔
      S.labels (Prod.fst '' G) ∈ N ∧ T.labels (Prod.snd '' G) ∈ N := by
  constructor
  · intro hl
    obtain ⟨p,hp⟩ := hg.inhabited
    have ha := S.code_mem_labels (Set.mem_image_of_mem Prod.fst hp)
    have hb := T.code_mem_labels (Set.mem_image_of_mem Prod.snd hp)
    constructor
    · obtain ⟨A,hA,eA⟩ := ((Term.param hl).relation (first N 0)
        (Term.param (sub (T.internal h p.2))) hn).separate hn (sub S.inside)
      have eq : A = S.labels (Prod.fst '' G) := by
        apply ZFSet.ext
        intro z
        rw [eA,S.prod_label_pair T h hg]
        exact ⟨fun e => e.2.1,fun e => ⟨S.labels_sub _ e,e,hb⟩⟩
      exact eq ▸ hA
    · obtain ⟨B,hB,eB⟩ := ((Term.param hl).relation
        (Term.param (sub (S.internal h p.1))) (first N 0) hn).separate hn (sub T.inside)
      have eq : B = T.labels (Prod.snd '' G) := by
        apply ZFSet.ext
        intro z
        rw [eB,S.prod_label_pair T h hg]
        exact ⟨fun e => e.2.2,fun e => ⟨T.labels_sub _ e,ha,e⟩⟩
      exact eq ▸ hB
  · rintro ⟨ha,hb⟩
    obtain ⟨D,hd,e⟩ := cross_mem hn ha hb
    have eq : (S.prod T h).labels G = D :=
      ZFSet.ext fun z => (S.prod_labels T h hg z).trans (e z).symm
    exact eq.symm ▸ hd

theorem prod_ext (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G)
    (T' : Site (S.ext (Prod.fst '' G)) Q) (he : ∀ q, T'.code q = T.code q) :
    (S.prod T h).ext G = T'.ext (Prod.snd '' G) := by
  have hf := S.generic_extension h (S.prod_fst_generic T h hg)
  have hg' := S.prod_snd_generic T h hg T' he
  have hsub := S.includes h (fst_filter hg.1)
  have eq : T'.labels (Prod.snd '' G) = T.labels (Prod.snd '' G) := by
    unfold labels
    simp only [he]
  apply Set.Subset.antisymm
  · have hn := T'.generic_extension hf hg'
    have hs := T'.includes hf hg'.1
    apply (S.prod T h).minimal h hn (hsub.trans hs)
    apply (S.prod_labels_iff T h hg.1 hn (hsub.trans hs)).mpr
    rw [← eq]
    exact ⟨hs (S.generic_mem h (fst_filter hg.1)),T'.generic_mem hf hg'.1⟩
  · have hn := (S.prod T h).generic_extension h hg
    have hs := (S.prod T h).includes h hg.1
    obtain ⟨ha,hb⟩ := (S.prod_labels_iff T h hg.1 hn hs).mp ((S.prod T h).generic_mem h hg.1)
    rw [← eq] at hb
    exact T'.minimal hf hn (S.minimal h hn hs ha) hb

theorem prod_tail_ext (h : TransitiveZF M) (hg : (S.prod T h).GroundGeneric G) :
    (S.prod T h).ext G = (S.prodTail T h hg).ext (Prod.snd '' G) :=
  S.prod_ext T h hg _ (fun _ => rfl)

end Idempotent_Ultrafilters.Universe.Site
