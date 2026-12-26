module

public import Idempotent_Ultrafilters.TransferExtraSplit
public import Idempotent_Ultrafilters.StrongEquivalence

/-! # Adding a bounded initial interval back to one large row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M D : Set V} {K b X : V}

/-- Inside a single-row extension, use one of the two independent
substreams to enumerate the ground dense sets of the smaller collapse.
The second substream is still generic over the filter so obtained. -/
theorem augment (h : TransitiveZF M) (hc : InternalChoice M)
    (mb : b ∈ M) (mk : ({X} : V) ∈ M) (mt : b ∪ ({X} : V) ∈ M)
    (missing : X ∉ b) (ne : ∃ y, y ∈ X)
    {B : V} (mB : B ∈ M) (pw : ∀ y, y ∈ B ↔ y ∈ M ∧ y ⊆ (site h mb).carrier)
    {g : V} (mg : g ∈ M) (fn : Functional g)
    (cov : ∀ y ∈ B, ∃ i ∈ X, ZFSet.pair i y ∈ g)
    {G : Set (P {X})} (hg : (site h mk).GroundGeneric G) :
    ∃ J, (site h mt).GroundGeneric J ∧ (site h mt).ext J ⊆ (site h mk).ext G := by
  let S := site h mk
  let T := site h mb
  let W := S.ext G
  have hw : TransitiveZF W := S.generic_extension h hg
  have sub : M ⊆ W := S.includes h hg.1
  obtain ⟨f,hf,ef,mf⟩ := read_stream h mk ne hg
  let L := stream X (SplitRow.take 0 f)
  let R := stream X (SplitRow.take 1 f)
  have gen : (S.prod S h).GroundGeneric (L ×ˢ R) :=
    SplitRow.generic h mk hf (ef ▸ hg)
  have left : Prod.fst '' (L ×ˢ R) = L := by
    exact fst_image_prod L (stream_filter (f := SplitRow.take 1 f) (fun _ => hf _)).inhabited
  have right : Prod.snd '' (L ×ˢ R) = R := by
    exact snd_image_prod (stream_filter (f := SplitRow.take 0 f) (fun _ => hf _)).inhabited R
  have gl := S.prod_fst_generic S h gen
  rw [left] at gl
  let N := S.ext L
  have hn : TransitiveZF N := S.generic_extension h gl
  have mn : M ⊆ N := S.includes h gl.1
  have nw : N ⊆ W := stream_ext h mk hw sub (SplitRow.graph hw mf 0)
  have small : SmallSet N B := (collapses h mk gl (ZFSet.mem_singleton.mpr rfl)).of_cover
    hn (mn mg) fn cov
  have dc := (S.full_choice h gl.1 hn hc).dependentChoice hn
  obtain ⟨H,hh,_,mh⟩ := T.internal_generic h hn mn dc mB pw small ((decode b).symm (start b))
  have tn := T.minimal h hn mn mh
  have zf := T.generic_extension h hh
  have mt' := T.includes h hh.1 mk
  have gr : (site zf mt').GroundGeneric R := by
    have e := S.prod_snd_generic S h gen
    rw [left,right] at e
    have r := e (site hn (mn mk)) (fun _ => rfl)
    exact ⟨r.1,fun d md den => r.2 d (tn md) den⟩
  have sep : ∀ y ∈ b, y ∉ ({X} : V) :=
    fun _ hy e => missing ((ZFSet.mem_singleton.mp e) ▸ hy)
  obtain ⟨J,hj,ej⟩ := join_generic h mt mb mk rfl sep hh zf mt' gr
  refine ⟨J,hj,?_⟩
  rw [ej]
  exact stream_ext zf mt' hw (tn.trans nw) (SplitRow.graph hw mf 1)

/-- A row strictly above the omitted interval that suffices for augmentation. -/
theorem large_row (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hb : b ∈ K) :
    ∃ X ∈ K, X ∉ b ∧
    ∀ (mk : ({X} : V) ∈ M) (mt : b ∪ ({X} : V) ∈ M) (G : Set (P {X})),
      (site h mk).GroundGeneric G →
      ∃ J, (site h mt).GroundGeneric J ∧ (site h mt).ext J ⊆ (site h mk).ext G := by
  obtain ⟨B,mB,pw⟩ := e.power h (e.carrier h hb)
  obtain ⟨a,ha,g,mg,fn,cov⟩ := e.belowSize h hc mB
  obtain ⟨c,ck,bc,ac⟩ := common_bound e hb ha
  have mc := (e.ordinals _).mp ck
  have hi : insert c c ∈ K :=
    (e.ordinals _).mpr ⟨insert_mem e.core mc.1 mc.1,ZFSet.isOrdinal_succ mc.2⟩
  have ne : insert c c ∉ b := fun x =>
    ZFSet.mem_irrefl c (mc.2.mem_trans (ZFSet.mem_insert _ _) (bc x))
  refine ⟨_,hi,ne,fun mk mt _ hg =>
    augment h hc (h.transitive e.height hb) mk mt ne ⟨_,ZFSet.mem_insert _ _⟩
      (e.part mB) pw mg fn (fun y hy => ?_) hg⟩
  obtain ⟨i,hi,u⟩ := cov y hy
  exact ⟨_,ZFSet.mem_insert_of_mem _ (ac hi),u⟩

end Idempotent_Ultrafilters.Universe.Collapse
