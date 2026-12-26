module

public import Idempotent_Ultrafilters.SampleCardTwins
public import Idempotent_Ultrafilters.SampleCardGeneric
public import Idempotent_Ultrafilters.SampleCardTruth
public import Idempotent_Ultrafilters.SampleMenuSolutions

/-! # Generic readings on complete and partial lists -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {z L U r : V}

variable {T : MenuTable} {w : Mixed.Family} {X A : Set ℕ} {s : ℕ → V}
    {f : ℕ → ℕ} {H : Set I}

theorem reads (h : TransitiveZF B) (mz : z ∈ B) (ml : L ∈ B)
    (good : ∀ i, Good N z L (s i)) (hs : ∀ i, s i ∈ U)
    (rep : Represents N z L U T) (align : Aligned s)
    (hg : S.GroundGeneric H)
    (hit : ∀ i, ∃ p ∈ H, S.code p = option (s i) (f i)) :
    Reads N z L s (T.menu s) H f := by
  choose p hp ep using hit
  have truth (i) := (good i).truth h mz ml hg (hp i) (ep i)
  constructor
  · ext i
    have eq := ((T.menu_mask s i (f i)).trans (rep.masks _ (hs i) _)).trans (truth i).1
    rw [align.1 i] at eq
    exact eq
  · exact ((T.menu_bit s 0 (f 0)).trans (rep.bits _ (hs 0) _)).trans (truth 0).2.1
  · intro j m
    let i := Bases.cell j m
    have eq := ((T.menu_row s i (f i)).trans (rep.rows _ (hs i) _)).trans (truth i).2.2
    obtain ⟨a,b⟩ := align.2 j m
    change name (s i) = _ at a
    change col (s i) = _ at b
    rw [a,b] at eq
    exact eq

theorem read_generic (h : TransitiveZF B) (mz : z ∈ B) (ml : L ∈ B) (mu : U ∈ B)
    (good : ∀ i, Good N z L (s i)) (hs : ∀ i, s i ∈ U)
    (rep : Represents N z L U T) (align : Aligned s) (hg : S.GroundGeneric H) :
    ∃ f, (T.menu s).Valid f ∧ Reads N z L s (T.menu s) H f := by
  have opt (i) : ∃ k, ∃ p ∈ H, S.code p = option (s i) k := by
    obtain ⟨p,ep,hit⟩ := (good i).2.2.1.choices h (h.transitive mu (hs i))
    obtain ⟨k,hk⟩ := hit H hg
    exact ⟨k,_,hk,ep k⟩
  choose f ef using opt
  exact ⟨f,valid_of_generic hs rep hg ef,reads h mz ml good hs rep align hg ef⟩

theorem Twins.solve (tw : Twins N z w) (h : TransitiveZF B)
    (mz : z ∈ B) (ml : L ∈ B) (mu : U ∈ B)
    (good : ∀ i, Good N z L (s i)) (hs : ∀ i, s i ∈ U)
    (rep : Represents N z L U T) (align : Aligned s) (hx : X ∈ w) (ha : A ∈ reals B) :
    ∃ f g, MenuTable.Solution (T.menu s) A X f g := by
  classical
  obtain ⟨H,H',hg,hg',xor,hits⟩ := tw X hx A ha
  obtain ⟨f,vf,rf⟩ := read_generic h mz ml mu good hs rep align hg
  obtain ⟨g,vg,rg⟩ := read_generic h mz ml mu good hs rep align hg'
  refine ⟨f,g,vf,vg,by rw [rf.mask,rg.mask,xor],?_⟩
  intro k
  let F := (Finset.range k).image fun i => label (s i)
  have sub (a) (e : a ∈ F) : a ∈ N.labels := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
    exact (good i).1
  obtain ⟨m,hm,mx,both⟩ := hits F sub k
  refine ⟨m,hm,mx,?_⟩
  intro j hj
  rw [rf.row,rg.row]
  exact both _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)

end Idempotent_Ultrafilters.Universe.Sample.Card
