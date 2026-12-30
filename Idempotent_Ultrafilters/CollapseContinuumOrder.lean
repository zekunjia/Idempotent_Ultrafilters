module

public import Idempotent_Ultrafilters.OrderContinuum
public import Idempotent_Ultrafilters.UniverseWellOrder

/-!
# Short well-orders from countable stages

A definable increasing exhaustion by internally countable stages gives a
well-order with countable initial segments. Order by first stage, breaking
ties with any internal well-order. For a fixed last element the entire
initial segment is contained in any stage containing that element.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {W : Set V} {A K : V} {C : V → V → Prop}

/-- The stages need not be enumerated uniformly. Their membership test
must be uniform, and each stage must have an internal countable cover. -/
theorem short_of_countable_stages (h : TransitiveZF W) (hc : InternalChoice W)
    (ma : A ∈ W) (mk : K ∈ W) (ord : K.IsOrdinal)
    (test : ∀ {k : ℕ} {a x : Env k → V}, Term W a → Term W x →
      Definable W fun v => C (a v) (x v))
    (mono : ∀ a ∈ K, ∀ b ∈ K, a ⊆ b → ∀ x ∈ A, C a x → C b x)
    (cover : ∀ x ∈ A, ∃ a ∈ K, C a x)
    (small : ∀ a ∈ K, SmallSet W (ZFSet.sep (C a) A)) :
    ∃ L ∈ W, ShortOrder W A L := by
  obtain ⟨R,mr,well⟩ := hc.wellOrder h ma
  let earlier (x y : V) := ∀ a ∈ K, C a y → C a x
  have chain {x y z} (xy : earlier x y) (yz : earlier y z) : earlier x z :=
    fun a ha e => xy _ ha (yz _ ha e)
  have compare {x y : Env 2 → V} (hx : Term W x) (hy : Term W y) :
      Definable W fun v => earlier (x v) (y v) := by
    unfold earlier
    apply Tower.ball h (Term.param mk)
    exact (test (first W 2) hy.weaken).imp (test (first W 2) hx.weaken)
  let le (x y : V) := earlier x y ∧ (earlier y x → ZFSet.pair x y ∈ R)
  have defn : Definable W fun v : Env 2 => le (v 0) (v 1) := by
    have x := first W 1
    have y := (first W 0).weaken
    exact (compare x y).and ((compare y x).imp ((Term.param mr).relation x y h))
  obtain ⟨L,ml,el⟩ := relation_set h ma ma defn
  have edge {x y} (hx : x ∈ A) (hy : y ∈ A) : ZFSet.pair x y ∈ L ↔ le x y := by
    rw [el]
    constructor
    · rintro ⟨_,_,_,_,p,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact p
    · exact fun p => ⟨_,hx,_,hy,p,rfl⟩
  refine ⟨L,ml,⟨?_,?_,?_⟩,?_⟩
  · intro x hx y hy xy yx
    have p := (edge hx hy).mp xy
    have q := (edge hy hx).mp yx
    exact well.antisymm _ hx _ hy (p.2 q.1) (q.2 p.1)
  · intro x hx y hy z hz xy yz
    have p := (edge hx hy).mp xy
    have q := (edge hy hz).mp yz
    exact (edge hx hz).mpr ⟨chain p.1 q.1,fun zx =>
      well.trans _ hx _ hy _ hz (p.2 (chain q.1 zx)) (q.2 (chain zx p.1))⟩
  · rintro B mb sub ⟨x,hx⟩
    let stages := {a : V | a ∈ K ∧ ∃ y ∈ B, C a y}
    obtain ⟨a,ha,ax⟩ := cover x (sub hx)
    obtain ⟨i,⟨hi,y,hy,iy⟩,min⟩ := ZFSet.mem_wf.has_min stages ⟨a,ha,x,hx,ax⟩
    obtain ⟨T,mt,et⟩ := (test (Term.param (h.transitive mk hi)) (first W 0)).separate h mb
    obtain ⟨b,hb,first⟩ := well.least T mt (fun _ e => sub ((et _).mp e).1)
      ⟨y,(et _).mpr ⟨hy,iy⟩⟩
    obtain ⟨inB,ib⟩ := (et _).mp hb
    refine ⟨b,inB,fun c hc' => (edge (sub inB) (sub hc')).mpr ⟨?_,?_⟩⟩
    · intro j hj jc
      have ij := ((ord.mem hj).notMem_iff_subset (ord.mem hi)).mp
        (min j ⟨hj,c,hc',jc⟩)
      exact mono _ hi _ hj ij _ (sub inB) ib
    · exact fun cb => first _ ((et _).mpr ⟨hc',cb _ hi ib⟩)
  · intro y hy
    obtain ⟨a,ha,ay⟩ := cover y hy
    obtain ⟨f,mf,fn,hit⟩ := small a ha
    exact ⟨f,mf,fn,fun x hx xy => hit x (ZFSet.mem_sep.mpr
      ⟨hx,((edge hx hy).mp xy).1 _ ha ay⟩)⟩

end Idempotent_Ultrafilters.Universe
