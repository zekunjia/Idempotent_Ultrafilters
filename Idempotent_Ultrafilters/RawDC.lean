module

public import Idempotent_Ultrafilters.RawActive
public import Idempotent_Ultrafilters.RawPathDense

/-! # Countably closed set forcing preserves dependent choice -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)


variable {G : Set P}

theorem preserves_dc (h : TransitiveZF M) (hc : DependentChoice M) (hcl : S.Closed)
    (hg : S.GroundGeneric G) : DependentChoice (S.ext G) := by
  intro A hA D hD hs a ha
  obtain ⟨X,hx,rfl⟩ := (S.mem_ext G _).mp hA
  obtain ⟨R,hr,rfl⟩ := (S.mem_ext G _).mp hD
  obtain ⟨_,_,b,he0,rfl⟩ := (S.mem_value G _ _).mp ha
  have hb : subs X ∈ M := h.unions _ (h.unions _ hx)
  obtain ⟨E,he,act⟩ := S.active_table h hb hx
  obtain ⟨T,ht,edge⟩ := S.step_table h hb hr
  have hm := S.meets h hg
  have mem (x) (tx : x ∈ subs X) : S.value G x ∈ S.value G X ↔
      ∃ p ∈ G, ActiveAt E (S.code p) x :=
    (S.atomic_mem_truth hg.1 hm (h.transitive hb tx) hx).trans
      (exists_congr fun p => and_congr_right fun _ => (act p x tx).symm)
  have rel (x) (tx : x ∈ subs X) (y) (ty : y ∈ subs X) :
      ZFSet.pair (S.value G x) (S.value G y) ∈ S.value G R ↔
        ∃ p ∈ G, EdgeAt T (S.code p) x y := by
    have hc' : S.orderedName x y ∈ M :=
      (S.orderedName_term h (Term.param (n := 0) (h.transitive hb tx))
        (Term.param (h.transitive hb ty))).closed Fin.elim0 (fun i => Fin.elim0 i)
    rw [← S.orderedName_value hg.1.inhabited,S.atomic_mem_truth hg.1 hm hc' hr]
    exact exists_congr fun p => and_congr_right fun _ => (edge p x tx y ty).symm
  have am (p q : P) (hle : q ≤ p) (x) (tx : x ∈ subs X)
      (hx' : ActiveAt E (S.code p) x) : ActiveAt E (S.code q) x :=
    (act q x tx).mpr (((S.unpack x).membership (S.unpack X)).stronger hle
      ((act p x tx).mp hx'))
  have em (p q : P) (hle : q ≤ p) (x) (tx : x ∈ subs X) (y) (ty : y ∈ subs X)
      (hr' : EdgeAt T (S.code p) x y) : EdgeAt T (S.code q) x y :=
    (edge q x tx y ty).mpr (((S.unpack (S.orderedName x y)).membership (S.unpack R)).stronger
      hle ((edge p x tx y ty).mp hr'))
  have serial : ∀ p ∈ G, ∀ x ∈ subs X, ActiveAt E (S.code p) x →
      ∃ q ∈ G, q ≤ p ∧ ∃ y ∈ subs X, ActiveAt E (S.code q) y ∧ EdgeAt T (S.code q) x y := by
    intro p hp x tx ax
    obtain ⟨y,hy,exy⟩ := hs _ ((mem x tx).mpr ⟨p,hp,ax⟩)
    obtain ⟨_,_,c,e,rfl⟩ := (S.mem_value G _ _).mp hy
    have tc := child e
    obtain ⟨u,hu,eu⟩ := (mem c tc).mp hy
    obtain ⟨v,hv,ev⟩ := (rel x tx c tc).mp exy
    obtain ⟨t,ht',tu,tv⟩ := hg.1.common hu hv
    obtain ⟨q,hq,qp,qt⟩ := hg.1.common hp ht'
    exact ⟨q,hq,qp,c,tc,am u q (qt.trans tu) c tc eu,em v q (qt.trans tv) x tx c tc ev⟩
  obtain ⟨q,hq,s,hsg,hs0,hstep⟩ := S.generic_path h hc hcl hb he ht am em hg serial
    (child he0) ((mem _ (child he0)).mp ha)
  have hN := S.generic_extension h hg
  have hv : Endomap (S.ext G) (S.value G) := fun hx => S.value_term hN (S.generic_mem h hg.1) hx
  exact ⟨fun i => S.value G (s i),map_omega hN (S.includes h hg.1 hsg) hv,
    congrArg (S.value G) hs0,fun i => (mem _ (hstep i).1).mpr ⟨q,hq,(hstep i).2.1⟩,
    fun i => (rel _ (hstep i).1 _ (hstep (i+1)).1).mpr ⟨q,hq,(hstep i).2.2⟩⟩

end Idempotent_Ultrafilters.Universe.Site
