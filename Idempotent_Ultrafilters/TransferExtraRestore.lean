module

public import Idempotent_Ultrafilters.TransferExtraAugment

/-! # Restoring arbitrary bounded initial intervals in a collapse extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName RelativeL

variable {M N D : Set V} {K a b d : V} {G : Set (P K)}

theorem restore_prefix (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hb : b ∈ K) (hd : d ∈ M) (eu : K = b ∪ d)
    (ed : ∀ X ∈ b, X ∉ d) {H : Set (P d)} (hh : (site h hd).GroundGeneric H) :
    ∃ J, (site h e.height).GroundGeneric J ∧ (site h e.height).ext J = (site h hd).ext H := by
  obtain ⟨X,hx,ne,aug⟩ := large_row e h hc hb
  have mx := h.transitive e.height hx
  have xd : X ∈ d := (ZFSet.mem_union.mp (show X ∈ b ∪ d by rwa [← eu])).resolve_left ne
  have incl : ({X} : V) ⊆ d := fun _ v => (ZFSet.mem_singleton.mp v).symm ▸ xd
  have mk := insert_mem h mx h.empty
  have mt := ((Term.param (h.transitive e.height hb)).join (Term.param mk) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨r,mr,dr,sr⟩ := complement h hd mk incl
  let S := site h mk
  let T := site h mt
  let F := trace {X} H
  have hf : S.GroundGeneric F := trace_generic h hd mk incl hh
  have zf := S.generic_extension h hf
  have nr := S.includes h hf.1 mr
  have tail := tail_generic h hd mk mr dr sr hh zf nr
  have eq := tail_ext h hd mk mr dr sr hh zf nr
  obtain ⟨L,hl,le⟩ := aug mk mt F hf
  have ml : T.labels L ∈ S.ext F := le (T.generic_mem h hl.1)
  obtain ⟨C,U,sub,_,_,ug,ue⟩ := S.factor T h hf hl ml
  have big : insert X X ∈ K :=
    (e.ordinals _).mpr ⟨insert_mem e.core ((e.ordinals _).mp hx).1
      ((e.ordinals _).mp hx).1,ZFSet.isOrdinal_succ (e.ordinal.mem hx)⟩
  have bx : b ⊆ X := by
    rcases (e.ordinal.mem hb).mem_trichotomous (e.ordinal.mem hx) with e' | e' | e'
    · exact (e.ordinal.mem hx).subset_of_mem e'
    · exact e' ▸ (fun _ x => x)
    · exact (ne e').elim
  have ku : K = (b ∪ ({X} : V)) ∪ r := by
    rw [eu,dr]
    ext z
    simp only [ZFSet.mem_union,or_assoc]
    rfl
  have kd : ∀ z ∈ b ∪ ({X} : V), z ∉ r := by
    intro z hz
    rcases ZFSet.mem_union.mp hz with hz | hz
    · exact fun zr => ed _ hz (by rw [dr]; exact ZFSet.mem_union.mpr (Or.inr zr))
    · exact sr _ hz
  have kr : K = insert X X ∪ r := by
    ext z
    rw [ZFSet.mem_union]
    constructor
    · intro zk
      rw [ku] at zk
      rcases ZFSet.mem_union.mp zk with h|h
      · left
        rcases ZFSet.mem_union.mp h with h|h
        · exact ZFSet.mem_insert_of_mem _ (bx h)
        · exact ZFSet.mem_insert_iff.mpr (Or.inl (ZFSet.mem_singleton.mp h))
      · exact Or.inr h
    · rintro (h|h)
      · exact e.ordinal.mem_trans h big
      · rw [ku]; exact ZFSet.mem_union.mpr (Or.inr h)
  have small : ∃ A ∈ D, U.carrier ⊆ A := by
    refine ⟨_,e.carrier h big,fun z hz => ?_⟩
    obtain ⟨p,rfl⟩ := (S.elements _).mp (sub hz)
    have ix : ({X} : V) ⊆ insert X X :=
      fun _ hz => ZFSet.mem_insert_iff.mpr (Or.inl (ZFSet.mem_singleton.mp hz))
    exact ((carrier h (h.transitive e.height big)).choose_spec.2 _).mpr
      ⟨Condition.includeRows ix (decode {X} p),rfl⟩
  have nt := T.generic_extension h hl
  obtain ⟨R,hr,rr⟩ := absorb_small e h hc (T.includes h hl.1) nt big mr kr U small ug zf ue nr tail
  obtain ⟨J,hj,ej⟩ := join_generic h e.height mt mr ku kd hl nt (T.includes h hl.1 mr) hr
  exact ⟨J,hj,ej.trans (rr.trans eq.symm)⟩

theorem Intermediate.full {e : InaccessibleCut M D K} {h : TransitiveZF M}
    (m : Intermediate e h G N) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (cn : InternalChoice N) :
    ∃ J, (site m.zf (m.base e.height)).GroundGeneric J ∧
      (site m.zf (m.base e.height)).ext J = (site h e.height).ext G := by
  obtain ⟨b,hb,d,md,eu,ed,H,hh,eq⟩ := m.tail hc hg
  obtain ⟨D',e'⟩ := (m.strongLimit hc hg cn).cut m.zf cn
  obtain ⟨J,hj,ej⟩ := restore_prefix e' m.zf cn hb (m.base md) eu ed hh
  exact ⟨J,hj,ej.trans eq⟩

end Idempotent_Ultrafilters.Universe.Collapse
