module

public import Idempotent_Ultrafilters.RawOpenLogic

/-! # Bounded quantifiers in generic tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace OpenTest

variable {k : ℕ}

theorem read (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    {a : Env k → Set ℕ} (ha : RealTerm M a) :
    OpenTest M (fun v G => a v ∈ readFamily h x G) := by
  let S := reservoirSite h
  refine ⟨fun v c => S.memberAt c (S.standard (real (a v))) x,?_,?_⟩
  · exact S.memberAt_def h (first M k) (S.standard_term h ha).weaken (Term.param hx)
  · intro v hv G hg
    exact reservoir_member_iff h hx (mem_reals.mpr (ha.closed v hv)) hg

theorem bounded (h : TransitiveZF M) {A : V} (ha : A ∈ M)
    (Q : Env k → V → Set (Reservoir M) → Prop)
    (hq : OpenTest M (fun v : Env (k+1) => Q (drop v) (v 0))) :
    OpenTest M (fun v G => ∃ x ∈ A, Q v x G) := by
  obtain ⟨F,hd,hf⟩ := hq
  refine ⟨fun v c => ∃ x ∈ A, F (Fin.cons x v) c,?_,?_⟩
  · apply Tower.bex h (Term.param ha)
    let u : Fin (k+2) → Fin (k+2) :=
      Fin.cons 1 (Fin.cons 0 (fun i : Fin k => i.succ.succ))
    apply (hd.reindex u).congr
    intro v _
    have e : drop (v ∘ u) = Fin.cons (v 0) (drop (drop v)) := by
      funext i
      cases i using Fin.cases <;> simp [drop, u]
    rw [e]
    rfl
  · intro v hv G hg
    have he (x : V) (hx : x ∈ A) := hf (Fin.cons x v)
      (Definable.cons_mem (h.transitive ha hx) hv) G hg
    simp only [drop_cons,Fin.cons_zero] at he
    constructor
    · rintro ⟨x,hx,hq⟩
      obtain ⟨p,hp,hr⟩ := (he x hx).mp hq
      exact ⟨p,hp,x,hx,hr⟩
    · rintro ⟨p,hp,x,hx,hr⟩
      exact ⟨x,hx,(he x hx).mpr ⟨p,hp,hr⟩⟩

theorem exReal (h : TransitiveZF M)
    (Q : Env k → Set ℕ → Set (Reservoir M) → Prop)
    (hq : OpenTest M (fun v : Env (k+1) => Q (drop v) (asReal (v 0)))) :
    OpenTest M (fun v G => ∃ A ∈ reals M, Q v A G) := by
  apply (bounded h (reals_mem h) (fun v x => Q v (asReal x)) hq).congr
  intro v _ G _
  simp only [mem_family_iff]
  constructor
  · rintro ⟨_,⟨A,ha,rfl⟩,e⟩
    exact ⟨A,ha,by rwa [asReal_real] at e⟩
  · rintro ⟨A,ha,e⟩
    exact ⟨_,⟨A,ha,rfl⟩,by rwa [asReal_real]⟩

theorem exNat (h : TransitiveZF M)
    (Q : Env k → ℕ → Set (Reservoir M) → Prop)
    (hq : OpenTest M (fun v : Env (k+1) => Q (drop v) (num (v 0)))) :
    OpenTest M (fun v G => ∃ n, Q v n G) := by
  apply (bounded h h.infinity (fun v x => Q v (num x)) hq).congr
  intro v _ G _
  exact ⟨fun ⟨x,_,he⟩ => ⟨num x,he⟩,fun ⟨n,he⟩ => ⟨_,nat_mem_omega n,by rwa [num_nat]⟩⟩

theorem allReal (h : TransitiveZF M)
    (Q : Env k → Set ℕ → Set (Reservoir M) → Prop)
    (hq : OpenTest M (fun v : Env (k+1) => Q (drop v) (asReal (v 0)))) :
    OpenTest M (fun v G => ∀ A ∈ reals M, Q v A G) :=
  ((exReal h (fun v A G => ¬ Q v A G) (hq.neg h)).neg h).congr fun _ _ _ _ => by simp

theorem allNat (h : TransitiveZF M)
    (Q : Env k → ℕ → Set (Reservoir M) → Prop)
    (hq : OpenTest M (fun v : Env (k+1) => Q (drop v) (num (v 0)))) :
    OpenTest M (fun v G => ∀ n, Q v n G) :=
  ((exNat h (fun v n G => ¬ Q v n G) (hq.neg h)).neg h).congr fun _ _ _ _ => by simp

theorem stabilize {T : Set (Reservoir M) → Prop}
    (ht : OpenTest M (fun _ : Env 0 => T)) {G : Set (Reservoir M)}
    (hg : Generic G) (he : T G) : ∃ p ∈ G, ∀ H, Generic H → p ∈ H → T H := by
  obtain ⟨_,_,hf⟩ := ht
  have tr := hf Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨p,hp,hr⟩ := (tr G hg).mp he
  exact ⟨p,hp,fun H hh hph => (tr H hh).mpr ⟨p,hph,hr⟩⟩

end OpenTest

end Idempotent_Ultrafilters.Universe
