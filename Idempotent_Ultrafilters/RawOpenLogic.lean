module

public import Idempotent_Ultrafilters.RawOpen

/-! # Boolean operations on ground descriptions of open tests

A witness set is not required to be closed under strengthening.
Its downward closure permits simultaneous witnesses; a condition
avoiding this closure witnesses negation. The decision set is ground
definable with the same finite tuple of parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OpenTest

open ForcingName

variable {M : Set V} {k : ℕ} {T U : Test M k}
  {F : Env k → V → Prop} {G : Set (Reservoir M)}

private def Below (h : TransitiveZF M) (F : Env k → V → Prop) (v : Env k) (p : V) :=
  ∃ q ∈ (reservoirSite h).carrier, (reservoirSite h).refines p q ∧ F v q

private def Avoids (h : TransitiveZF M) (F : Env k → V → Prop) (v : Env k) (p : V) :=
  ∀ q ∈ (reservoirSite h).carrier, (reservoirSite h).refines q p → ¬Below h F v q

private theorem raise (hd : Definable M (fun v : Env (k+1) => F (drop v) (v 0))) :
    Definable M (fun v : Env (k+2) => F (drop (drop v)) (v 0)) := by
  apply (hd.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1)))).congr
  intro v _
  have e : drop (v ∘ liftIndex (Fin.succ : Fin k → Fin (k+1))) = drop (drop v) := by
    funext i
    simp [drop,liftIndex]
  rw [e]
  simp [liftIndex]

private theorem below_def (h : TransitiveZF M)
    (hd : Definable M (fun v : Env (k+1) => F (drop v) (v 0))) :
    Definable M (fun v : Env (k+1) => Below h F (drop v) (v 0)) := by
  unfold Below
  apply Tower.bex h (Term.param (reservoirSite h).inside)
  exact ((reservoirSite h).test (first M k).weaken (first M (k+1))).and (raise hd)

private theorem avoids_def (h : TransitiveZF M)
    (hd : Definable M (fun v : Env (k+1) => F (drop v) (v 0))) :
    Definable M (fun v : Env (k+1) => Avoids h F (drop v) (v 0)) := by
  unfold Avoids
  apply Tower.ball h (Term.param (reservoirSite h).inside)
  exact ((reservoirSite h).test (first M (k+1)) (first M k).weaken).imp
    (raise (below_def h hd)).neg

private theorem witness (h : TransitiveZF M) (hg : Generic G) {v : Env k} {p : Reservoir M}
    (hp : p ∈ G) (hb : Below h F v (real p.val)) : ∃ q ∈ G, F v (real q.val) := by
  obtain ⟨c,hc,hle,he⟩ := hb
  obtain ⟨q,rfl⟩ := ((reservoirSite h).elements c).mp hc
  exact ⟨q,hg.1.upward hp (((reservoirSite h).law _ _).mp hle),he⟩

private theorem decide (h : TransitiveZF M) (hg : Generic G)
    (hd : Definable M (fun v : Env (k+1) => F (drop v) (v 0)))
    {v : Env k} (hv : ∀ i, v i ∈ M) :
    ∃ p ∈ G, Below h F v (real p.val) ∨ Avoids h F v (real p.val) := by
  let S := reservoirSite h
  obtain ⟨t,ht,he⟩ := ((below_def h hd).or (avoids_def h hd)).slice h S.inside hv
  have eq (p : Reservoir M) : S.code p ∈ t ↔ Below h F v (S.code p) ∨ Avoids h F v (S.code p) :=
    by rw [he,and_iff_right (S.point p),drop_cons,Fin.cons_zero]
  have dense : Dense {p | S.code p ∈ t} := by
    intro p
    by_cases hh : ∃ q ≤ p, Below h F v (S.code q)
    · obtain ⟨q,hq,hb⟩ := hh
      exact ⟨q,(eq q).mpr (Or.inl hb),hq⟩
    refine ⟨p,(eq p).mpr (Or.inr ?_),le_rfl⟩
    intro c hc hl hb
    obtain ⟨q,rfl⟩ := (S.elements c).mp hc
    exact hh ⟨q,(S.law _ _).mp hl,hb⟩
  obtain ⟨p,hp,hpt⟩ := (hg.ground h).2 t ht dense
  exact ⟨p,hp,(eq p).mp hpt⟩

theorem neg (ht : OpenTest M T) (h : TransitiveZF M) :
    OpenTest M (fun v G => ¬T v G) := by
  obtain ⟨F,hd,hf⟩ := ht
  refine ⟨Avoids h F,avoids_def h hd,fun v hv G hg => ?_⟩
  change (¬T v G) ↔ _
  rw [hf v hv G hg]
  constructor
  · intro hn
    obtain ⟨p,hp,hb|ha⟩ := decide h hg hd hv
    · exact (hn (witness h hg hp hb)).elim
    exact ⟨p,hp,ha⟩
  · rintro ⟨p,hp,ha⟩ ⟨q,hq,hf'⟩
    obtain ⟨r,_,hrp,hrq⟩ := hg.1.common hp hq
    let S := reservoirSite h
    exact ha _ (S.point r) ((S.law r p).mpr hrp)
      ⟨_,S.point q,(S.law r q).mpr hrq,hf'⟩

theorem and (ht : OpenTest M T) (hu : OpenTest M U) (h : TransitiveZF M) :
    OpenTest M (fun v G => T v G ∧ U v G) := by
  obtain ⟨F,hd,hf⟩ := ht
  obtain ⟨K,hk,hg'⟩ := hu
  refine ⟨fun v p => Below h F v p ∧ Below h K v p,
    (below_def h hd).and (below_def h hk),fun v hv G hg => ?_⟩
  change (T v G ∧ U v G) ↔ _
  rw [hf v hv G hg,hg' v hv G hg]
  constructor
  · rintro ⟨⟨p,hp,he⟩,⟨q,hq,he'⟩⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hg.1.common hp hq
    let S := reservoirSite h
    exact ⟨r,hr,⟨_,S.point p,(S.law r p).mpr hrp,he⟩,
      ⟨_,S.point q,(S.law r q).mpr hrq,he'⟩⟩
  · rintro ⟨p,hp,hb,hc⟩
    exact ⟨witness h hg hp hb,witness h hg hp hc⟩

theorem or (ht : OpenTest M T) (hu : OpenTest M U) (h : TransitiveZF M) :
    OpenTest M (fun v G => T v G ∨ U v G) :=
  (((ht.neg h).and (hu.neg h) h).neg h).congr fun _ _ _ _ => by tauto

theorem imp (ht : OpenTest M T) (hu : OpenTest M U) (h : TransitiveZF M) :
    OpenTest M (fun v G => T v G → U v G) :=
  ((ht.and (hu.neg h) h).neg h).congr fun _ _ _ _ => by tauto

theorem iff (ht : OpenTest M T) (hu : OpenTest M U) (h : TransitiveZF M) :
    OpenTest M (fun v G => T v G ↔ U v G) :=
  ((ht.imp hu h).and (hu.imp ht h) h).congr fun _ _ _ _ => by tauto

end Idempotent_Ultrafilters.Universe.OpenTest
