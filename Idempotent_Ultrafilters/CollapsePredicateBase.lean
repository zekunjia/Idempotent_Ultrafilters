module

public import Idempotent_Ultrafilters.CollapseSite

/-!
# Uniform formulas on collapse sites

A single membership formula must work in all transitive universes. We
keep the collapse index as the last free argument of every formula, so
that ordinary substitution and quantification never add parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Spec

open ForcingName

structure World where
  M : Set V
  zf : TransitiveZF M
  K : V
  hk : K ∈ M

noncomputable abbrev World.S (w : World) := site w.zf w.hk

variable {n m k : ℕ}

def Defn (P : World → Env n → Prop) : Prop :=
  ∃ φ : Formula (n+1), ∀ w v, (∀ i, v i ∈ w.M) →
    (P w v ↔ φ.sat w.M (Fin.append v (fun _ : Fin 1 => w.K)))

namespace Defn

variable {P Q : World → Env n → Prop}

theorem congr (h : Defn P)
    (he : ∀ w v, (∀ i, v i ∈ w.M) → (P w v ↔ Q w v)) : Defn Q := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ,fun w v hv => (he w v hv).symm.trans (hφ w v hv)⟩

theorem reindex (h : Defn P) (u : Fin n → Fin m) :
    Defn (fun w v => P w (v ∘ u)) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨subst φ (joinIndex u id),fun w v hv => ?_⟩
  rw [sat_subst,append_comp]
  exact hφ w _ (fun _ => hv _)

theorem neg (h : Defn P) : Defn (fun w v => ¬P w v) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.neg,fun w v hv => not_congr (hφ w v hv)⟩

theorem and (h : Defn P) (g : Defn Q) : Defn (fun w v => P w v ∧ Q w v) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ.and ψ,fun w v hv => and_congr (hφ w v hv) (hψ w v hv)⟩

theorem or (h : Defn P) (g : Defn Q) : Defn (fun w v => P w v ∨ Q w v) :=
  (h.neg.and g.neg).neg.congr fun _ _ _ => by tauto

theorem imp (h : Defn P) (g : Defn Q) : Defn (fun w v => P w v → Q w v) :=
  (h.and g.neg).neg.congr fun _ _ _ => by tauto

theorem iff (h : Defn P) (g : Defn Q) : Defn (fun w v => P w v ↔ Q w v) :=
  ((h.imp g).and (g.imp h)).congr fun _ _ _ => by tauto

theorem ex {R : World → Env (n+1) → Prop} (h : Defn R) :
    Defn (fun w v => ∃ x ∈ w.M, R w (Fin.cons x v)) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨(subst φ (Definable.bindIndex n 1)).ex,fun w v hv => ?_⟩
  simp only [Formula.sat,sat_subst,Definable.bind_comp]
  exact exists_congr fun x => and_congr_right fun hx => hφ w _ (Definable.cons_mem hx hv)

theorem all {R : World → Env (n+1) → Prop} (h : Defn R) :
    Defn (fun w v => ∀ x ∈ w.M, R w (Fin.cons x v)) :=
  h.neg.ex.neg.congr fun _ _ _ => by simp

end Defn

structure UTerm (f : World → Env n → V) : Prop where
  closed : ∀ w v, (∀ i, v i ∈ w.M) → f w v ∈ w.M
  graph : Defn (fun w (v : Env (n+1)) => v 0 = f w (drop v))

namespace UTerm

variable {f g : World → Env n → V}

theorem var (i : Fin n) : UTerm (fun _ v => v i) := by
  refine ⟨fun _ _ h => h i,.eq (Fin.castAdd 1 0) (Fin.castAdd 1 i.succ),fun w v _ => ?_⟩
  simp only [Formula.sat,Fin.append_left]
  rfl

theorem index : UTerm (fun w (_ : Env n) => w.K) := by
  refine ⟨fun w _ _ => w.hk,.eq (Fin.castAdd 1 0) (Fin.natAdd (n+1) 0),fun w v _ => ?_⟩
  simp only [Formula.sat,Fin.append_left,Fin.append_right]

theorem reindex (h : UTerm f) (u : Fin n → Fin m) :
    UTerm (fun w v => f w (v ∘ u)) := by
  refine ⟨fun w v hv => h.closed w _ (fun _ => hv _),?_⟩
  apply (h.graph.reindex (liftIndex u)).congr
  intro w v _
  have ht : drop (v ∘ liftIndex u) = drop v ∘ u := by
    funext i
    simp [liftIndex,drop]
  rw [ht]
  simp [liftIndex]

theorem weaken (h : UTerm f) : UTerm (fun w (v : Env (n+1)) => f w (drop v)) :=
  h.reindex Fin.succ

theorem bind {R : World → Env (n+1) → Prop} (h : UTerm f) (hR : Defn R) :
    Defn (fun w v => R w (Fin.cons (f w v) v)) := by
  apply (h.graph.and hR).ex.congr
  intro w v hv
  simp [h.closed w v hv]

theorem eq (h : UTerm f) (k : UTerm g) : Defn (fun w v => f w v = g w v) := by
  simpa using h.bind k.graph

theorem mem (h : UTerm f) (k : UTerm g) : Defn (fun w v => f w v ∈ g w v) := by
  have r : Defn (fun _ (v : Env (n+2)) => v 1 ∈ v 0) := by
    refine ⟨.mem (Fin.castAdd 1 1) (Fin.castAdd 1 0),fun w v _ => ?_⟩
    simp only [Formula.sat,Fin.append_left]
  simpa [Function.comp_def] using h.bind ((k.reindex (Fin.succ (n := n))).bind r)

theorem by_membership (hc : ∀ w v, (∀ i, v i ∈ w.M) → f w v ∈ w.M)
    (hm : Defn (fun w (v : Env (n+1)) => v 0 ∈ f w (drop v))) : UTerm f := by
  refine ⟨hc,?_⟩
  have t := (var (0 : Fin (n+2))).mem (var 1)
  apply (t.iff (hm.reindex (liftIndex Fin.succ))).all.congr
  intro w v hv
  simp only [cons_comp,Fin.cons_zero,Fin.cons_one,drop_cons]
  exact ⟨fun he => w.zf.extensionality (hv 0) (hc w (drop v) (fun i => hv i.succ)) he,
    fun e x _ => by rw [e]; rfl⟩

theorem unordered (h : UTerm f) (k : UTerm g) :
    UTerm (fun w v => ({f w v,g w v} : V)) := by
  apply by_membership (fun w v hv => w.zf.pairing _ (h.closed w v hv) _ (k.closed w v hv))
  have x := var (0 : Fin (n+1))
  exact ((x.eq h.weaken).or (x.eq k.weaken)).congr fun _ _ _ => ZFSet.mem_pair.symm

theorem singleton (h : UTerm f) : UTerm (fun w v => ({f w v} : V)) := by
  simpa using h.unordered h

theorem pair (h : UTerm f) (k : UTerm g) :
    UTerm (fun w v => ZFSet.pair (f w v) (g w v)) :=
  h.singleton.unordered (h.unordered k)

theorem relation {r : World → Env n → V} (hr : UTerm r) (hf : UTerm f) (hg : UTerm g) :
    Defn (fun w v => ZFSet.pair (f w v) (g w v) ∈ r w v) :=
  (hf.pair hg).mem hr

end UTerm

theorem top (k : ℕ) : UTerm (fun _ (v : Env (k+1)) => v 0) := UTerm.var 0

theorem allValue (P : World → Env k → V → Prop)
    (h : Defn (fun w (v : Env (k+1)) => P w (drop v) (v 0))) :
    Defn (fun w v => ∀ x ∈ w.M, P w v x) :=
  h.all.congr fun _ _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem exValue (P : World → Env k → V → Prop)
    (h : Defn (fun w (v : Env (k+1)) => P w (drop v) (v 0))) :
    Defn (fun w v => ∃ x ∈ w.M, P w v x) :=
  h.ex.congr fun _ _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem bex {x : World → Env k → V} (hx : UTerm x) (P : World → Env k → V → Prop)
    (h : Defn (fun w (v : Env (k+1)) => P w (drop v) (v 0))) :
    Defn (fun w v => ∃ a ∈ x w v, P w v a) := by
  have he := ((top k).mem hx.weaken).and h
  apply he.ex.congr
  intro w v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨a,_,e,t⟩ => ⟨a,e,t⟩,fun ⟨a,e,t⟩ =>
    ⟨a,w.zf.transitive (hx.closed w v hv) e,e,t⟩⟩

theorem ball {x : World → Env k → V} (hx : UTerm x) (P : World → Env k → V → Prop)
    (h : Defn (fun w (v : Env (k+1)) => P w (drop v) (v 0))) :
    Defn (fun w v => ∀ a ∈ x w v, P w v a) := by
  have he := ((top k).mem hx.weaken).imp h
  apply he.all.congr
  intro w v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun t a e => t a (w.zf.transitive (hx.closed w v hv) e) e,fun t a _ => t a⟩

end Idempotent_Ultrafilters.Universe.Collapse.Spec
