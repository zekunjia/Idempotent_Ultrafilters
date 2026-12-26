module

public import Idempotent_Ultrafilters.UniverseLayers

/-! # First-order definitions with a restricted parameter class -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set
variable {S T : Set V} {n m k : ℕ}

def Named (M S : Set V) {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  ∃ (k : ℕ) (a : Fin k → V), (∀ i, a i ∈ M ∩ S) ∧ ∃ φ : Formula (n+k),
    ∀ v, (∀ i, v i ∈ M) → (P v ↔ φ.sat M (Fin.append v a))

namespace Named

open Definable

variable {P Q : (Fin n → V) → Prop}

theorem congr (h : Named M S P)
    (he : ∀ v, (∀ i, v i ∈ M) → (P v ↔ Q v)) : Named M S Q := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  exact ⟨k,a,ha,φ,fun v hv => (he v hv).symm.trans (hφ v hv)⟩

theorem reindex (h : Named M S P) (u : Fin n → Fin m) :
    Named M S (fun v => P (v ∘ u)) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  refine ⟨k,a,ha,subst φ (joinIndex u id),fun v hv => ?_⟩
  rw [sat_subst,append_comp]
  exact hφ _ (fun _ => hv _)

theorem neg (h : Named M S P) : Named M S (fun v => ¬P v) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  exact ⟨k,a,ha,φ.neg,fun v hv => not_congr (hφ v hv)⟩

theorem and (h : Named M S P) (g : Named M S Q) :
    Named M S (fun v => P v ∧ Q v) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  obtain ⟨l,b,hb,ψ,hψ⟩ := g
  refine ⟨k+l,Fin.append a b,?_,.and (subst φ (joinIndex id (Fin.castAdd l)))
    (subst ψ (joinIndex id (Fin.natAdd k))),fun v hv => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · have f : Fin.append a b ∘ Fin.castAdd l = a := funext (Fin.append_left a b)
    have j : Fin.append a b ∘ Fin.natAdd k = b := funext (Fin.append_right a b)
    rw [Formula.sat,sat_subst,sat_subst,append_comp,append_comp,f,j]
    exact and_congr (hφ v hv) (hψ v hv)

theorem or (h : Named M S P) (g : Named M S Q) :
    Named M S (fun v => P v ∨ Q v) :=
  (h.neg.and g.neg).neg.congr fun _ _ => by tauto

theorem imp (h : Named M S P) (g : Named M S Q) :
    Named M S (fun v => P v → Q v) :=
  (h.and g.neg).neg.congr fun _ _ => by tauto

theorem iff (h : Named M S P) (g : Named M S Q) :
    Named M S (fun v => P v ↔ Q v) :=
  ((h.imp g).and (g.imp h)).congr fun _ _ => by tauto

theorem ex {R : (Fin (n+1) → V) → Prop} (h : Named M S R) :
    Named M S (fun v => ∃ x ∈ M, R (Fin.cons x v)) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  refine ⟨k,a,ha,(subst φ (bindIndex n k)).ex,fun v hv => ?_⟩
  simp only [Formula.sat,sat_subst,bind_comp]
  exact exists_congr fun x => and_congr_right fun hx => hφ _ (cons_mem hx hv)

theorem all {R : (Fin (n+1) → V) → Prop} (h : Named M S R) :
    Named M S (fun v => ∀ x ∈ M, R (Fin.cons x v)) :=
  h.neg.ex.neg.congr fun _ _ => by simp

end Named

structure Expr (M S : Set V) {n : ℕ} (f : (Fin n → V) → V) : Prop where
  closed : ∀ v, (∀ i, v i ∈ M) → f v ∈ M
  graph : Named M S (fun v : Fin (n+1) → V => v 0 = f (Fin.tail v))

namespace Expr

variable {f g : (Fin n → V) → V}

theorem of_graph (hf : ∀ v, (∀ i, v i ∈ M) → f v ∈ M)
    (hg : Named M S (fun v : Fin (n+1) → V => v 0 = f (Fin.tail v))) : Expr M S f :=
  ⟨hf,hg⟩

theorem var (M S : Set V) (i : Fin n) : Expr M S (fun v => v i) := by
  refine ⟨fun _ h => h i,0,Fin.elim0,(fun j => Fin.elim0 j),
    .eq (Fin.castAdd 0 0) (Fin.castAdd 0 i.succ),fun v _ => ?_⟩
  simp only [Formula.sat,Fin.append_left]
  rfl

theorem param {a : V} (ha : a ∈ M ∩ S) : Expr M S (fun _ : Fin n → V => a) := by
  refine ⟨fun _ _ => ha.1,1,(fun _ => a),(fun _ => ha),
    .eq (Fin.castAdd 1 0) (Fin.natAdd (n+1) 0),fun v _ => ?_⟩
  simp only [Formula.sat,Fin.append_left,Fin.append_right]

theorem reindex (h : Expr M S f) (u : Fin n → Fin m) :
    Expr M S (fun v => f (v ∘ u)) := by
  refine ⟨fun v hv => h.closed _ (fun _ => hv _),?_⟩
  apply (h.graph.reindex (liftIndex u)).congr
  intro v _
  have ht : Fin.tail (v ∘ liftIndex u) = Fin.tail v ∘ u := by
    funext i
    simp [Fin.tail,liftIndex]
  rw [ht]
  simp [liftIndex]

theorem bind {R : (Fin (n+1) → V) → Prop} (h : Expr M S f) (hR : Named M S R) :
    Named M S (fun v => R (Fin.cons (f v) v)) := by
  apply (h.graph.and hR).ex.congr
  intro v hv
  simp [h.closed v hv]

theorem eq (h : Expr M S f) (k : Expr M S g) : Named M S (fun v => f v = g v) := by
  simpa using h.bind k.graph

theorem mem (h : Expr M S f) (k : Expr M S g) : Named M S (fun v => f v ∈ g v) := by
  have r : Named M S (fun v : Fin (n+2) → V => v 1 ∈ v 0) := by
    refine ⟨0,Fin.elim0,(fun i => Fin.elim0 i),
      .mem (Fin.castAdd 0 1) (Fin.castAdd 0 0),fun v _ => ?_⟩
    simp [Formula.sat]
  simpa [Function.comp_def] using h.bind ((k.reindex (Fin.succ (n := n))).bind r)

theorem unordered (h : Expr M S f) (k : Expr M S g) (hM : TransitiveZF M) :
    Expr M S (fun v => ({f v,g v} : V)) := by
  have hc (v) (hv : ∀ i, v i ∈ M) := hM.pairing _ (h.closed v hv) _ (k.closed v hv)
  refine ⟨hc,?_⟩
  let u : Fin n → Fin (n+2) := fun i => i.succ.succ
  have h0 := Expr.var M S (0 : Fin (n+2))
  have h1 := Expr.var M S (1 : Fin (n+2))
  apply ((h0.mem h1).iff ((h0.eq (h.reindex u)).or (h0.eq (k.reindex u)))).all.congr
  intro v hv
  have ht (x : V) : (Fin.cons x v : Fin (n+2) → V) ∘ u = Fin.tail v := by
    funext i
    simp [u,Fin.tail]
  simp only [ht,Fin.cons_zero,Fin.cons_one]
  constructor
  · intro he
    apply hM.extensionality (hv 0) (hc (Fin.tail v) (fun i => hv i.succ))
    exact fun x hx => (he x hx).trans ZFSet.mem_pair.symm
  · intro he x _
    rw [he,ZFSet.mem_pair]

theorem singleton (h : Expr M S f) (hM : TransitiveZF M) :
    Expr M S (fun v => ({f v} : V)) := by
  simpa using h.unordered h hM

theorem pair (h : Expr M S f) (k : Expr M S g) (hM : TransitiveZF M) :
    Expr M S (fun v => ZFSet.pair (f v) (g v)) :=
  (h.singleton hM).unordered (h.unordered k hM) hM

end Expr

variable {P : Env n → Prop} {f : Env n → V}

theorem Named.forget (h : Named M S P) : Definable M P := by
  obtain ⟨k,a,ha,e⟩ := h
  exact ⟨k,a,fun i => (ha i).1,e⟩

theorem Named.mono (h : Named M S P) (hs : S ⊆ T) : Named M T P := by
  obtain ⟨k,a,ha,e⟩ := h
  exact ⟨k,a,fun i => ⟨(ha i).1,hs (ha i).2⟩,e⟩

theorem Expr.weaken (h : Expr M S f) : Expr M S (fun v : Env (n+1) => f (drop v)) :=
  h.reindex Fin.succ

theorem top (M S : Set V) (k : ℕ) : Expr M S (fun v : Env (k+1) => v 0) :=
  Expr.var M S 0

theorem Named.someValue (P : Env k → V → Prop)
    (h : Named M S (fun v : Env (k+1) => P (drop v) (v 0))) :
    Named M S (fun v => ∃ x ∈ M, P v x) :=
  h.ex.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem Named.allValue (P : Env k → V → Prop)
    (h : Named M S (fun v : Env (k+1) => P (drop v) (v 0))) :
    Named M S (fun v => ∀ x ∈ M, P v x) :=
  h.all.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

end Idempotent_Ultrafilters.Universe
