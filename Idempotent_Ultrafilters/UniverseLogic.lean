module

public import Idempotent_Ultrafilters.Extension

/-! # Parametric definability in a transitive set

Every predicate in the calculus is witnessed by a membership formula
and a finite tuple of parameters in the model. Terms are interpreted by
their definable graphs. All correctness statements are relative to
assignments of arguments in the specified domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Set ForcingName

abbrev V := ZFSet.{0}

variable {n m k l : ℕ} {M : Set V}

def liftIndex (u : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cons 0 fun i => (u i).succ

theorem cons_comp (x : V) (v : Fin m → V) (u : Fin n → Fin m) :
    Fin.cons x v ∘ liftIndex u = Fin.cons x (v ∘ u) := by
  funext i
  cases i using Fin.cases <;> simp [liftIndex]

def subst : {n m : ℕ} → Formula n → (Fin n → Fin m) → Formula m
  | _, _, .eq i j, u => .eq (u i) (u j)
  | _, _, .mem i j, u => .mem (u i) (u j)
  | _, _, .neg a, u => .neg (subst a u)
  | _, _, .and a b, u => .and (subst a u) (subst b u)
  | _, _, .ex a, u => .ex (subst a (liftIndex u))

theorem sat_subst (φ : Formula n) (u : Fin n → Fin m) (v : Fin m → V) :
    (subst φ u).sat M v ↔ φ.sat M (v ∘ u) := by
  induction φ generalizing m with
  | eq | mem => rfl
  | and a b ih jh => simp [subst,Formula.sat,ih,jh]
  | neg a ih => simp [subst,Formula.sat,ih]
  | ex a ih => simp [subst,Formula.sat,ih,cons_comp]

def joinIndex (u : Fin n → Fin m) (s : Fin k → Fin l) : Fin (n+k) → Fin (m+l) :=
  Fin.append (fun i => Fin.castAdd l (u i)) (fun j => Fin.natAdd m (s j))

theorem append_comp (v : Fin m → V) (a : Fin l → V)
    (u : Fin n → Fin m) (s : Fin k → Fin l) :
    Fin.append v a ∘ joinIndex u s = Fin.append (v ∘ u) (a ∘ s) := by
  funext i
  cases i using Fin.addCases <;> simp [joinIndex]

def Definable (M : Set V) {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  ∃ (k : ℕ) (a : Fin k → V), (∀ i, a i ∈ M) ∧ ∃ φ : Formula (n+k),
    ∀ v, (∀ i, v i ∈ M) → (P v ↔ φ.sat M (Fin.append v a))

namespace Definable

variable {P Q : (Fin n → V) → Prop}

theorem congr (h : Definable M P)
    (he : ∀ v, (∀ i, v i ∈ M) → (P v ↔ Q v)) : Definable M Q := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  exact ⟨k,a,ha,φ,fun v hv => (he v hv).symm.trans (hφ v hv)⟩

theorem reindex (h : Definable M P) (u : Fin n → Fin m) :
    Definable M (fun v => P (v ∘ u)) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  refine ⟨k,a,ha,subst φ (joinIndex u id),fun v hv => ?_⟩
  rw [sat_subst,append_comp]
  exact hφ _ (fun _ => hv _)

theorem neg (h : Definable M P) : Definable M (fun v => ¬P v) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  exact ⟨k,a,ha,φ.neg,fun v hv => not_congr (hφ v hv)⟩

theorem and (h : Definable M P) (g : Definable M Q) :
    Definable M (fun v => P v ∧ Q v) := by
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

theorem or (h : Definable M P) (g : Definable M Q) :
    Definable M (fun v => P v ∨ Q v) :=
  (h.neg.and g.neg).neg.congr fun _ _ => by tauto

theorem imp (h : Definable M P) (g : Definable M Q) :
    Definable M (fun v => P v → Q v) :=
  (h.and g.neg).neg.congr fun _ _ => by tauto

theorem iff (h : Definable M P) (g : Definable M Q) :
    Definable M (fun v => P v ↔ Q v) :=
  ((h.imp g).and (g.imp h)).congr fun _ _ => by tauto

def bindIndex (n k : ℕ) : Fin (n+1+k) → Fin (n+k+1) :=
  Fin.append (Fin.cons 0 (fun i : Fin n => (Fin.castAdd k i).succ))
    (fun j : Fin k => (Fin.natAdd n j).succ)

theorem bind_comp (v : Fin n → V) (a : Fin k → V) (x : V) :
    Fin.cons x (Fin.append v a) ∘ bindIndex n k = Fin.append (Fin.cons x v) a := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.cases <;> simp [bindIndex]
  | right i => simp [bindIndex]

theorem cons_mem {v : Fin n → V} {x : V} (hx : x ∈ M) (hv : ∀ i, v i ∈ M) :
    ∀ i, (Fin.cons x v : Fin (n+1) → V) i ∈ M := by
  intro i
  cases i using Fin.cases <;> simp [hx,hv]

theorem ex {R : (Fin (n+1) → V) → Prop} (h : Definable M R) :
    Definable M (fun v => ∃ x ∈ M, R (Fin.cons x v)) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  refine ⟨k,a,ha,(subst φ (bindIndex n k)).ex,fun v hv => ?_⟩
  simp only [Formula.sat,sat_subst,bind_comp]
  exact exists_congr fun x => and_congr_right fun hx => hφ _ (cons_mem hx hv)

theorem all {R : (Fin (n+1) → V) → Prop} (h : Definable M R) :
    Definable M (fun v => ∀ x ∈ M, R (Fin.cons x v)) :=
  h.neg.ex.neg.congr fun _ _ => by simp

theorem separate {R : (Fin 1 → V) → Prop} (h : Definable M R)
    (hM : TransitiveZF M) {x : V} (hx : x ∈ M) :
    ∃ y ∈ M, ∀ z, z ∈ y ↔ z ∈ x ∧ R (fun _ => z) := by
  obtain ⟨k,a,ha,φ,hφ⟩ := h
  let idx : Fin (1+k) → Fin (k+1) := Fin.append (fun _ : Fin 1 => 0) Fin.succ
  obtain ⟨y,hy,hz⟩ := hM.separates k (subst φ idx) a ha x hx
  refine ⟨y,hy,fun z => (hz z).trans (and_congr_right fun hzx => ?_)⟩
  have e : Fin.cons z a ∘ idx = Fin.append (fun _ : Fin 1 => z) a := by
    funext i
    cases i using Fin.addCases <;> simp [idx]
  rw [sat_subst,e]
  exact (hφ _ (fun _ => hM.transitive hx hzx)).symm

end Definable

structure Term (M : Set V) {n : ℕ} (f : (Fin n → V) → V) : Prop where
  closed : ∀ v, (∀ i, v i ∈ M) → f v ∈ M
  graph : Definable M (fun v : Fin (n+1) → V => v 0 = f (Fin.tail v))

namespace Term

variable {f g : (Fin n → V) → V}

theorem of_graph (hf : ∀ v, (∀ i, v i ∈ M) → f v ∈ M)
    (hg : Definable M (fun v : Fin (n+1) → V => v 0 = f (Fin.tail v))) : Term M f :=
  ⟨hf,hg⟩

theorem var (M : Set V) (i : Fin n) : Term M (fun v => v i) := by
  refine ⟨fun _ h => h i,0,Fin.elim0,(fun j => Fin.elim0 j),
    .eq (Fin.castAdd 0 0) (Fin.castAdd 0 i.succ),fun v _ => ?_⟩
  simp only [Formula.sat,Fin.append_left]
  rfl

theorem param {a : V} (ha : a ∈ M) : Term M (fun _ : Fin n → V => a) := by
  refine ⟨fun _ _ => ha,1,(fun _ => a),(fun _ => ha),
    .eq (Fin.castAdd 1 0) (Fin.natAdd (n+1) 0),fun v _ => ?_⟩
  simp only [Formula.sat,Fin.append_left,Fin.append_right]

theorem reindex (h : Term M f) (u : Fin n → Fin m) :
    Term M (fun v => f (v ∘ u)) := by
  refine ⟨fun v hv => h.closed _ (fun _ => hv _),?_⟩
  apply (h.graph.reindex (liftIndex u)).congr
  intro v _
  have ht : Fin.tail (v ∘ liftIndex u) = Fin.tail v ∘ u := by
    funext i
    simp [Fin.tail,liftIndex]
  rw [ht]
  simp [liftIndex]

theorem bind {R : (Fin (n+1) → V) → Prop} (h : Term M f) (hR : Definable M R) :
    Definable M (fun v => R (Fin.cons (f v) v)) := by
  apply (h.graph.and hR).ex.congr
  intro v hv
  simp [h.closed v hv]

theorem eq (h : Term M f) (k : Term M g) : Definable M (fun v => f v = g v) := by
  simpa using h.bind k.graph

theorem mem (h : Term M f) (k : Term M g) : Definable M (fun v => f v ∈ g v) := by
  have r : Definable M (fun v : Fin (n+2) → V => v 1 ∈ v 0) := by
    refine ⟨0,Fin.elim0,(fun i => Fin.elim0 i),
      .mem (Fin.castAdd 0 1) (Fin.castAdd 0 0),fun v _ => ?_⟩
    simp [Formula.sat]
  simpa [Function.comp_def] using h.bind ((k.reindex (Fin.succ (n := n))).bind r)

theorem unordered (h : Term M f) (k : Term M g) (hM : TransitiveZF M) :
    Term M (fun v => ({f v,g v} : V)) := by
  have hc (v) (hv : ∀ i, v i ∈ M) := hM.pairing _ (h.closed v hv) _ (k.closed v hv)
  refine ⟨hc,?_⟩
  let u : Fin n → Fin (n+2) := fun i => i.succ.succ
  have h0 := Term.var M (0 : Fin (n+2))
  have h1 := Term.var M (1 : Fin (n+2))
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

theorem singleton (h : Term M f) (hM : TransitiveZF M) :
    Term M (fun v => ({f v} : V)) := by
  simpa using h.unordered h hM

theorem pair (h : Term M f) (k : Term M g) (hM : TransitiveZF M) :
    Term M (fun v => ZFSet.pair (f v) (g v)) :=
  (h.singleton hM).unordered (h.unordered k hM) hM

end Term

end Idempotent_Ultrafilters.Universe
