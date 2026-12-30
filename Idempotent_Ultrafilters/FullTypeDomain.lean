module

public import Idempotent_Ultrafilters.UniverseGraphBy
public import Idempotent_Ultrafilters.UniverseReadAt
public import Idempotent_Ultrafilters.LambdaSKSound

/-! # Full simple type spaces relative to a transitive ZF model

At each arrow type the elements are exactly the total function graphs
belonging to the model, not all maps in the metatheory. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}

def dom (M : Set V) : Ty → V
  | .N => ZFSet.omega
  | .arr σ τ =>
    ZFSet.sep (fun f => Functional f ∧
      ∀ x ∈ dom M σ, ∃ y ∈ dom M τ, ZFSet.pair x y ∈ f)
      (internalPower M (ZFSet.prod (dom M σ) (dom M τ)))

theorem dom_mem (h : TransitiveZF M) (t : Ty) : dom M t ∈ M := by
  induction t with
  | N => exact h.infinity
  | arr σ τ a b =>
    have d := ((Term.param (n := 0) a).product (Term.param b) h).internalPower h
    refine (d.comprehend h (fun _ f => Functional f ∧
      ∀ x ∈ dom M σ, ∃ y ∈ dom M τ, ZFSet.pair x y ∈ f) ?_).closed Fin.elim0 (fun i => Fin.elim0 i)
    apply (functional_def h (first M 0)).and
    apply Tower.ball h (Term.param a)
    apply Tower.bex h (Term.param b)
    exact (first M 0).weaken.weaken.relation (first M 1).weaken (first M 2) h

variable {f g x : V}

theorem arrow_iff : f ∈ dom M (σ ⇒ₜ τ) ↔
    (f ∈ M ∧ f ⊆ ZFSet.prod (dom M σ) (dom M τ)) ∧ Functional f ∧
      ∀ x ∈ dom M σ, ∃ y ∈ dom M τ, ZFSet.pair x y ∈ f := by
  rw [dom,ZFSet.mem_sep,mem_internalPower]

def val (f x : V) := applyGraph (checkedGraph f) x

theorem eval_at (hf : f ∈ dom M (σ ⇒ₜ τ)) (hx : x ∈ dom M σ) :
    val f x ∈ dom M τ ∧ ZFSet.pair x (val f x) ∈ f := by
  obtain ⟨_,func,total⟩ := arrow_iff.mp hf
  obtain ⟨y,hy,p⟩ := total _ hx
  rw [val,checkedGraph,ite_eq_left func,func.apply_eq p]
  exact ⟨hy,p⟩

theorem val_term (h : TransitiveZF M) {F X : Env k → V} (tf : Term M F) (tx : Term M X) :
    Term M (fun v => val (F v) (X v)) := by
  have d := functional_def h tf.weaken
  have t : Term M (fun v => checkedGraph (F v)) := by
    apply Term.of_graph
    · intro v hv
      unfold checkedGraph
      split
      · exact tf.closed v hv
      · exact h.empty
    apply ((d.and ((first M k).eq tf.weaken)).or
      (d.neg.and ((first M k).eq (Term.param h.empty)))).congr
    intro v _
    change _ ↔ v 0 = checkedGraph (F (drop v))
    by_cases e : Functional (F (drop v)) <;> simp [checkedGraph,e]
  exact t.app tx h (fun _ _ => checkedFunctional _)

def build (M : Set V) (σ τ : Ty) (F : V → V) : V :=
  ZFSet.sep (fun z => ∃ x ∈ dom M σ, z = ZFSet.pair x (F x))
    (ZFSet.prod (dom M σ) (dom M τ))

theorem build_term (h : TransitiveZF M) (σ τ : Ty) (F : Env k → V → V)
    (d : Term M (fun v : Env (k+1) => F (drop v) (v 0))) :
    Term M (fun v => build M σ τ (F v)) := by
  apply ((Term.param (n := k) (dom_mem h σ)).product (Term.param (dom_mem h τ)) h).comprehend h
    (fun v z => ∃ x ∈ dom M σ, z = ZFSet.pair x (F v x))
  apply Tower.bex h (Term.param (dom_mem h σ))
  have c : Term M (fun v : Env (k+2) => F (drop (drop v)) (v 0)) := by
    convert d.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1))) using 1
    funext v
    have e : drop (v ∘ liftIndex (Fin.succ : Fin k → Fin (k+1))) = drop (drop v) := by
      funext i
      simp [drop,liftIndex]
    rw [e]
    rfl
  exact (first M k).weaken.eq ((first M (k+1)).pair c h)

theorem build_pair {F : V → V} {y : V} : ZFSet.pair x y ∈ build M σ τ F ↔
    x ∈ dom M σ ∧ y ∈ dom M τ ∧ y = F x := by
  simp [build,ZFSet.mem_prod,ZFSet.pair_inj,and_assoc]
  tauto

theorem build_arrow (h : TransitiveZF M) {F : V → V}
    (tf : Term M (fun v : Env 1 => F (v 0))) (a : ∀ x ∈ dom M σ, F x ∈ dom M τ) :
    build M σ τ F ∈ dom M (σ ⇒ₜ τ) := by
  have m := (build_term h σ τ (fun _ : Env 0 => F) tf).closed Fin.elim0 (fun i => Fin.elim0 i)
  refine arrow_iff.mpr ⟨⟨m,fun _ e => (ZFSet.mem_sep.mp e).1⟩,?_,?_⟩
  · intro x y z e d
    exact (build_pair.mp e).2.2.trans (build_pair.mp d).2.2.symm
  · exact fun x hx => ⟨_,a x hx,build_pair.mpr ⟨hx,a x hx,rfl⟩⟩

theorem build_apply {F : V → V} (hx : x ∈ dom M σ) (hy : F x ∈ dom M τ) :
    val (build M σ τ F) x = F x := by
  have u : Functional (build M σ τ F) := fun _ _ _ a b =>
    (build_pair.mp a).2.2.trans (build_pair.mp b).2.2.symm
  rw [val,checkedGraph,ite_eq_left u]
  exact u.apply_eq (build_pair.mpr ⟨hx,hy,rfl⟩)

theorem arrow_ext (hf : f ∈ dom M (σ ⇒ₜ τ)) (hg : g ∈ dom M (σ ⇒ₜ τ))
    (e : ∀ x ∈ dom M σ, val f x = val g x) : f = g := by
  have sub {a b : V} (ha : a ∈ dom M (σ ⇒ₜ τ)) (hb : b ∈ dom M (σ ⇒ₜ τ))
      (p : ∀ x ∈ dom M σ, val a x = val b x) : a ⊆ b := by
    intro z hz
    obtain ⟨x,hx,y,_,rfl⟩ := ZFSet.mem_prod.mp ((arrow_iff.mp ha).1.2 hz)
    have eq := (arrow_iff.mp ha).2.1 hz (eval_at ha hx).2
    rw [eq,p x hx]
    exact (eval_at hb hx).2
  exact ZFSet.ext fun _ => ⟨fun hz => sub hf hg e hz,
    fun hz => sub hg hf (fun x hx => (e x hx).symm) hz⟩

end

end Idempotent_Ultrafilters.Universe.FullType
