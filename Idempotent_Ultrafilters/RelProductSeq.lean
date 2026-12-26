module

public import Idempotent_Ultrafilters.RelLimit
public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # Uniform coding of a sequence of products -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName

variable {M : Set V} {p r u q : Mixed.Family} {f g : ℕ → Mixed.Family}

theorem product_term (h : TransitiveZF M) {k : ℕ} {a b : Env k → Mixed.Family}
    (ha : Term M fun v => family (a v)) (hb : Term M fun v => family (b v)) :
    Term M fun v => family (product (reals M) (a v) (b v)) := by
  have hm (v : Env k) (hv : ∀ i, v i ∈ M) :=
    product_mem h (ha.closed v hv) (hb.closed v hv)
  apply Term.of_graph hm
  have z := first M (k+1)
  have hz := z.toReal h
  have ht : RealTerm M fun v : Env (k+2) =>
      traceOf (b (drop (drop v))) (asReal (v 0)) := by
    simpa only [mem_family,traceOf,shift] using reads h hz hb.weaken.weaken
  have test := (z.mem (first M k).weaken).iff
    ((z.mem (Term.param (reals_mem h))).and (ht.mem ha.weaken.weaken))
  apply test.all.congr
  intro v hv
  have eq (x : V) :
      (x ∈ family (reals M) ∧ real (traceOf (b (drop v)) (asReal x)) ∈ family (a (drop v))) ↔
      x ∈ family (product (reals M) (a (drop v)) (b (drop v))) := by
    rw [mem_family_iff,mem_family,mem_family_iff]
    constructor
    · rintro ⟨⟨A,hA,rfl⟩,he⟩
      rw [asReal_real] at he
      exact ⟨A,⟨hA,he⟩,rfl⟩
    · rintro ⟨A,⟨hA,he⟩,rfl⟩
      rw [asReal_real]
      exact ⟨⟨A,hA,rfl⟩,he⟩
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun e => h.extensionality (hv 0) (hm _ (fun i => hv i.succ))
    (fun x hx => (e x hx).trans (eq x)),fun e x _ => by rw [e]; exact (eq x).symm⟩

theorem asSeq (h : TransitiveZF M)
    (hf : Term M (fun v : Env 1 => family (f (num (v 0))))) : Seq M f := by
  obtain ⟨E,he,ee⟩ := hf.graph_mem h h.infinity
  have eq : E = omegaGraph (fun i => family (f i)) := by
    ext z
    rw [ee,mem_omegaGraph]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by rw [num_nat]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,nat_mem_omega i,by rw [num_nat]⟩
  unfold Seq
  exact eq ▸ he

theorem Seq.product (hf : Seq M f) (h : TransitiveZF M) (hg : Seq M g) :
    Seq M (fun n => Universe.product (reals M) (f n) (g n)) := by
  apply asSeq h
  exact product_term h (Diagonal.term h hf ((first M 0).num h))
    (Diagonal.term h hg ((first M 0).num h))

theorem Seq.product_right (hf : Seq M f) (h : TransitiveZF M) (hq : IsUF M q) :
    Seq M (fun n => Universe.product (reals M) (f n) q) := by
  apply asSeq h
  exact product_term h (Diagonal.term h hf ((first M 0).num h)) (Term.param hq.internal)

theorem Seq.product_left (hf : Seq M f) (h : TransitiveZF M) (hu : IsUF M u) :
    Seq M (fun n => Universe.product (reals M) u (f n)) := by
  apply asSeq h
  exact product_term h (Term.param hu.internal) (Diagonal.term h hf ((first M 0).num h))

theorem Limits.product_right (e : Limits M p r f) (h : TransitiveZF M) (hq : IsUF M q) :
    Limits M p (product (reals M) r q) (fun i => product (reals M) (f i) q) := by
  intro A ha
  change (A ∈ reals M ∧ traceOf q A ∈ r) ↔ {i | A ∈ reals M ∧ traceOf q A ∈ f i} ∈ p
  simpa only [ha,true_and] using e _ (trace_mem h hq.internal ha)

end Idempotent_Ultrafilters.Universe.Rel
