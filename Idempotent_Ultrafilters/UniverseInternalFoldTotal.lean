module

public import Idempotent_Ultrafilters.UniverseInternalFold
public import Idempotent_Ultrafilters.UniverseTrace

/-! # Gluing partial evaluations without external closure assumptions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.InternalFold.Rules

open ForcingName Set

variable {N : Set V} (r : Rules N)

theorem previous_mem (h : TransitiveZF N) (i : ℕ) : r.previous i ∈ N := by
  by_cases e : r.Known i
  · obtain ⟨P,mp,x,mx,a,ip⟩ := e
    rw [r.prior mp mx a i ip]
    exact ((Term.param mx).readAt (i := fun _ => i) (Term.param (nat_mem_model h i)) h).closed
      Fin.elim0 (fun j => Fin.elim0 j)
  rw [previous,dite_eq_right e]
  exact h.empty

theorem previous_iff (i : ℕ) (z : V) :
    (∃ P ∈ N, ∃ x ∈ N, r.Valid P x ∧ nat i ∈ P ∧ z = readAt x i) ∨
      (¬r.Known i ∧ z = ∅) ↔ z = r.previous i := by
  constructor
  · rintro (⟨P,mp,x,mx,a,ip,rfl⟩|⟨e,rfl⟩)
    · exact (r.prior mp mx a i ip).symm
    · rw [previous,dite_eq_right e]
  rintro rfl
  by_cases e : r.Known i
  · obtain ⟨P,mp,x,mx,a,ip⟩ := e
    exact Or.inl ⟨P,mp,x,mx,a,ip,r.prior mp mx a i ip⟩
  exact Or.inr ⟨e,by rw [previous,dite_eq_right e]⟩

theorem previous_term (h : TransitiveZF N) {k} {i : Env k → ℕ} (hi : Number N i) :
    Term N fun v => r.previous (i v) := by
  refine Term.of_graph (fun _ _ => r.previous_mem h _) ?_
  apply Definable.congr _ (fun _ _ => r.previous_iff _ _)
  refine Definable.or ?_ ((r.known_def h hi.lift).neg.and ((first N k).eq (Term.param h.empty)))
  apply Hierarchy.exValue
  apply Hierarchy.exValue
  have p := (first N (k+1)).weaken
  have x := first N (k+2)
  have j := hi.lift.lift.lift
  exact (r.valid_def h p x).and ((Term.mem j p).and
    ((first N k).weaken.weaken.eq (x.readAt j h)))

theorem solution (h : TransitiveZF N) :
    ∃ f : ℕ → V, omegaGraph f ∈ N ∧ ∀ i, f i = r.step i (omegaGraph f) := by
  let t := omegaGraph r.previous
  have mt : t ∈ N := omegaGraph_of_term h (r.previous_term h ((first N 0).num h))
  have old (i) (hi : r.Known i) : r.previous i = r.step i t := by
    obtain ⟨P,mp,x,mx,a,ip⟩ := hi
    rw [r.prior mp mx a i ip,(a i ip).2]
    apply r.restrict i x mx t mt
    intro j e
    rw [r.prior mp mx a j ((a i ip).1 j e) |>.symm]
    exact (readAt_graph _ _).symm
  let f := fun i => r.step i t
  have mf : omegaGraph f ∈ N := omegaGraph_of_term h
    (r.operation ((first N 0).num h) (Term.param mt))
  have dom : real {j | r.Known j} ∈ N :=
    (realAbstraction h (fun _ : Env 0 => r.Known)
      (r.known_def h ((first N 0).num h))).closed Fin.elim0 (fun j => Fin.elim0 j)
  have all (i) : r.Known i := by
    induction i using r.founded.induction with
    | h i ih =>
      let P := insert (nat i) (real {j | r.Known j})
      have mp : P ∈ N := insert_mem h (nat_mem_model h i) dom
      refine ⟨P,mp,_,mf,?_,ZFSet.mem_insert ..⟩
      intro j hj
      have known (k) (e : r.needs k j) : r.Known k := by
        rcases ZFSet.mem_insert_iff.mp hj with eq|v
        · have a := nat_inj eq
          exact ih k (a ▸ e)
        · obtain ⟨Q,mq,x,mx,g,jq⟩ := (show r.Known j from mem_real.mp v)
          exact ⟨Q,mq,x,mx,g,(g j jq).1 k e⟩
      refine ⟨fun k e => ZFSet.mem_insert_of_mem _ (mem_real.mpr (known k e)),?_⟩
      rw [readAt_graph]
      apply r.restrict j t mt _ mf
      intro k e
      simp only [t,readAt_graph]
      exact old k (known k e)
  exact ⟨_,mt,fun i => old i (all i)⟩

end Idempotent_Ultrafilters.Universe.InternalFold.Rules
