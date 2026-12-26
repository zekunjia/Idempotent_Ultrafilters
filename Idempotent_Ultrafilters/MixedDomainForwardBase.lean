module

public import Idempotent_Ultrafilters.UniverseSets

/-!
# Two-sorted interpretation with explicit arithmetic closure

Only definability of numerical operations and of the two sort projections
is needed. In particular, no set collecting the available reals is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.MixedDomain

variable {k n r : ℕ} {M : Set V} {a : Env k → Fin n → ℕ}
    {b : Env k → Fin r → Set ℕ} {W : Mixed.Family}

structure Arithmetic (M : Set V) : Prop where
  numbers : ∀ i, nat i ∈ M
  plus : Binary M (· + ·)
  times : Binary M (· * ·)
  number : ∀ k : ℕ, Number M fun v : Env (k+1) => num (v 0)
  set : ∀ k : ℕ, RealTerm M fun v : Env (k+1) => asReal (v 0)

theorem Arithmetic.of_zf (h : ForcingName.TransitiveZF M) : Arithmetic M :=
  ⟨nat_mem_model h,Universe.plus h,Universe.times h,
    fun k => (first M k).num h,fun k => (first M k).toReal h⟩

theorem translate_term (h : Arithmetic M) (ha : ∀ i, Number M (fun v => a v i))
    (t : Mixed.Term n) : Number M fun v => t.eval (a v) := by
  induction t with
  | var i => exact ha i
  | zero => exact Term.param (h.numbers 0)
  | one => exact Term.param (h.numbers 1)
  | add _ _ ht hu => exact h.plus ht hu
  | mul _ _ ht hu => exact h.times ht hu

theorem translate_atom (h : Arithmetic M) (ha : ∀ i, Number M (fun v => a v i))
    (hb : ∀ i, RealTerm M (fun v => b v i)) (t : Mixed.Atom n r) :
    Definable M fun v => t.eval (a v,b v) := by
  have ht := translate_term h ha
  cases t with
  | eq x y => exact ((ht x).eq (ht y)).congr fun _ _ => nat_inj.eq_iff
  | lt x y => exact ((ht x).mem (ht y)).congr fun _ _ => nat_mem
  | mem x i => exact ((ht x).mem (hb i)).congr fun _ _ => mem_real
  | same i j => exact ((hb i).eq (hb j)).congr fun _ _ => real_inj.eq_iff

private theorem ex_number (h : Arithmetic M) (P : Env k → ℕ → Prop)
    (d : Definable M fun v : Env (k+1) => P (drop v) (num (v 0))) :
    Definable M fun v => ∃ i, P v i := by
  apply d.ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨x,_,e⟩ => ⟨num x,e⟩,
    fun ⟨i,e⟩ => ⟨nat i,h.numbers i,by rwa [num_nat]⟩⟩

private theorem ex_set (h : Arithmetic M) (P : Env k → Set ℕ → Prop)
    (d : Definable M fun v : Env (k+1) => P (drop v) (asReal (v 0))) :
    Definable M fun v => ∃ X ∈ reals M, P v X := by
  apply d.ex.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  constructor
  · rintro ⟨x,hx,e⟩
    have ok := (h.set k).closed (Fin.cons x v) (Definable.cons_mem hx hv)
    exact ⟨asReal x,by simpa only [Fin.cons_zero,mem_reals] using ok,e⟩
  · rintro ⟨X,hX,e⟩
    exact ⟨real X,hX,by rwa [asReal_real]⟩

theorem translate (h : Arithmetic M) (hw : family W ∈ M)
    (ha : ∀ i, Number M (fun v => a v i)) (hb : ∀ i, RealTerm M (fun v => b v i))
    (φ : Mixed.Formula n r) :
    Definable M fun v => φ.evalOn (reals M) W (a v,b v) := by
  induction φ generalizing k with
  | atom t => exact translate_atom h ha hb t
  | query i => exact ((hb i).mem (Term.param hw)).congr fun _ _ => mem_family
  | neg _ ih => exact (ih ha hb).neg
  | conj _ _ ih jh => exact (ih ha hb).and (jh ha hb)
  | exNat ψ ih =>
    unfold Mixed.Formula.evalOn
    apply ex_number h
    refine ih (a := fun v : Env (k+1) => Mixed.push (num (v 0)) (a (drop v)))
      (b := fun v => b (drop v)) ?_ (fun i => (hb i).weaken)
    intro i
    cases i using Fin.cases with
    | zero => exact h.number k
    | succ j => simpa only [Mixed.push,Fin.cons_succ] using (ha j).lift
  | exSet ψ ih =>
    unfold Mixed.Formula.evalOn
    apply ex_set h
    refine ih (a := fun v : Env (k+1) => a (drop v))
      (b := fun v => Mixed.push (asReal (v 0)) (b (drop v)))
      (fun i => (ha i).lift) ?_
    intro i
    cases i using Fin.cases with
    | zero => exact h.set k
    | succ j => simpa only [Mixed.push,Fin.cons_succ] using (hb j).weaken

/-- A ternary arithmetic graph gives closure of variable numerical terms. -/
theorem arithmetic_op (nums : ∀ i, nat i ∈ M) {f : ℕ → ℕ → ℕ}
    (graph : Definable M (fun v : Env 3 => ∃ i j,
      v 0 = nat i ∧ v 1 = nat j ∧ v 2 = nat (f i j))) : Binary M f := by
  intro k a b ha hb
  apply Term.of_graph (fun _ _ => nums _)
  let u : Fin 3 → Fin (k+3) := Fin.cons 0 (Fin.cons 1 (fun _ => 2))
  apply (hb.lift.bind (ha.lift.lift.bind (graph.reindex u))).congr
  intro v _
  change (∃ i j, nat (a (drop v)) = nat i ∧ nat (b (drop v)) = nat j ∧
    v 0 = nat (f i j)) ↔ v 0 = nat (f (a (drop v)) (b (drop v)))
  simp [nat_inj.eq_iff]

end Idempotent_Ultrafilters.Universe.MixedDomain
