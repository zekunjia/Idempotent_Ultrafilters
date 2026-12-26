module

public import Idempotent_Ultrafilters.RelativeLDef
public import Idempotent_Ultrafilters.RawOrdinals

/-!
# Elementary set operations on definability stages

The set serving as the domain need not satisfy any axiom of set theory.
Transitivity alone lets the bounded quantifiers of the membership language
range over the actual elements of a parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Hierarchy

variable {Y x y : V} {k : ℕ}

/-- A definable predicate on the current domain gives a member of its
successor. Reindex the syntax so the input precedes the parameters. -/
theorem sep_mem_step {P : V → Prop}
    (hd : Definable {z | z ∈ Y} (fun v : Env 1 => P (v 0))) :
    ZFSet.sep P Y ∈ step Y := by
  obtain ⟨n,a,ha,φ,e⟩ := hd
  let u : Fin (1+n) → Fin (n+1) := Fin.append (fun _ : Fin 1 => 0) Fin.succ
  refine mem_step.mpr ⟨n,subst φ u,a,ha,fun t => ?_⟩
  have eq : Fin.cons t a ∘ u = Fin.append (fun _ : Fin 1 => t) a := by
    funext i
    cases i using Fin.addCases <;> simp [u]
  rw [ZFSet.mem_sep,sat_subst,eq]
  exact and_congr_right fun ht => e _ (fun _ => ht)

/-- A subset whose membership test is definable on the domain. -/
theorem of_definable {A : V} (hs : A ⊆ Y)
    (hd : Definable {z | z ∈ Y} (fun v : Env 1 => v 0 ∈ A)) : A ∈ step Y := by
  have eq : ZFSet.sep (fun t => t ∈ A) Y = A :=
    ZFSet.ext fun _ => ZFSet.mem_sep.trans (and_iff_right_of_imp (fun h => hs h))
  exact eq ▸ sep_mem_step (P := fun t => t ∈ A) hd

/-- The whole domain is definable without parameters, even when empty. -/
theorem self_mem_step (Y : V) : Y ∈ step Y :=
  mem_step.mpr ⟨0,.eq 0 0,Fin.elim0,fun i => Fin.elim0 i,
    fun _ => ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩⟩

theorem subset_step (tr : Y.IsTransitive) : Y ⊆ step Y := by
  intro x hx
  apply of_definable (tr _ hx)
  exact (first _ 0).mem (Term.param hx)

theorem transitive_step (tr : Y.IsTransitive) : (step Y).IsTransitive :=
  fun _ hx _ ha => subset_step tr ((mem_step.mp hx).sub ha)

/-- Pairing only needs the two parameters, not transitivity. -/
theorem pair_mem_step (hx : x ∈ Y) (hy : y ∈ Y) : ({x,y} : V) ∈ step Y := by
  apply of_definable
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact hx
    · exact hy
  have z := first {z | z ∈ Y} 0
  exact ((z.eq (Term.param hx)).or (z.eq (Term.param hy))).congr
    fun _ _ => ZFSet.mem_pair.symm

theorem sUnion_mem_step (tr : Y.IsTransitive) (hx : x ∈ Y) : ZFSet.sUnion x ∈ step Y := by
  apply of_definable
  · intro z hz
    obtain ⟨a,ha,hz⟩ := ZFSet.mem_sUnion.mp hz
    exact tr.mem_trans hz (tr.mem_trans ha hx)
  have a := first {z | z ∈ Y} 1
  have z := (first {z | z ∈ Y} 0).weaken
  apply ((a.mem (Term.param hx)).and (z.mem a)).ex.congr
  intro v _
  simp only [Fin.cons_zero,drop_cons,ZFSet.mem_sUnion]
  exact ⟨fun ⟨b,_,hb,hz⟩ => ⟨b,hb,hz⟩,fun ⟨b,hb,hz⟩ => ⟨b,tr.mem_trans hb hx,hb,hz⟩⟩

/-- Bounded universal quantification over a parameter in a transitive domain. -/
theorem bounded_all (tr : Y.IsTransitive) {a : Env k → V}
    (ha : Term {z | z ∈ Y} a) (P : Env k → V → Prop)
    (hp : Definable {z | z ∈ Y} (fun v : Env (k+1) => P (drop v) (v 0))) :
    Definable {z | z ∈ Y} fun v => ∀ t ∈ a v, P v t := by
  apply (((first _ k).mem ha.weaken).imp hp).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun e t ht => e t (tr.mem_trans ht (ha.closed v hv)) ht,fun e t _ => e t⟩

theorem subset_def (tr : Y.IsTransitive) {a b : Env k → V}
    (ha : Term {z | z ∈ Y} a) (hb : Term {z | z ∈ Y} b) :
    Definable {z | z ∈ Y} fun v => a v ⊆ b v := by
  change Definable {z | z ∈ Y} fun v => ∀ t ∈ a v, t ∈ b v
  apply bounded_all tr ha
  exact (first _ k).mem hb.weaken

theorem isTransitive_def (tr : Y.IsTransitive) {a : Env k → V}
    (ha : Term {z | z ∈ Y} a) :
    Definable {z | z ∈ Y} fun v => (a v).IsTransitive := by
  unfold ZFSet.IsTransitive
  apply bounded_all tr ha
  exact subset_def tr (first _ k) ha.weaken

/-- The ordinals of a transitive set can be recognized without assuming
that the set itself is a model. -/
theorem ordinalPart_mem_step (tr : Y.IsTransitive) : ordinalPart Y ∈ step Y := by
  apply sep_mem_step (P := ZFSet.IsOrdinal)
  simp only [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  apply (isTransitive_def tr (first _ 0)).and
  apply bounded_all tr (first _ 0)
  exact isTransitive_def tr (first _ 1)

/-- The subsets already present in the domain, not the external power set. -/
theorem subsets_mem_step (tr : Y.IsTransitive) (hx : x ∈ Y) :
    ZFSet.sep (fun t => t ⊆ x) Y ∈ step Y :=
  sep_mem_step (P := fun t => t ⊆ x) (subset_def tr (first _ 0) (Term.param hx))

end Idempotent_Ultrafilters.Universe.RelativeL
