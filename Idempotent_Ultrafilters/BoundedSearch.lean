module

public import Idempotent_Ultrafilters.RankSearch

/-! # The closed relation of rank certificates over discrete labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Search

open Set Words Filter
open scoped Topology

variable (c : Word ↪ ℕ) (C : Set Triple)

theorem live_open (u : Node) : IsOpen {q | Live c C q u} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro q ⟨z,hz,h₁,h₂,he⟩
  let L := c ⁻¹' Iio u.1
  have hL : L.Finite := (finite_Iio _).preimage c.injective.injOn
  let U := ⋂ i ∈ L, {q : Query | q.1 i = z.1 i}
  let V := ⋂ i ∈ Iio u.1, {q : Query | q.2 i = z.2.1 i}
  have hu : IsOpen U := hL.isOpen_biInter fun i _ =>
    (isOpen_discrete {z.1 i}).preimage (show Continuous (fun q : Query => q.1 i) by fun_prop)
  have hv : IsOpen V := (finite_Iio _).isOpen_biInter fun i _ =>
    (isOpen_discrete {z.2.1 i}).preimage (show Continuous (fun q : Query => q.2 i) by fun_prop)
  refine ⟨U ∩ V,?_,hu.inter hv,mem_iInter₂.mpr (fun i hi => (h₁ i hi).symm),
    mem_iInter₂.mpr (fun i hi => (h₂ i hi).symm)⟩
  rintro y ⟨hy,hv'⟩
  exact ⟨z,hz,fun i hi => Eq.symm (mem_iInter₂.mp hy i hi),
    fun i hi => Eq.symm (mem_iInter₂.mp hv' i hi),he⟩

variable {α : Type} [TopologicalSpace α] [DiscreteTopology α]

abbrev Labels (α : Type) := (Word → Bool) × (Node → α)

def Report (g : α → Ordinal.{0}) (z : (ℕ → Bool) × Labels α) :=
  Certificate c C (z.2.1,z.1) (g ∘ z.2.2)

theorem report_closed (g : α → Ordinal.{0}) :
    IsClosed {z | Report c C g z} := by
  unfold Report Certificate
  simp only [ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
  let f (z : (ℕ → Bool) × Labels α) := (z.2.1,z.1)
  let d (z : (ℕ → Bool) × Labels α) := (z.2.2 u,z.2.2 v)
  have hf : Continuous f := continuous_snd.fst.prodMk continuous_fst
  have hd : Continuous d := by unfold d; fun_prop
  have ho : IsOpen {z | Below c C (f z) u v} :=
    by
      unfold Below
      simp only [ofPred_and]
      exact isOpen_const.inter (isOpen_const.inter ((live_open c C u).preimage hf))
  have hlt : IsClosed {z | g (d z).1 < g (d z).2} :=
    (isClosed_discrete {w : α × α | g w.1 < g w.2}).preimage hd
  simp only [imp_iff_not_or]
  exact ho.isClosed_compl.union hlt

/-- Each obstruction is described by a countable alphabet of ordinal values.
The alphabet may depend on the obstructing parameter. -/
theorem ranked_iff_enumerated (q : Query) :
    (∃ r, Certificate c C q r) ↔
      ∃ g : ℕ → Ordinal.{0}, ∃ e : Node → ℕ, Report c C g (q.2,q.1,e) := by
  constructor
  · rintro ⟨r,hr⟩
    have : Nonempty Node := ⟨⟨0,Fin.elim0⟩⟩
    obtain ⟨p,hp⟩ := exists_surjective_nat Node
    exact ⟨r ∘ p,Function.surjInv hp,fun u v h => by
      simpa only [Function.comp_apply,Function.surjInv_eq hp] using hr u v h⟩
  · rintro ⟨g,e,he⟩
    exact ⟨g ∘ e,he⟩

theorem reports_as_tree (g : ℕ → Ordinal.{0}) :
    ∃ D : Set ((ℕ → Bool) × (ℕ → ℕ)), IsClosed D ∧
      ∀ y, (∃ z, (y,z) ∈ D) ↔ ∃ l, Report c C g (y,l) := by
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat Node
  let f (z : ℕ → ℕ) : Labels ℕ :=
    (fun w => decide (z (2 * c w) = 1), fun a => z (2 * i a + 1))
  have hf : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun a => continuous_apply _)
    exact (continuous_of_discreteTopology (f := fun n : ℕ => decide (n = 1))).comp
      (continuous_apply (2 * c w))
  have hs : Function.Surjective f := by
    rintro ⟨x,y⟩
    let u := Function.extend c (fun w => if x w then 1 else 0 : Word → ℕ) (fun _ => 0)
    let v := Function.extend i y (fun _ => 0)
    refine ⟨fun n => if n % 2 = 0 then u (n / 2) else v (n / 2),Prod.ext ?_ ?_⟩
    · funext w
      simp [f,u,c.injective.extend_apply]
    · funext a
      have h : (2 * i a + 1) % 2 ≠ 0 := by omega
      have e : (2 * i a + 1) / 2 = i a := by omega
      simp only [f,h,ite_false,e,v,hi.extend_apply]
  let u := fun z : (ℕ → Bool) × (ℕ → ℕ) => (z.1,f z.2)
  refine ⟨u ⁻¹' {z | Report c C g z},
    (report_closed c C g).preimage (continuous_fst.prodMk (hf.comp continuous_snd)),fun y => ?_⟩
  exact ⟨fun ⟨z,hz⟩ => ⟨f z,hz⟩,fun ⟨l,hl⟩ => by
    obtain ⟨z,rfl⟩ := hs l
    exact ⟨z,hl⟩⟩

end Idempotent_Ultrafilters.Law.Search
