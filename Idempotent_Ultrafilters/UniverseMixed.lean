module

public import Idempotent_Ultrafilters.MixedDomainForwardBase

/-! # Translation of two-sorted formulas to set theory with parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k n r : ℕ} {M : Set V} {a : Env k → Fin n → ℕ} {b : Env k → Fin r → Set ℕ}
  {W : Mixed.Family}

theorem translate_term (h : TransitiveZF M) (ha : ∀ i, Number M (fun v => a v i))
    (t : Mixed.Term n) : Number M fun v => t.eval (a v) :=
  MixedDomain.translate_term (.of_zf h) ha t

theorem translate_atom (h : TransitiveZF M) (ha : ∀ i, Number M (fun v => a v i))
    (hb : ∀ i, RealTerm M (fun v => b v i)) (t : Mixed.Atom n r) :
    Definable M fun v => t.eval (a v,b v) :=
  MixedDomain.translate_atom (.of_zf h) ha hb t

theorem translate (h : TransitiveZF M) (hw : family W ∈ M)
    (ha : ∀ i, Number M (fun v => a v i)) (hb : ∀ i, RealTerm M (fun v => b v i))
    (φ : Mixed.Formula n r) :
    Definable M fun v => φ.evalOn (reals M) W (a v,b v) :=
  MixedDomain.translate (.of_zf h) hw ha hb φ

theorem comprehension (h : TransitiveZF M) (hw : family W ∈ M)
    {D : Mixed.Family} (hd : Mixed.DefinableOn (reals M) W D) : family D ∈ M := by
  obtain ⟨n,r,φ,c,b,hb,rfl⟩ := hd
  have hφ := translate (k := 1) (a := fun _ => c)
    (b := fun v => Mixed.push (asReal (v 0)) b) h hw
    (fun i => Term.param (nat_mem_model h (c i))) (by
      intro i
      cases i using Fin.cases with
      | zero => exact (first M 0).toReal h
      | succ j =>
        simp only [Mixed.push,Fin.cons_succ]
        exact Term.param (mem_reals.mp (hb j))) φ
  obtain ⟨Y,hy,he⟩ := hφ.separate h (reals_mem h)
  convert hy using 1
  ext z
  rw [he,mem_family_iff,mem_family_iff]
  constructor
  · rintro ⟨X,⟨hx,hp⟩,rfl⟩
    exact ⟨⟨X,hx,rfl⟩,by rwa [asReal_real]⟩
  · rintro ⟨⟨X,hx,rfl⟩,hp⟩
    rw [asReal_real] at hp
    exact ⟨X,⟨hx,hp⟩,rfl⟩

end Idempotent_Ultrafilters.Universe
