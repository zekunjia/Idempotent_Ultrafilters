module

public import Idempotent_Ultrafilters.ParameterPack
public import Idempotent_Ultrafilters.ParameterHull
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseEndpoints
public import Idempotent_Ultrafilters.UniverseAlgebra

/-!
# Naming cylinders from a smaller parameter universe

The graph of the upper endpoint and the fixed real parameter are
available in the smaller model. They suffice to test the ideal condition
in the larger universe, even on reals outside the smaller one.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def Cylinder (J : Mixed.Family) (A X : Set ℕ) := ((Binary.high ⁻¹' X) \ A) ∈ J

def CylinderCode (M : Set V) (a x z : V) :=
  ∀ i ∈ M, i ∈ z ↔ i ∉ a ∧ ∃ j ∈ M,
    ZFSet.pair i j ∈ omegaGraph (fun n => nat (Binary.high n)) ∧ j ∈ x

private theorem cylinder_code (h : TransitiveZF M) (A X : Set ℕ) (i : V) :
    i ∈ real ((Binary.high ⁻¹' X) \ A) ↔ i ∉ real A ∧ ∃ j ∈ M,
      ZFSet.pair i j ∈ omegaGraph (fun n => nat (Binary.high n)) ∧ j ∈ real X := by
  constructor
  · intro ei
    obtain ⟨n,⟨hn,ha⟩,rfl⟩ := mem_real_iff.mp ei
    exact ⟨fun e => ha (mem_real.mp e),_,nat_mem_model h (Binary.high n),
      pair_mem_omegaGraph.mpr rfl,mem_real.mpr hn⟩
  · rintro ⟨ha,j,_,e,hj⟩
    obtain ⟨n,ep⟩ := mem_omegaGraph.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
    have e' : Binary.high n ∈ X := mem_real.mp hj
    exact mem_real.mpr ⟨e',fun hn => ha (mem_real.mpr hn)⟩

theorem cylinder_named (h : TransitiveZF M) (hb : TransitiveZF N) (sub : N ⊆ M)
    {k : ℕ} {a b z : Env k → V} (ha : Expr M N a) (hb' : Expr M N b) (hz : Expr M N z) :
    Named M N (fun v => CylinderCode M (a v) (b v) (z v)) := by
  unfold CylinderCode
  apply Named.allValue
  have i := top M N k
  apply (i.mem hz.weaken).iff
  apply (i.mem ha.weaken).neg.and
  apply Named.someValue
  have j := top M N (k+1)
  exact ((i.weaken.pair j h).mem (Expr.param ⟨sub (high_mem hb),high_mem hb⟩)).and
    (j.mem hb'.weaken.weaken)

def CylinderTest (M : Set V) (x : V) (φ : Formula 2) (a b : V) :=
  ∃ z ∈ M, CylinderCode M a b z ∧ φ.sat M (args x z)

theorem cylinder_test_named (h : TransitiveZF M) (hb : TransitiveZF N) (sub : N ⊆ M)
    {x : V} (hx : x ∈ N) (φ : Formula 2) {k : ℕ} {a b : Env k → V}
    (ha : Expr M N a) (hb' : Expr M N b) :
    Named M N (fun v => CylinderTest M x φ (a v) (b v)) := by
  unfold CylinderTest
  apply Named.someValue
  apply (cylinder_named h hb sub ha.weaken hb'.weaken (top M N k)).and
  have mem {l : ℕ} {f : Env l → V} (hf : Expr M N f) : Named M N (fun v => f v ∈ M) :=
    (hf.eq hf).congr fun v hv => iff_of_true rfl (hf.closed v hv)
  apply Named.instantiate (Set.Subset.rfl (s := M)) mem φ
    (e := fun v : Env (k+1) => args x (v 0))
  intro i
  cases i using Fin.cases with
  | zero => exact top M N k
  | succ i => simpa only [args,Fin.cons_succ] using
      (Expr.param (M := M) (S := N) (n := k+1) ⟨sub hx,hx⟩)

theorem cylinder_test_iff (h : TransitiveZF M)
    {J : Mixed.Family} {x : V} (φ : Formula 2)
    (he : ∀ z ∈ M, z ∈ family J ↔ φ.sat M (args x z))
    {A X : Set ℕ} (ha : A ∈ reals M) (hX : X ∈ reals M) :
    Cylinder J A X ↔ CylinderTest M x φ (real A) (real X) := by
  have hm : real ((Binary.high ⁻¹' X) \ A) ∈ M :=
    diff_real h (preimage_real h (high_mem h) hX) ha
  unfold Cylinder
  rw [← mem_family,he _ hm]
  constructor
  · exact fun r => ⟨_,hm,fun i _ => cylinder_code h A X i,r⟩
  · rintro ⟨z,hz,cert,r⟩
    have eq : z = real ((Binary.high ⁻¹' X) \ A) :=
      h.extensionality hz hm fun i hi => (cert i hi).trans (cylinder_code h A X i).symm
    exact eq ▸ r

theorem cylinder_formula (h : TransitiveZF M) (hb : TransitiveZF N) (sub : N ⊆ M)
    {J : Mixed.Family} {x : V} (hx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ M, z ∈ family J ↔ φ.sat M (args x z))
    {A : Set ℕ} (ha : A ∈ reals N) :
    ∃ y ∈ N, ∃ ψ : Formula 2, ∀ X ∈ reals M, Cylinder J A X ↔ ψ.sat M (args y (real X)) := by
  have test := cylinder_test_named h hb sub hx φ (Expr.param ⟨sub ha,ha⟩) (top M N 0)
  obtain ⟨y,hy,ψ,hψ⟩ := pack_named h hb.empty (fun _ a _ b => ordered_mem hb a.2 b.2) test
  exact ⟨y,hy.2,ψ,fun _ hX => (cylinder_test_iff h φ he (sub ha) hX).trans (hψ _ hX)⟩

end Idempotent_Ultrafilters.Universe
