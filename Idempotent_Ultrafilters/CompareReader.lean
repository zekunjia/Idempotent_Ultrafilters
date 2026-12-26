module

public import Idempotent_Ultrafilters.CompareCylinder
public import Idempotent_Ultrafilters.CompareReady
public import Idempotent_Ultrafilters.HereditaryHull

/-!
# Naming the pseudointersection reader

The input and the family are from the earlier model. The existential
quantifier for a pseudointersection must instead range over every real
in the larger universe. Its infinitude and finite exceptions are tested
by ordinal bounds on digits.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V} {w : Mixed.Family}

def PseudoCode (w x : V) :=
  x ⊆ ZFSet.omega ∧
    (∀ i ∈ ZFSet.omega, ∃ j ∈ x, i ∈ j) ∧
    ∀ a ∈ w, ∃ i ∈ ZFSet.omega, ∀ j ∈ x, j ∉ a → j ∈ i

theorem pseudo_code {X : Set ℕ} : PseudoCode (family w) (real X) ↔ Pseudo w X := by
  constructor
  · rintro ⟨_,unbd,fin⟩
    constructor
    · intro hf
      obtain ⟨i,hi⟩ := hf.bddAbove
      obtain ⟨j,hj,e⟩ := unbd _ (nat_mem_omega i)
      obtain ⟨n,hn,rfl⟩ := mem_real_iff.mp hj
      exact (nat_mem.mp e).not_ge (hi hn)
    · intro A ha
      obtain ⟨i,hi,e⟩ := fin _ (mem_family.mpr ha)
      obtain ⟨m,rfl⟩ := mem_omega.mp hi
      apply (Set.finite_Iio m).subset
      intro j hj
      exact nat_mem.mp (e _ (mem_real.mpr hj.1) (fun h => hj.2 (mem_real.mp h)))
  · rintro ⟨inf,fin⟩
    refine ⟨real_subset_omega _,?_,?_⟩
    · intro i hi
      obtain ⟨n,rfl⟩ := mem_omega.mp hi
      obtain ⟨j,hj,e⟩ := inf.exists_gt n
      exact ⟨_,mem_real.mpr hj,nat_mem.mpr e⟩
    · intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_family_iff.mp ha
      obtain ⟨m,hm⟩ := (fin _ hA).bddAbove
      refine ⟨_,nat_mem_omega (m+1),fun j hj hn => ?_⟩
      obtain ⟨n,he,rfl⟩ := mem_real_iff.mp hj
      exact nat_mem.mpr (Nat.lt_succ_of_le (hm ⟨he,fun e => hn (mem_real.mpr e)⟩))

theorem pseudo_named (h : TransitiveZF M) (hb : TransitiveZF N)
    {k : ℕ} {u x : Env k → V} (hu : Expr M N u) (hx : Expr M N x) :
    Named M N (fun v => PseudoCode (u v) (x v)) := by
  have ω' : Expr M N (fun _ : Env k => ZFSet.omega) := Expr.param ⟨h.infinity,hb.infinity⟩
  unfold PseudoCode
  apply (Expr.allIn h hx (fun _ j => j ∈ ZFSet.omega) ((top M N k).mem ω'.weaken)).and
  apply Named.and
  · apply Expr.allIn h ω'
    apply Expr.someIn h hx.weaken
    exact (top M N k).weaken.mem (top M N (k+1))
  · apply Expr.allIn h hu
    apply Expr.someIn h ω'.weaken
    apply Expr.allIn h hx.weaken.weaken
    have j := top M N (k+2)
    exact (j.mem (top M N k).weaken.weaken).neg.imp (j.mem (top M N (k+1)).weaken)

def ReaderTest (M : Set V) (x : V) (φ : Formula 2) (u a : V) :=
  ∃ z ∈ M, PseudoCode u z ∧ CylinderTest M x φ a z

theorem reader_named (h : TransitiveZF M) (hb : TransitiveZF N) (sub : N ⊆ M)
    {x : V} (hx : x ∈ N) (φ : Formula 2) {k : ℕ} {u a : Env k → V}
    (hu : Expr M N u) (ha : Expr M N a) :
    Named M N (fun v => ReaderTest M x φ (u v) (a v)) := by
  unfold ReaderTest
  apply Named.someValue
  have z := top M N k
  exact (pseudo_named h hb hu.weaken z).and
    (cylinder_test_named h hb sub hx φ ha.weaken z)

theorem reader_test_iff (h : TransitiveZF M) {J : Mixed.Family} {x : V} (φ : Formula 2)
    (he : ∀ z ∈ M, z ∈ family J ↔ φ.sat M (args x z)) {A : Set ℕ} (ha : A ∈ reals M) :
    (∃ X ∈ reals M, Pseudo w X ∧ Cylinder J A X) ↔
      ReaderTest M x φ (family w) (real A) := by
  constructor
  · rintro ⟨X,hX,ps,c⟩
    exact ⟨_,hX,pseudo_code.mpr ps,(cylinder_test_iff h φ he ha hX).mp c⟩
  · rintro ⟨z,hz,ps,c⟩
    obtain ⟨X,rfl⟩ := subset_omega_iff.mp ps.1
    exact ⟨X,hz,pseudo_code.mp ps,(cylinder_test_iff h φ he ha hz).mpr c⟩

theorem reader_formula (h : TransitiveZF M) (hb : TransitiveZF N) (sub : N ⊆ M)
    {J : Mixed.Family} {x : V} (hx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ M, z ∈ family J ↔ φ.sat M (args x z))
    {w : Mixed.Family} (hw : family w ∈ N) :
    ∃ y ∈ N, ∃ ψ : Formula 2, ∀ A ∈ reals N,
      (∃ X ∈ reals M, Pseudo w X ∧ Cylinder J A X) ↔ ψ.sat M (args y (real A)) := by
  have test := reader_named h hb sub hx φ (Expr.param ⟨sub hw,hw⟩) (top M N 0)
  obtain ⟨y,hy,ψ,hψ⟩ := pack_named h hb.empty (fun _ a _ b => ordered_mem hb a.2 b.2) test
  exact ⟨y,hy.2,ψ,fun A ha => (reader_test_iff h φ he (sub ha)).trans (hψ _ (sub ha))⟩

end Idempotent_Ultrafilters.Universe
