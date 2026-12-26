module

public import Idempotent_Ultrafilters.CountHull
public import Idempotent_Ultrafilters.CountCollapse
public import Idempotent_Ultrafilters.InnerSmall

/-!
# Reflection with two real parameters

Reflect a formula and extensionality together, take a countable hull of
the parameters and the natural numbers, and collapse that hull. The
collapse leaves both real parameters fixed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Constructible

variable {M : Set V}

namespace CountHull

/-- Extensionality, with two unused argument slots. -/
def extensionality : Formula 2 :=
  .neg (.ex (.ex (.and (.neg (.eq 1 0)) (.neg (.ex (.neg
    (.and (.neg (.and (.mem 0 2) (.neg (.mem 0 1))))
          (.neg (.and (.mem 0 1) (.neg (.mem 0 2)))))))))))

theorem extensionality_iff (v : Env 2) :
    extensionality.sat M v ↔ Separating M := by
  have eq (x y z : V) :
      (¬ (z ∈ x ∧ ¬ z ∈ y)) ∧ (¬ (z ∈ y ∧ ¬ z ∈ x)) ↔ (z ∈ x ↔ z ∈ y) := by
    tauto
  change (¬ ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ¬ ∃ z ∈ M,
    ¬ ((¬ (z ∈ x ∧ ¬ z ∈ y)) ∧ (¬ (z ∈ y ∧ ¬ z ∈ x)))) ↔ Separating M
  simp only [eq]
  constructor
  · intro admissible x hx y hy ne
    by_contra bad
    exact admissible ⟨x,hx,y,hy,ne,bad⟩
  · rintro good ⟨x,hx,y,hy,ne,bad⟩
    exact bad (good x hx y hy ne)

theorem separates (h : TransitiveZF M) : Separating M := by
  intro x hx y hy ne
  by_contra bad
  exact ne (h.extensionality hx hy (fun z hz => by
    by_contra diff
    exact bad ⟨z,hz,diff⟩))

end CountHull

/-- A real-parameter instance of a membership formula in the model has
an internally countable transitive witness containing every natural number. -/
theorem count_reflect (h : TransitiveZF M) (hc : DependentChoice M)
    {X Y : Set ℕ} (mx : real X ∈ M) (my : real Y ∈ M) (φ : Formula 2)
    (p : φ.sat M (Fin.cons (real X) (Fin.cons (real Y) Fin.elim0))) :
    ∃ D ∈ M, D.IsTransitive ∧ SmallSet M D ∧ (∀ n, nat n ∈ D) ∧
      real X ∈ D ∧ real Y ∈ D ∧
      φ.sat {z | z ∈ D} (Fin.cons (real X) (Fin.cons (real Y) Fin.elim0)) := by
  let A := insert (real X) (insert (real Y) ZFSet.omega)
  have ma : A ∈ M := insert_mem h mx (insert_mem h my h.infinity)
  have sa : SmallSet M A :=
    SmallSet.insert h (SmallSet.insert h (SmallSet.omega h) my) mx
  let ψ := φ.and CountHull.extensionality
  obtain ⟨S,ms,as,reflects,L,hl,rfl⟩ := reflect_formula h ψ ma
  have sub : A ⊆ ZFSet.sUnion L := by
    obtain ⟨T,tl,at'⟩ := ZFSet.mem_sUnion.mp as
    exact fun _ e => ZFSet.mem_sUnion.mpr ⟨_,hl.transitive h tl at',e⟩
  obtain ⟨B,mb,sb,ab,bs,abs⟩ := count_hull_dc h hc ms ma sa sub ψ
  have bn (n) : nat n ∈ B := ab (ZFSet.mem_insert_of_mem _
    (ZFSet.mem_insert_of_mem _ (nat_mem_omega n)))
  have bx : real X ∈ B := ab (ZFSet.mem_insert _ _)
  have by' : real Y ∈ B := ab (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _))
  let v : Env 2 := Fin.cons (real X) (Fin.cons (real Y) Fin.elim0)
  have hv : ∀ i, v i ∈ B :=
    Definable.cons_mem (M := {z | z ∈ B}) bx
      (Definable.cons_mem by' (fun i => Fin.elim0 i))
  have ps : ψ.sat M v := ⟨p,(CountHull.extensionality_iff v).mpr (CountHull.separates h)⟩
  have pb := (abs v hv).mp ((reflects v (fun i => bs (hv i))).mpr ps)
  have sep : Separating {z | z ∈ B} := (CountHull.extensionality_iff v).mp pb.2
  refine ⟨_,CountCollapse.mem h mb,CountCollapse.transitive B,CountCollapse.small h mb sb,
    fun i => CountCollapse.image_iff.mpr
      ⟨_,bn i,collapse_nat (S := {z | z ∈ B}) bn i⟩,
    CountCollapse.real_mem bn bx,CountCollapse.real_mem bn by',?_⟩
  have fixed : CountCollapse.π B ∘ v = v := by
    have e := collapse_real (S := {z | z ∈ B}) bn
    simp only [v,CountCollapse.π,Fin.comp_cons,e]
    exact congrArg _ (congrArg _ (funext fun i => Fin.elim0 i))
  have q := (CountCollapse.sat sep φ hv).mp pb.1
  rwa [fixed] at q

end Idempotent_Ultrafilters.Universe
