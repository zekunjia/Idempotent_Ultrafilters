module

public import Idempotent_Ultrafilters.UniverseGraphs
public import Idempotent_Ultrafilters.UniverseNumbers

/-! # Internally certified cumulative layers

A certificate is a set of stages, each equal to the internal power set
of the union of its earlier certified stages. Strict predecessors are
recognized by membership. This avoids assuming a pre-existing rank map
or a well-order of the universe.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace Hierarchy

variable {M : Set V} {C D X Y Z : V} {k : ℕ}

def Covered (M : Set V) (C X t : V) :=
  ∃ T ∈ M, T ∈ C ∧ T ∈ X ∧ t ∈ T

def Rule (M : Set V) (C X : V) :=
  ∀ z ∈ M, z ∈ X ↔ ∀ t ∈ M, t ∈ z → Covered M C X t

def Certificate (M : Set V) (C : V) :=
  ∀ X ∈ M, X ∈ C → Rule M C X

def Layer (M : Set V) (X : V) :=
  ∃ C ∈ M, X ∈ C ∧ Certificate M C

theorem allValue (P : Env k → V → Prop)
    (h : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Definable M (fun v => ∀ x ∈ M, P v x) :=
  h.all.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem exValue (P : Env k → V → Prop)
    (h : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Definable M (fun v => ∃ x ∈ M, P v x) :=
  h.ex.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem covered_def {c x t : Env k → V} (hc : Term M c) (hx : Term M x) (ht : Term M t) :
    Definable M (fun v => Covered M (c v) (x v) (t v)) := by
  unfold Covered
  apply exValue
  have hT := first M k
  exact (hT.mem hc.weaken).and ((hT.mem hx.weaken).and (ht.weaken.mem hT))

theorem rule_def {c x : Env k → V} (hc : Term M c) (hx : Term M x) :
    Definable M (fun v => Rule M (c v) (x v)) := by
  unfold Rule
  apply allValue
  have hz := first M k
  apply (hz.mem hx.weaken).iff
  apply allValue
  have ht := first M (k+1)
  exact (ht.mem hz.weaken).imp (covered_def hc.weaken.weaken hx.weaken.weaken ht)

theorem certificate_def {c : Env k → V} (hc : Term M c) :
    Definable M (fun v => Certificate M (c v)) := by
  unfold Certificate
  apply allValue
  have hx := first M k
  exact (hx.mem hc.weaken).imp (rule_def hc.weaken hx)

theorem layer_def {x : Env k → V} (hx : Term M x) :
    Definable M (fun v => Layer M (x v)) := by
  unfold Layer
  apply exValue
  have hc := first M k
  exact (hx.weaken.mem hc).and (certificate_def hc)

theorem Layer.mem (hx : Layer M X) (h : TransitiveZF M) : X ∈ M := by
  obtain ⟨_,hc,he,_⟩ := hx
  exact h.transitive hc he

/-- Every layer is transitive. If z is a member, each element of z lies
in an earlier layer, which by induction is itself transitive. -/
theorem Layer.transitive (hx : Layer M X) (h : TransitiveZF M) :
    ∀ ⦃z t⦄, z ∈ X → t ∈ z → t ∈ X := by
  induction X using ZFSet.inductionOn with
  | h X ih =>
    have hm := hx.mem h
    obtain ⟨C,hc,hxc,cert⟩ := hx
    have rule := cert X hm hxc
    intro z t hz ht
    have hz' := h.transitive hm hz
    have ht' := h.transitive hz' ht
    obtain ⟨T,_,htc,htx,htT⟩ := (rule z hz').mp hz t ht' ht
    apply (rule t ht').mpr
    intro u _ hu
    exact ⟨T,h.transitive hm htx,htc,htx,ih T htx ⟨C,hc,htc,cert⟩ htT hu⟩

/-- A layer is included in another one if all its predecessor layers
belong to that other one. -/
theorem Layer.subset_of_predecessors (hx : Layer M X) (hy : Layer M Y)
    (h : TransitiveZF M) (hp : ∀ T ∈ X, Layer M T → T ∈ Y) : X ⊆ Y := by
  have hX := hx.mem h
  have hY := hy.mem h
  obtain ⟨C,hc,hxc,cert⟩ := hx
  obtain ⟨D,_,hyd,cert'⟩ := hy
  intro z hz
  have hm := h.transitive hX hz
  refine (cert' Y hY hyd z hm).mpr ?_
  intro t ht htz
  obtain ⟨T,hT,htc,htx,htt⟩ := (cert X hX hxc z hm).mp hz t ht htz
  exact (cert' Y hY hyd T hT).mp (hp T htx ⟨C,hc,htc,cert⟩) t ht htt

/-- Certificates from different sources are comparable, even when they
do not name the same subfamilies of earlier stages. -/
theorem Layer.compare (hx : Layer M X) (hy : Layer M Y) (h : TransitiveZF M) :
    X ∈ Y ∨ X = Y ∨ Y ∈ X := by
  induction X using ZFSet.inductionOn generalizing Y with
  | h X ih =>
    induction Y using ZFSet.inductionOn with
    | h Y jh =>
      by_cases hxy : X ∈ Y
      · exact Or.inl hxy
      by_cases hyx : Y ∈ X
      · exact Or.inr (Or.inr hyx)
      refine Or.inr (Or.inl (le_antisymm ?_ ?_))
      · apply hx.subset_of_predecessors hy h
        intro T ht hT
        rcases ih T ht hT hy with he|rfl|he
        · exact he
        · exact (hyx ht).elim
        · exact (hyx (hx.transitive h ht he)).elim
      · apply hy.subset_of_predecessors hx h
        intro T ht hT
        rcases jh T ht hT with he|rfl|he
        · exact (hxy (hy.transitive h ht he)).elim
        · exact (hxy ht).elim
        · exact he

/-- The defining equation persists when the certificate contains all
earlier layers. Any extra candidate that belongs to X is itself a subset
of the old union, hence contributes nothing outside that union. -/
theorem Layer.rule_of_predecessors (hx : Layer M X) (h : TransitiveZF M)
    (hp : ∀ T ∈ X, Layer M T → T ∈ D) : Rule M D X := by
  have hm := hx.mem h
  obtain ⟨C,hc,hxc,cert⟩ := hx
  have rule := cert X hm hxc
  intro z hz
  constructor
  · intro hzx t ht he
    obtain ⟨T,hT,htc,htx,htt⟩ := (rule z hz).mp hzx t ht he
    exact ⟨T,hT,hp T htx ⟨C,hc,htc,cert⟩,htx,htt⟩
  · intro hcov
    apply (rule z hz).mpr
    intro t ht he
    obtain ⟨T,hT,_,htx,htt⟩ := hcov t ht he
    exact (rule T hT).mp htx t ht htt

/-- Given any internal family of layers, the internal power set of its
union is again a layer. The new certificate is assembled by one bounded
separation, not by choosing certificates for the individual layers. -/
theorem step (h : TransitiveZF M) {F : V} (hf : F ∈ M) (hl : ∀ X ∈ F, Layer M X) :
    ∃ Z, Layer M Z ∧ ∀ x, x ∈ Z ↔ x ∈ M ∧ x ⊆ ZFSet.sUnion F := by
  let U := ZFSet.sUnion F
  have hu : U ∈ M := h.unions F hf
  have hfu : F ∪ U ∈ M := by
    have e := h.unions _ (h.pairing F hf U hu)
    rwa [ZFSet.sUnion_pair] at e
  obtain ⟨Z,hz,hpow⟩ := h.power U hu
  obtain ⟨C,hc,hC⟩ := (layer_def (first M 0)).separate h hfu
  have child (X) (hx : X ∈ F ∪ U) (T) (ht : T ∈ X) : T ∈ U := by
    rcases ZFSet.mem_union.mp hx with he|he
    · exact ZFSet.mem_sUnion.mpr ⟨X,he,ht⟩
    obtain ⟨Y,hy,hxy⟩ := ZFSet.mem_sUnion.mp he
    exact ZFSet.mem_sUnion.mpr ⟨Y,hy,(hl Y hy).transitive h hxy ht⟩
  have stage : Rule M (insert Z C) Z := by
    intro x hx
    constructor
    · intro hxz t _ htx
      obtain ⟨T,htf,htt⟩ := ZFSet.mem_sUnion.mp (((hpow x).mp hxz).2 htx)
      have ht := h.transitive hf htf
      have htc := (hC T).mpr ⟨ZFSet.mem_union.mpr (Or.inl htf),hl T htf⟩
      have htz := (hpow T).mpr ⟨ht,fun _ e => ZFSet.mem_sUnion.mpr ⟨T,htf,e⟩⟩
      exact ⟨T,ht,ZFSet.mem_insert_of_mem Z htc,htz,htt⟩
    · intro he
      refine (hpow x).mpr ⟨hx,?_⟩
      intro t htx
      obtain ⟨T,_,_,htz,htt⟩ := he t (h.transitive hx htx) htx
      exact ((hpow T).mp htz).2 htt
  refine ⟨Z,⟨_,insert_mem h hz hc,ZFSet.mem_insert Z C,?_⟩,hpow⟩
  intro X _ hx
  rcases ZFSet.mem_insert_iff.mp hx with rfl|hxc
  · exact stage
  obtain ⟨hxf,hxl⟩ := (hC X).mp hxc
  apply Layer.rule_of_predecessors hxl h
  intro T ht hT
  exact ZFSet.mem_insert_of_mem Z ((hC T).mpr
    ⟨ZFSet.mem_union.mpr (Or.inr (child X hxf T ht)),hT⟩)

end Hierarchy
end Idempotent_Ultrafilters.Universe
