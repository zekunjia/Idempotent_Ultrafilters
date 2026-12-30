module

public import Idempotent_Ultrafilters.RawGeneric
public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.AlmostOrder

/-! # A ground-coded partial order for a forcing preorder -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

abbrev Factor (P : Type) [Preorder P] := Antisymmetrization P (· ≤ ·)

def project (p : P) : Factor P := toAntisymmetrization _ p

@[simp] theorem project_le {p q : P} : project p ≤ project q ↔ p ≤ q :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem projects : Function.Surjective (project (P := P)) := fun a =>
  ⟨ofAntisymmetrization _ a,toAntisymmetrization_ofAntisymmetrization ..⟩

noncomputable def block (x : V) : V :=
  ZFSet.sep (fun y => S.refines y x ∧ S.refines x y) S.carrier

theorem block_term (h : TransitiveZF M) {k : ℕ} {x : Env k → V} (a : Term M x) :
    Term M fun v => S.block (x v) :=
  (Term.param S.inside).comprehend h (fun v y => S.refines y (x v) ∧ S.refines (x v) y)
    ((S.test (first M k) a.weaken).and (S.test a.weaken (first M k)))

theorem block_mem (p : P) (z : V) :
    z ∈ S.block (S.code p) ↔ ∃ q : P, project q = project p ∧ S.code q = z := by
  rw [block,ZFSet.mem_sep,S.elements]
  constructor
  · rintro ⟨⟨q,rfl⟩,a,b⟩
    exact ⟨q,le_antisymm (project_le.mpr ((S.law q p).mp a))
      (project_le.mpr ((S.law p q).mp b)),rfl⟩
  · rintro ⟨q,e,rfl⟩
    exact ⟨⟨q,rfl⟩,(S.law q p).mpr (project_le.mp e.le),(S.law p q).mpr (project_le.mp e.ge)⟩

noncomputable def label (a : Factor P) := S.block (S.code (ofAntisymmetrization _ a))

theorem label_mem (a : Factor P) (z : V) :
    z ∈ S.label a ↔ ∃ p : P, project p = a ∧ S.code p = z := by
  rw [label,block_mem,show project (ofAntisymmetrization _ a) = a from
    toAntisymmetrization_ofAntisymmetrization ..]

theorem label_eq (p : P) : S.label (project p) = S.block (S.code p) := by
  apply ZFSet.ext
  intro z
  rw [label_mem,block_mem]

theorem label_inj : Function.Injective S.label := by
  rintro a b e
  obtain ⟨p,rfl⟩ := projects a
  have m := (S.label_mem (project p) (S.code p)).mpr ⟨p,rfl,rfl⟩
  rw [e,label_mem] at m
  obtain ⟨q,t,s⟩ := m
  exact (congrArg project (S.inj s)).symm.trans t

theorem labels_mem (h : TransitiveZF M) : ZFSet.range S.label ∈ M := by
  obtain ⟨t,mt,eq⟩ := (S.block_term h (first M 0)).image h S.inside
  suffices t = ZFSet.range S.label by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [eq,ZFSet.mem_range]
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨p,rfl⟩ := (S.elements _).mp m
    exact ⟨project p,S.label_eq p⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨p,rfl⟩ := projects a
    exact ⟨_,S.point p,(S.label_eq p).symm⟩

noncomputable def antisymSite (h : TransitiveZF M) : Site M (Factor P) where
  carrier := ZFSet.range S.label
  code := S.label
  inj := S.label_inj
  inside := S.labels_mem h
  elements _ := ZFSet.mem_range
  refines x y := ∃ a ∈ x, ∃ b ∈ y, S.refines a b
  law p q := by
    constructor
    · rintro ⟨a,ma,b,mb,r⟩
      obtain ⟨u,rfl,rfl⟩ := (S.label_mem _ _).mp ma
      obtain ⟨v,rfl,rfl⟩ := (S.label_mem _ _).mp mb
      exact project_le.mpr ((S.law u v).mp r)
    · obtain ⟨u,rfl⟩ := projects p
      obtain ⟨v,rfl⟩ := projects q
      intro e
      exact ⟨_,(S.label_mem _ _).mpr ⟨u,rfl,rfl⟩,_,(S.label_mem _ _).mpr ⟨v,rfl,rfl⟩,
        (S.law u v).mpr (project_le.mp e)⟩
  test := by
    intro k f g a b
    apply Tower.bex h a
    apply Tower.bex h b.weaken
    exact S.test (first M k).weaken (first M (k+1))

end Idempotent_Ultrafilters.Universe.Site
