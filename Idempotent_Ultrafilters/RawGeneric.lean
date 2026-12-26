module

public import Idempotent_Ultrafilters.RawEdgeTests
public import Idempotent_Ultrafilters.RawCatalogue
public import Idempotent_Ultrafilters.RawExtension

/-! # The forcing theorem for every ground-generic filter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)


open ForcingName.Formula

def GroundGeneric (G : Set P) := IsFilter G ∧
  ∀ t ∈ M, Dense {p | S.code p ∈ t} → ∃ p ∈ G, S.code p ∈ t

variable {G : Set P}

theorem meets (h : TransitiveZF M) (hg : S.GroundGeneric G) :
    Meets G (catalogue S.names) := by
  intro D hd
  obtain ⟨t,ht,he⟩ := S.local_catalogue h (S.local_equality h) (S.local_membership h) D hd
  have eq : D = {p | S.code p ∈ t} := Set.ext he
  have den := catalogue_dense D hd
  rw [eq] at den ⊢
  exact hg.2 t ht den

theorem generic_extension (h : TransitiveZF M) (hg : S.GroundGeneric G) :
    TransitiveZF (S.ext G) := S.extension h hg.1 (S.meets h hg)

theorem truth (h : TransitiveZF M) (hg : S.GroundGeneric G) {n : ℕ}
    (φ : Formula n) {a : Fin n → V} (ha : ∀ i, a i ∈ M) :
    φ.sat (S.ext G) (fun i => S.value G (a i)) ↔
      ∃ p ∈ G, S.evaluate φ a (S.code p) := by
  have hv : ∀ i, S.unpack (a i) ∈ S.names := fun i => ⟨_,ha i,rfl⟩
  exact (Formula.truth (φ := φ) hg.1 (catalogue_meets (S.meets h hg) hv)).trans
    (exists_congr fun p => and_congr_right fun _ => (S.evaluate_iff (S.atoms h) φ ha p).symm)

theorem generic_exists (h : TransitiveZF M) (hc : M.Countable) (p : P) :
    ∃ G, S.GroundGeneric G ∧ p ∈ G ∧ (S.ext G).Countable ∧ TransitiveZF (S.ext G) := by
  let D := fun t : V => {q : P | S.code q ∈ t}
  have hd := (hc.mono (Set.inter_subset_left (t := {t | Dense (D t)}))).image D
  obtain ⟨G,hg,hp,hm⟩ := exists_filter p hd (by rintro _ ⟨_,⟨_,he⟩,rfl⟩; exact he)
  have hgen : S.GroundGeneric G :=
    ⟨hg,fun t ht hden => hm (D t) ⟨t,⟨ht,hden⟩,rfl⟩⟩
  exact ⟨G,hgen,hp,(S.names_countable hc).image _,S.generic_extension h hgen⟩

end Idempotent_Ultrafilters.Universe.Site
