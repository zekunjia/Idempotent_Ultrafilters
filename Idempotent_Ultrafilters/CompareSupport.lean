module

public import Idempotent_Ultrafilters.RawQuotientHit
public import Idempotent_Ultrafilters.RawClosedReals

/-!
# Possible numerical values below a forcing condition

The support of a name below a condition contains all the numbers that
can be forced into the name by refinements. At a generic filter this
gives ground supersets of the value. If every such superset belongs to a
ground family, some member of the filter enforces this property for the
supports of all its refinements.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P} {u : V}

def support (u : V) (p : P) : Set ℕ :=
  {n | ∃ q ≤ p, S.memberAt (S.code q) (S.standard (nat n)) u}

def supportAt (u a : V) : Set ℕ :=
  {n | ∃ b ∈ S.carrier, S.refines b a ∧ S.memberAt b (S.standard (nat n)) u}

theorem supportAt_code (u : V) (p : P) : S.supportAt u (S.code p) = S.support u p := by
  ext n
  constructor
  · rintro ⟨b,hb,e,ht⟩
    obtain ⟨q,rfl⟩ := (S.elements _).mp hb
    exact ⟨q,(S.law _ _).mp e,ht⟩
  · rintro ⟨q,hq,e⟩
    exact ⟨_,S.point q,(S.law _ _).mpr hq,e⟩

theorem supportAt_term (h : TransitiveZF M) (hu : u ∈ M) {k : ℕ}
    {a : Env k → V} (ha : Term M a) : RealTerm M (fun v => S.supportAt u (a v)) := by
  unfold supportAt
  apply realAbstraction h
  apply Tower.bex h (Term.param S.inside)
  have t := first M (k+1)
  exact (S.test t ha.weaken.weaken).and
    (S.memberAt_def h t (S.standard_term h ((first M k).num h).lift) (Term.param hu))

theorem support_mem (h : TransitiveZF M) (hu : u ∈ M) (p : P) :
    S.support u p ∈ reals M := by
  rw [← S.supportAt_code]
  exact (S.supportAt_term h hu (Term.param (n := 0) (S.internal h p))).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem subset_support (h : TransitiveZF M) (hu : u ∈ M)
    (hg : S.GroundGeneric G) {X : Set ℕ} (hx : S.value G u = real X)
    {p : P} (hp : p ∈ G) : X ⊆ S.support u p := by
  intro i hi
  have e := S.atomic_mem_truth hg.1 (S.meets h hg)
    (S.standard_mem h (nat_mem_model h i)) hu
  rw [S.standard_value hg.1.inhabited,hx,mem_real] at e
  obtain ⟨q,hq,hf⟩ := e.mp hi
  obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
  exact ⟨r,rp,(S.bit_forces h hu i r).mpr ((S.bitTest u i).stronger rq hf)⟩

theorem support_below (h : TransitiveZF M) {w : Mixed.Family} (hw : family w ∈ M)
    {u : V} (hu : u ∈ M) {G : Set P} (hg : S.GroundGeneric G)
    {X : Set ℕ} (hx : S.value G u = real X) (hs : ∀ Y ∈ reals M, X ⊆ Y → Y ∈ w)
    (p : P) (hp : p ∈ G) : ∃ q ≤ p, q ∈ G ∧ ∀ r ≤ q, S.support u r ∈ w := by
  by_contra hn
  have test := ((S.supportAt_term h hu (first M 0)).mem (Term.param hw)).neg
  have ref : ∀ s ∈ G, ∃ r ≤ s, real (S.supportAt u (S.code r)) ∉ family w := by
    intro s hs'
    obtain ⟨q,hq,qp,qs⟩ := hg.1.common hp hs'
    have bad : ¬ ∀ r ≤ q, S.support u r ∈ w := fun e => hn ⟨q,qp,hq,e⟩
    push Not at bad
    obtain ⟨r,hr,he⟩ := bad
    exact ⟨r,hr.trans qs,by rwa [S.supportAt_code,mem_family]⟩
  obtain ⟨r,hr,he⟩ := S.hit_of_refinable h hg
    (F := fun a => real (S.supportAt u a) ∉ family w) test ref
  rw [S.supportAt_code,mem_family] at he
  exact he (hs _ (S.support_mem h hu r) (S.subset_support h hu hg hx hr))

end Idempotent_Ultrafilters.Universe.Site
