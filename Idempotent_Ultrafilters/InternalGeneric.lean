module

public import Idempotent_Ultrafilters.RawClosedFusion
public import Idempotent_Ultrafilters.RawProductSite
public import Idempotent_Ultrafilters.UniverseSmall

/-!
# Internally coded ground generics

A larger model with dependent choice can construct a generic filter for a
ground site as soon as the *ground* subsets of the carrier are enumerable
there. No enumeration of the larger model's dense sets is involved.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M N : Set V} {P : Type} [Preorder P] (S : Site M P)

/-- The upward closure of a coded descending sequence is coded as well. -/
theorem labels_chain (h : TransitiveZF M) {s : ℕ → P}
    (hs : omegaGraph (fun i => S.code (s i)) ∈ M) :
    S.labels {p : P | ∃ n, s n ≤ p} ∈ M := by
  have hu := Fusion.range_mem h hs
  have hd : Definable M (fun v : Env 1 =>
      ∃ x ∈ ZFSet.range (fun i => S.code (s i)), S.refines x (v 0)) := by
    apply Tower.bex h (Term.param hu)
    exact S.test (first M 1) (first M 0).weaken
  obtain ⟨D,hD,e⟩ := hd.separate h S.inside
  have eq : S.labels {p : P | ∃ n, s n ≤ p} = D := by
    apply ZFSet.ext
    intro x
    rw [e]
    constructor
    · intro hx
      obtain ⟨⟨p,n,hn⟩,rfl⟩ := ZFSet.mem_range.mp hx
      exact ⟨S.point p,_,ZFSet.mem_range.mpr ⟨n,rfl⟩,(S.law _ _).mpr hn⟩
    · rintro ⟨hx,y,hy,e'⟩
      obtain ⟨p,rfl⟩ := (S.elements _).mp hx
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hy
      exact ZFSet.mem_range.mpr ⟨⟨p,n,(S.law _ _).mp e'⟩,rfl⟩
  exact eq.symm ▸ hD

/-- Meet a request if possible, or certify that no refinement can meet it.
This handles partial enumerations and entries that are not dense. -/
def Respond (d x : V) :=
  x ∈ d ∨ ¬ ∃ y ∈ S.carrier, S.refines y x ∧ y ∈ d

theorem respond_def (h : TransitiveZF M) {k : ℕ} {d x : Env k → V}
    (hd : Term M d) (hx : Term M x) :
    Definable M (fun v => S.Respond (d v) (x v)) := by
  apply (hx.mem hd).or
  apply Definable.neg
  apply Tower.bex h (Term.param S.inside)
  exact (S.test (first M k) hx.weaken).and ((first M k).mem hd.weaken)

theorem respond_dense (d : V) (p : P) : ∃ q ≤ p, S.Respond d (S.code q) := by
  by_cases e : ∃ y ∈ S.carrier, S.refines y (S.code p) ∧ y ∈ d
  · obtain ⟨y,hy,hy',hyd⟩ := e
    obtain ⟨q,rfl⟩ := (S.elements _).mp hy
    exact ⟨q,(S.law _ _).mp hy',Or.inl hyd⟩
  · exact ⟨p,le_rfl,Or.inr e⟩

theorem internal_filter (h : TransitiveZF M) (hc : DependentChoice M)
    {B : V} (hb : B ∈ M) (hs : SmallSet M B) (p : P) :
    ∃ G, IsFilter G ∧ p ∈ G ∧ S.labels G ∈ M ∧
      ∀ d ∈ B, Dense {q | S.code q ∈ d} → ∃ q ∈ G, S.code q ∈ d := by
  obtain ⟨f,hf,hu,hcover⟩ := hs
  let R := fun (n : ℕ) (x : V) =>
    applyGraph f (nat n) ∈ B → S.Respond (applyGraph f (nat n)) x
  have hr : Definable M (fun v : Env 2 => R (num (v 0)) (v 1)) := by
    have d := (Term.param hf).app ((first M 1).num h) h (fun _ _ => hu)
    exact (d.mem (Term.param hb)).imp (S.respond_def h d (first M 0).weaken)
  have hd (n : ℕ) (a : P) : ∃ b ≤ a, R n (S.code b) := by
    obtain ⟨b,e,he⟩ := S.respond_dense (applyGraph f (nat n)) a
    exact ⟨b,e,fun _ => he⟩
  obtain ⟨s,hs,h0,hn⟩ := S.descending_sequence h hc hr hd p
  have hanti : Antitone s := antitone_nat_of_succ_le fun i => (hn i).1
  let G := {q : P | ∃ n, s n ≤ q}
  have hp : p ∈ G := ⟨0,le_of_eq h0⟩
  refine ⟨G,⟨⟨p,hp⟩,?_,?_⟩,hp,S.labels_chain h hs,?_⟩
  · rintro _ _ ⟨i,hi⟩ e
    exact ⟨i,hi.trans e⟩
  · rintro _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨s (max i j),⟨_,le_rfl⟩,(hanti (le_max_left i j)).trans hi,
      (hanti (le_max_right i j)).trans hj⟩
  · intro d hd' hden
    obtain ⟨n,en⟩ := hcover d hd'
    have he := (hn n).2
    unfold R at he
    rw [hu.apply_eq en] at he
    rcases he hd' with hm|hm
    · exact ⟨s (n+1),⟨_,le_rfl⟩,hm⟩
    obtain ⟨q,hq,hq'⟩ := hden (s (n+1))
    exact (hm ⟨_,S.point q,(S.law _ _).mpr hq',hq⟩).elim

theorem internal_generic (h : TransitiveZF M) (hn : TransitiveZF N) (sub : M ⊆ N)
    (hc : DependentChoice N) {B : V} (hb : B ∈ M)
    (he : ∀ x, x ∈ B ↔ x ∈ M ∧ x ⊆ S.carrier) (hs : SmallSet N B) (p : P) :
    ∃ G, S.GroundGeneric G ∧ p ∈ G ∧ S.labels G ∈ N := by
  obtain ⟨G,hg,hp,hl,hm⟩ := (S.rebase h hn sub).internal_filter hn hc (sub hb) hs p
  refine ⟨G,⟨hg,?_⟩,hp,hl⟩
  intro d hd hden
  obtain ⟨t,ht,e⟩ := ((first M 0).mem (Term.param hd)).separate h S.inside
  have sub' : t ⊆ S.carrier := fun _ hx => ((e _).mp hx).1
  have den : Dense {q | S.code q ∈ t} := by
    intro q
    obtain ⟨r,hr,hr'⟩ := hden q
    exact ⟨r,(e _).mpr ⟨S.point r,hr⟩,hr'⟩
  obtain ⟨q,hq,hr⟩ := hm t ((he t).mpr ⟨ht,sub'⟩) den
  exact ⟨q,hq,((e _).mp hr).2⟩

end Idempotent_Ultrafilters.Universe.Site
