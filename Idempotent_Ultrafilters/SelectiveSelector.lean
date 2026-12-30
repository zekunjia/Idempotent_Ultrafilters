module

public import Idempotent_Ultrafilters.RamseyGeneric
public import Idempotent_Ultrafilters.StrongUnionBase
public import Idempotent_Ultrafilters.UniverseAlgebra
public import Idempotent_Ultrafilters.UniverseEnlarge

/-!
# Reflecting selectivity by a single selector

For each real, one selected set simultaneously decides its side and
selects for the numerical map it may code. If a smaller model can
compute these choices on its own reals, it contains the induced trace
as a selective ultrafilter, without any equality of real domains.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V} {U : Mixed.Family} {R R' : V}

/-- Both requirements on the selected set are absolute statements
about reals. The graph value itself is required to be a real code. -/
def SelectiveSelector (M : Set V) (U : Mixed.Family) (R : V) : Prop :=
  ∀ X ∈ reals M, let Y := asReal (applyGraph R (real X))
    real Y = applyGraph R (real X) ∧ Y ∈ U ∧ (Y ⊆ X ∨ Y ⊆ Xᶜ) ∧
      ∀ f : ℕ → ℕ, X = codeGraph f → (∃ c, ∀ n ∈ Y, f n = c) ∨ InjOn f Y

namespace SelectiveSelector

private def Handles (X Y : Set ℕ) :=
  (Y ⊆ X ∨ Y ⊆ Xᶜ) ∧
    ((∃ c, ∀ n ∈ Y, Recovery.decode X n = c) ∨ InjOn (Recovery.decode X) Y)

private theorem handles_def (h : TransitiveZF M) {k : ℕ} {a b : Env k → Set ℕ}
    (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M fun v => Handles (a v) (b v) := by
  have ac : RealTerm M fun v => (a v)ᶜ :=
    realAbstraction h (fun v i => i ∉ a v)
      (FilterTest.digit ((first M k).num h) ha.weaken).neg
  apply ((subsetReal h hb ha).or (subsetReal h hb ac)).and
  apply Definable.or
  · apply exNat h
    apply allNat h
    have i := (first M (k+1)).num h
    exact (FilterTest.digit i hb.weaken.weaken).imp
      (eqNat (Recovery.decode_term h ha.weaken.weaken i) ((first M k).num h).lift)
  have d : Definable M fun v => ∀ i ∈ b v, ∀ j ∈ b v,
      Recovery.decode (a v) i = Recovery.decode (a v) j → i = j := by
    apply allNat h
    have i := (first M k).num h
    apply (FilterTest.digit i hb.weaken).imp
    apply allNat h
    have j := (first M (k+1)).num h
    apply (FilterTest.digit j hb.weaken.weaken).imp
    exact (eqNat (Recovery.decode_term h ha.weaken.weaken i.lift)
      (Recovery.decode_term h ha.weaken.weaken j)).imp (eqNat i.lift j)
  exact d.congr fun _ _ => ⟨fun e i hi j hj => e i hi j hj,fun e _ hi _ hj => e hi hj⟩

private theorem handles_exists (h : TransitiveZF M) (su : SelectiveOn M U)
    {X : Set ℕ} (mx : X ∈ reals M) : ∃ Y ∈ U, Handles X Y := by
  have side : ∃ A ∈ U, A ⊆ X ∨ A ⊆ Xᶜ := by
    rcases su.1.either X mx with e|e
    · exact ⟨_,e,Or.inl Subset.rfl⟩
    · exact ⟨_,e,Or.inr Subset.rfl⟩
  obtain ⟨A,ma,dec⟩ := side
  obtain ⟨B,mb,sel⟩ := su.2 _ (Recovery.map_code h mx)
  refine ⟨A ∩ B,su.1.inter ma mb,dec.imp (inter_subset_left.trans ·)
    (inter_subset_left.trans ·),?_⟩
  rcases sel with ⟨c,e⟩|e
  · exact Or.inl ⟨c,fun i hi => e i hi.2⟩
  · exact Or.inr (e.mono inter_subset_right)

theorem exists_graph (h : TransitiveZF M) (hc : InternalChoice M)
    (mu : family U ∈ M) (su : SelectiveOn M U) :
    ∃ R ∈ M, Functional R ∧ SelectiveSelector M U R := by
  let P (x y : V) := y ∈ family U ∧ Handles (asReal x) (asReal y)
  have test : Definable M fun v : Env 2 => P (v 1) (v 0) :=
    ((first M 1).mem (Term.param mu)).and
      (handles_def h ((first M 0).weaken.toReal h) ((first M 1).toReal h))
  have ex (x) (mx : x ∈ family (reals M)) : ∃ y ∈ M, P x y := by
    obtain ⟨X,mX,rfl⟩ := mem_family_iff.mp mx
    obtain ⟨Y,mY,ok⟩ := handles_exists h su mX
    exact ⟨real Y,su.1.subset mY,mem_family.mpr mY,by rwa [asReal_real,asReal_real]⟩
  obtain ⟨f,t,p⟩ := hc.select_definable h (reals_mem h) (P := P) test ex
  obtain ⟨R,mr,fr,edge⟩ := t.graph h (reals_mem h)
  refine ⟨R,mr,fr,fun X mx => ?_⟩
  have m := mem_family.mpr mx
  obtain ⟨mem,ok⟩ := p _ m
  obtain ⟨Y,my,eq⟩ := mem_family_iff.mp mem
  rw [asReal_real,← eq,asReal_real] at ok
  dsimp only
  rw [fr.apply_eq (edge _ m),← eq,asReal_real]
  refine ⟨rfl,my,ok.1,fun f hf => ?_⟩
  have sel := ok.2
  rwa [hf,Recovery.leftInverse] at sel

theorem restrict (s : SelectiveSelector M U R) (hn : TransitiveZF N) (sub : N ⊆ M)
    (fu : Mixed.FreeOn (reals M) U) (mr : R' ∈ N) (fr : Functional R')
    (agree : ∀ X ∈ reals N, applyGraph R' (real X) = applyGraph R (real X)) :
    ∃ u ⊆ U, family u ∈ N ∧ SelectiveOn N u := by
  let u := {X ∈ reals N | X ∈ U}
  have mu : family u ∈ N := by
    apply byRule hn (fun X => X ∈ U)
    have x := (first N 0).toReal hn
    have y := ((Term.param mr).app x hn (fun _ _ => fr)).toReal hn
    apply (subsetReal hn y x).congr
    intro v mv
    have mx : asReal (v 0) ∈ reals N := x.closed v mv
    obtain ⟨_,my,side,_⟩ := s _ (sub mx)
    rw [agree _ mx]
    refine ⟨fu.upward my (sub mx),fun a => side.resolve_right fun b => ?_⟩
    obtain ⟨i,hi,hi'⟩ := free_disjoint fu my a
    exact b hi hi'
  have free : Mixed.FreeOn (reals N) u := by
    refine ⟨fun _ e => e.1,⟨univ_real hn,fu.univ⟩,fun e => fu.empty e.2,
      fun a b c => ⟨b,fu.upward a.2 (sub b) c⟩,
      fun a b => ⟨inter_mem_reals hn a.1 b.1,fu.inter a.2 b.2⟩,?_,
      fun n a => fu.free n a.2⟩
    intro X mx
    exact (fu.either X (sub mx)).imp (fun e => ⟨mx,e⟩) (fun e => ⟨compl_mem_reals hn mx,e⟩)
  refine ⟨u,fun _ e => e.2,mu,free,?_⟩
  intro f mf
  have mx := numeric_real hn mf
  obtain ⟨eq,my,_,sel⟩ := s (codeGraph f) (sub mx)
  refine ⟨_,⟨?_,my⟩,sel f rfl⟩
  rw [mem_reals,eq,← agree _ mx]
  exact ((Term.param mr).app (Term.param mx) hn (fun _ _ => fr)).closed Fin.elim0
    (fun i => Fin.elim0 i)

end SelectiveSelector

end Idempotent_Ultrafilters.Universe
