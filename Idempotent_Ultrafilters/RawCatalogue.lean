module

public import Idempotent_Ultrafilters.RawLocal

/-!
# Ground coding of the first-order forcing catalogue

Each formula produces locally coded demands. In the existential case
it is not enough for the individual instances to be coded separately:
their union is coded by a single existential quantifier over raw ground
names, using the uniform definition of the forcing relation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {n : ℕ}

private theorem witness_def (h : TransitiveZF M) (φ : Formula (n+1))
    {e : Fin n → V} (he : ∀ i, e i ∈ M) :
    Definable M fun v : Env 1 => ∃ x ∈ M, S.evaluate φ (Fin.cons x e) (v 0) := by
  have g := S.evaluate_def (a := fun v : Env 2 => Fin.cons (v 0) e)
    h φ (first M 0).weaken (by
      intro i
      cases i using Fin.cases with
      | zero => exact first M 1
      | succ j => simpa only [Fin.cons_succ] using Term.param (n := 2) (he j))
  exact g.ex.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

private theorem witness_iff (h : TransitiveZF M) (φ : Formula (n+1))
    {e : Fin n → V} (he : ∀ i, e i ∈ M) (p : P) :
    (∃ y : S.names, (φ.compile S.names (Fin.cons y.val (fun i => S.unpack (e i)))).forces p) ↔
      ∃ x ∈ M, S.evaluate φ (Fin.cons x e) (S.code p) := by
  have step (x : V) (hx : x ∈ M) :=
    S.evaluate_iff (S.atoms h) φ (e := Fin.cons x e) (Definable.cons_mem hx he) p
  simp only [unpack_cons] at step
  constructor
  · rintro ⟨⟨_,x,hx,rfl⟩,hp⟩
    exact ⟨x,hx,(step x hx).mpr hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨⟨_,x,hx,rfl⟩,(step x hx).mp hp⟩

theorem local_formula (h : TransitiveZF M)
    (heq : ∀ x ∈ M, ∀ y ∈ M, S.Local ((S.unpack x).equality (S.unpack y)))
    (hmem : ∀ x ∈ M, ∀ y ∈ M, S.Local ((S.unpack x).membership (S.unpack y)))
    (φ : Formula n) {e : Fin n → V} (he : ∀ i, e i ∈ M) :
    S.Local (φ.compile S.names (fun i => S.unpack (e i))) := by
  induction φ with
  | eq i j => exact heq _ (he i) _ (he j)
  | mem i j => exact hmem _ (he i) _ (he j)
  | neg φ ih => exact S.local_neg h (ih he)
  | and φ ψ ih jh => exact S.local_both h (ih he) (jh he)
  | ex φ ih =>
    rw [Formula.compile]
    apply S.local_any h
    · rintro ⟨_,x,hx,rfl⟩
      have g := ih (e := Fin.cons x e) (Definable.cons_mem hx he)
      rwa [unpack_cons] at g
    · exact S.coded_of_def h (R := fun z => ∃ x ∈ M, S.evaluate φ (Fin.cons x e) z)
        (S.witness_def h φ he) (S.witness_iff h φ he)

theorem local_catalogue (h : TransitiveZF M)
    (heq : ∀ x ∈ M, ∀ y ∈ M, S.Local ((S.unpack x).equality (S.unpack y)))
    (hmem : ∀ x ∈ M, ∀ y ∈ M, S.Local ((S.unpack x).membership (S.unpack y))) :
    ∀ D ∈ Formula.catalogue S.names, S.Coded (fun p => p ∈ D) := by
  intro D hd
  obtain ⟨n,hd⟩ := Set.mem_iUnion.mp hd
  obtain ⟨φ,hd⟩ := Set.mem_iUnion.mp hd
  obtain ⟨v,hd⟩ := Set.mem_iUnion.mp hd
  have names (i : Fin n) : ∃ x ∈ M, S.unpack x = (v i).val := (v i).property
  choose e he hv using names
  have eq : (fun i => S.unpack (e i)) = fun i => (v i).val := funext hv
  have g := S.local_formula h heq hmem φ he
  rw [eq] at g
  exact g.2 D hd

end Idempotent_Ultrafilters.Universe.Site
