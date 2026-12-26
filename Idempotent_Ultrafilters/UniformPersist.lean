module

public import Idempotent_Ultrafilters.UniformBooks
public import Idempotent_Ultrafilters.CutNames

/-!
# Persistent truth for a pair of real readings

Each real may be represented by a name whose only children are
constant names for natural numbers. The corresponding book therefore
recovers its full value in every generic extension, not just the value's
natural-number trace. A condition forcing the formula at the ordered
pair of these names works for all subsequent readings through it.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {G : Set P}

private theorem book_name (h : TransitiveZF M) (hg : S.GroundGeneric G)
    {X : Set ℕ} (ha : X ∈ reals (S.ext G)) :
    ∃ c ∈ M, S.value G c = real X ∧ ∃ U ∈ M,
      (∀ z ∈ U, ∃ r ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair r i = z) ∧
      (∀ p i, ZFSet.pair (S.code p) (nat i) ∈ U ↔ (S.bitTest c i).forces p) ∧
      ∀ F, S.GroundGeneric F → ∀ Y : Set ℕ,
        Board.Reads U (S.labels F) (real Y) ↔ S.value F c = real Y := by
  obtain ⟨B,hb,eb⟩ := (S.standard_term h (first M 0)).image h h.infinity
  have cover : ∀ z ∈ real X, ∃ u ∈ B, S.value G u = z := by
    intro z hz
    exact ⟨_,(eb _).mpr ⟨z,real_subset_omega X hz,rfl⟩,S.standard_value hg.1.inhabited z⟩
  obtain ⟨c,hc,sub,ec⟩ := S.name_below_table h hg hb ha cover
  obtain ⟨U,hu,shape,test⟩ := Board.real_book S h hc
  refine ⟨c,hc,ec,U,hu,shape,test,?_⟩
  intro F hf Y
  have pureValue : S.value F c ⊆ ZFSet.omega := by
    intro z hz
    obtain ⟨p,_,u,hu',rfl⟩ := (S.mem_value _ _ _).mp hz
    obtain ⟨i,hi,rfl⟩ := (eb _).mp (ZFSet.pair_mem_prod.mp (sub hu')).2
    rw [S.standard_value hf.1.inhabited]
    exact hi
  obtain ⟨A,eq⟩ := subset_omega_iff.mp pureValue
  rw [Board.read_iff S h hc test hf,← eq]
  simp only [mem_real,real_inj.eq_iff]
  exact ⟨fun e => (Set.ext e).symm,fun e => by rw [e]; simp⟩

theorem persist_pair (h : TransitiveZF M) (hg : S.GroundGeneric G)
    (φ : Formula 3) {K x : V} (hk : K ∈ M) (hx : x ∈ M) {X Y : Set ℕ}
    (ha : X ∈ reals (S.ext G)) (hb : Y ∈ reals (S.ext G))
    (ht : φ.sat (S.ext G) (Fin.cons (ZFSet.pair (real X) (real Y)) (args K x))) :
    ∃ p ∈ G, ∃ U ∈ M, ∃ Z ∈ M,
      (∀ z ∈ U, ∃ r ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair r i = z) ∧
      (∀ z ∈ Z, ∃ r ∈ S.carrier, ∃ i ∈ ZFSet.omega, ZFSet.pair r i = z) ∧
      Board.Reads U (S.labels G) (real X) ∧ Board.Reads Z (S.labels G) (real Y) ∧
      (∀ B, (∀ d, d ∈ B ↔ d ∈ M ∧ d ⊆ S.carrier ∧ Dense {q | S.code q ∈ d}) →
        (∀ a b, a ≤ b ↔ S.code b ⊆ S.code a) →
          ∀ N, Board.Closed N S.carrier B (S.code p) U) ∧
      ∀ F, S.GroundGeneric F → p ∈ F → ∀ X' Y' : Set ℕ,
        Board.Reads U (S.labels F) (real X') → Board.Reads Z (S.labels F) (real Y') →
        X' ∈ reals (S.ext F) ∧ Y' ∈ reals (S.ext F) ∧
          φ.sat (S.ext F) (Fin.cons (ZFSet.pair (real X') (real Y')) (args K x)) := by
  obtain ⟨a,hm,ea,U,hu,su,tu,ru⟩ := S.book_name h hg ha
  obtain ⟨b,hn,eb,Z,hz,sz,_,rz⟩ := S.book_name h hg hb
  have pair : S.orderedName a b ∈ M :=
    (S.orderedName_term h (Term.param (n := 0) hm) (Term.param hn)).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  let e (i : Fin 2) := S.standard (args K x i)
  have he : ∀ i, e i ∈ M := fun i => S.standard_mem h
    (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i)
  have truth {F : Set P} (hf : S.GroundGeneric F) :
      φ.sat (S.ext F) (Fin.cons (ZFSet.pair (S.value F a) (S.value F b)) (args K x)) ↔
        ∃ q ∈ F, S.evaluate φ (Fin.cons (S.orderedName a b) e) (S.code q) := by
    rw [← S.orderedName_value hf.1.inhabited]
    exact S.truth_cons (S.atoms h) hf.1 (S.meets h hf) φ he
      (fun i => S.standard_value hf.1.inhabited (args K x i)) pair
  rw [← ea,← eb] at ht
  obtain ⟨p,hp,force⟩ := (truth hg).mp ht
  refine ⟨p,hp,U,hu,Z,hz,su,sz,(ru G hg X).mpr ea,(rz G hg Y).mpr eb,?_,?_⟩
  · exact fun _ hd ord => Board.closed_book S h ord hd hm tu p
  intro F hf hpf X' Y' hu' hz'
  have ex := (ru F hf X').mp hu'
  have ey := (rz F hf Y').mp hz'
  refine ⟨(S.mem_ext F _).mpr ⟨_,hm,ex⟩,(S.mem_ext F _).mpr ⟨_,hn,ey⟩,?_⟩
  rw [← ex,← ey]
  exact (truth hf).mpr ⟨p,hpf,force⟩

end Idempotent_Ultrafilters.Universe.Site
