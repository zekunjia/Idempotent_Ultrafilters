module

public import Idempotent_Ultrafilters.UniverseSmallUnion
public import Idempotent_Ultrafilters.UniverseFusion

/-! # Internally coded paths with a time-dependent transition relation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Play

open ForcingName

def Rule (M : Set V) (T : ℕ → V → V → Prop) :=
  ∀ {k : ℕ} {i : Env k → ℕ} {x y : Env k → V}, Number M i → Term M x → Term M y →
    Definable M fun v => T (i v) (x v) (y v)

variable {M : Set V} {A z : V} {T : ℕ → V → V → Prop}

theorem stamped (h : TransitiveZF M) (ha : A ∈ M)
    (ht : Rule M T) (hs : ∀ n, ∀ x ∈ A, ∃ y ∈ A, T n x y) :
    ∃ B ∈ M, ∃ R ∈ M, Serial B R ∧
      (∀ i : ℕ, ∀ x ∈ A, ZFSet.pair (nat i) x ∈ B) ∧
      ∀ (i : ℕ) x y, ZFSet.pair (ZFSet.pair (nat i) x) y ∈ R →
        ∃ a ∈ A, y = ZFSet.pair (nat (i+1)) a ∧ T i x a := by
  obtain ⟨B,hb,eb⟩ := cross_mem h h.infinity ha
  have incl (n) (x) (hx : x ∈ A) : ZFSet.pair (nat n) x ∈ B :=
    (eb _).mpr ⟨_,nat_mem_omega n,x,hx,rfl⟩
  let E (x y : V) := ∃ n : ℕ, ∃ a ∈ A, ∃ b ∈ A,
    ZFSet.pair (nat n) a = x ∧ ZFSet.pair (nat (n+1)) b = y ∧ T n a b
  have d : Definable M (fun v : Env 2 => E (v 0) (v 1)) := by
    unfold E
    apply exNat h
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param ha)
    have i := ((first M 2).num h).lift.lift
    have a := (first M 3).weaken
    have b := first M 4
    exact ((i.pair a h).eq (first M 1).weaken.weaken.weaken).and
      ((((Number.succ i h).pair b h).eq (Term.var M (4 : Fin 5))).and (ht i a b))
  obtain ⟨R,hr,er⟩ := relation_set h hb hb (R := E) d
  refine ⟨B,hb,R,hr,?_,incl,?_⟩
  · intro x hx
    obtain ⟨i,hi,a,hm,rfl⟩ := (eb _).mp hx
    obtain ⟨n,rfl⟩ := mem_omega.mp hi
    obtain ⟨b,hb',he⟩ := hs n a hm
    have hy := incl (n+1) _ hb'
    exact ⟨_,hy,(er _).mpr ⟨_,hx,_,hy,⟨n,a,hm,b,hb',rfl,rfl,he⟩,rfl⟩⟩
  · intro i x y e
    obtain ⟨_,_,_,_,⟨n,a,_,b,hb',rfl,rfl,t⟩,eq⟩ := (er _).mp e
    simp only [ZFSet.pair_inj,nat_inj.eq_iff] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨b,hb',rfl,t⟩

theorem chain (h : TransitiveZF M) (hc : DependentChoice M) (ha : A ∈ M) (hz : z ∈ A)
    (ht : Rule M T) (hs : ∀ n, ∀ x ∈ A, ∃ y ∈ A, T n x y) :
    ∃ F : ℕ → V, omegaGraph F ∈ M ∧ F 0 = z ∧
      (∀ i, F i ∈ A) ∧ ∀ i, T i (F i) (F (i+1)) := by
  obtain ⟨B,hb,R,hr,hser,incl,step⟩ := stamped h ha ht hs
  obtain ⟨u,hu,h0,_,next⟩ := hc B hb R hr hser _ (incl 0 z hz)
  have enc (i : ℕ) : ∃ a ∈ A, u i = ZFSet.pair (nat i) a := by
    induction i with
    | zero => exact ⟨z,hz,h0⟩
    | succ i ih =>
      obtain ⟨a,_,ea⟩ := ih
      obtain ⟨b,hb',eb,_⟩ := step i a _ (ea ▸ next i)
      exact ⟨b,hb',eb⟩
  choose F hF eq using enc
  have es : (fun i => ZFSet.pair (nat i) (F i)) = u := (funext eq).symm
  refine ⟨F,by rw [omegaGraph,es]; exact Fusion.range_mem h hu,
    (ZFSet.pair_inj.mp ((eq 0).symm.trans h0)).2,hF,?_⟩
  intro i
  obtain ⟨a,_,e,t⟩ := step i (F i) _ (by rw [← eq]; exact next i)
  rwa [(ZFSet.pair_inj.mp ((eq (i+1)).symm.trans e)).2]

end Idempotent_Ultrafilters.Universe.Rel.Play
