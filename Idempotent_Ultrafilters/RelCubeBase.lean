module

public import Idempotent_Ultrafilters.RelComputed
public import Idempotent_Ultrafilters.RelUniqueChoice
public import Idempotent_Ultrafilters.PureSite
public import Idempotent_Ultrafilters.PureChoices

/-!
# Closed monotone certificates on two real coordinates

Each forbidden pair consists of finite positions absent from the first
coordinate and finite positions present in the second. Only such pairs
are read from a code, so the same test applies also to external inputs.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {c : V} {X X' Y Y' : Set ℕ}

def Cube (c : V) (X Y : Set ℕ) : Prop :=
  ∀ s t : Set ℕ, s.Finite → t.Finite → ZFSet.pair (real s) (real t) ∈ c →
    s ⊆ Xᶜ → t ⊆ Y → False

theorem Cube.mono (hc : Cube c X Y) (hx : X ⊆ X') (hy : Y' ⊆ Y) : Cube c X' Y' :=
  fun s t hs ht he ha hb =>
    hc s t hs ht he (ha.trans (compl_subset_compl.mpr hx)) (hb.trans hy)

theorem cube_failure : ¬ Cube c X Y ↔
    ∃ s t : Set ℕ, s.Finite ∧ t.Finite ∧ ZFSet.pair (real s) (real t) ∈ c ∧
      s ⊆ Xᶜ ∧ t ⊆ Y := by
  constructor
  · intro hn
    by_contra he
    exact hn fun s t hs ht hc hx hy => he ⟨s,t,hs,ht,hc,hx,hy⟩
  · rintro ⟨s,t,hs,ht,hc,hx,hy⟩ hh
    exact hh s t hs ht hc hx hy

theorem Cube.refute (hc : ¬ Cube c X Y) :
    ∃ s t : Set ℕ, s.Finite ∧ t.Finite ∧ s ⊆ Xᶜ ∧ t ⊆ Y ∧ ¬ Cube c sᶜ t := by
  obtain ⟨s,t,hs,ht,he,hx,hy⟩ := cube_failure.mp hc
  exact ⟨s,t,hs,ht,hx,hy,fun h => h s t hs ht he (by simp) Subset.rfl⟩

theorem Cube.finite_iff : Cube c X Y ↔
    ∀ s t : Set ℕ, s.Finite → t.Finite → s ⊆ Xᶜ → t ⊆ Y → Cube c sᶜ t := by
  constructor
  · intro h _ _ _ _ hs ht
    exact h.mono (fun _ hx hm => hs hm hx) ht
  · intro he s t hs ht hmem hx hy
    exact he s t hs ht hx hy s t hs ht hmem (by simp) Subset.rfl

theorem Cube.complement_term (h : TransitiveZF M) {k : ℕ} {a : Env k → Set ℕ}
    (ha : RealTerm M a) : RealTerm M fun v => (a v)ᶜ := by
  have hu : RealTerm M (fun _ : Env k => univ) := Term.param (univ_real h)
  simpa only [sdiff_eq,univ_inter] using diffReal h hu ha

theorem cube_def (h : TransitiveZF M) {k : ℕ} {a : Env k → V} {x y : Env k → Set ℕ}
    (hc : Term M a) (hx : RealTerm M x) (hy : RealTerm M y) :
    Definable M fun v => Cube (a v) (x v) (y v) := by
  have d : Definable M fun v => ∃ s ∈ reals M, ∃ t ∈ reals M, s.Finite ∧ t.Finite ∧
      ZFSet.pair (real s) (real t) ∈ a v ∧ s ⊆ (x v)ᶜ ∧ t ⊆ y v := by
    apply exReal h
    apply exReal h
    have s := ((first M k).toReal h).weaken
    have t := (first M (k+1)).toReal h
    exact ((infinite_def h s).neg.congr fun _ _ => not_not).and
      (((infinite_def h t).neg.congr fun _ _ => not_not).and
        ((hc.weaken.weaken.relation s t h).and
          ((subsetReal h s (Cube.complement_term h hx.weaken.weaken)).and
            (subsetReal h t hy.weaken.weaken))))
  apply d.neg.congr
  intro v _
  constructor
  · intro e s t hs ht hn ha hb
    exact e ⟨s,Two.finite_real h hs,t,Two.finite_real h ht,hs,ht,hn,ha,hb⟩
  · rintro e ⟨s,_,t,_,hs,ht,hn,ha,hb⟩
    exact e s t hs ht hn ha hb

theorem Cube.pair_graph (h : TransitiveZF M) {P : Set ℕ → Set ℕ → Prop}
    (hd : Definable M fun v : Env 2 => P (asReal (v 0)) (asReal (v 1))) :
    ∃ C ∈ M, ∀ A ∈ reals M, ∀ B ∈ reals M, ZFSet.pair (real A) (real B) ∈ C ↔ P A B := by
  apply Pure.stem_table h
  intro k s t hs ht
  have d : Definable M fun v => ∃ y ∈ M, ∃ x ∈ M,
      x = real (s v) ∧ y = real (t v) ∧ P (asReal x) (asReal y) := by
    apply Hierarchy.exValue
    apply Hierarchy.exValue
    exact ((first M (k+1)).eq hs.weaken.weaken).and
      (((first M k).weaken.eq ht.weaken.weaken).and
        (hd.reindex (Fin.cons (0 : Fin (k+2)) (fun _ : Fin 1 => 1))))
  apply d.congr
  intro v hv
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,e⟩
    simpa only [asReal_real] using e
  · intro e
    exact ⟨_,ht.closed v hv,_,hs.closed v hv,rfl,rfl,by simp only [asReal_real,e]⟩

theorem Cube.graph (h : TransitiveZF M) (hc : c ∈ M) :
    ∃ R ∈ M, ∀ X ∈ reals M, ∀ Y ∈ reals M, ZFSet.pair (real X) (real Y) ∈ R ↔ Cube c X Y :=
  Cube.pair_graph h (P := Cube c) (cube_def h (Term.param hc)
    ((first M 1).toReal h) ((Term.var M (1 : Fin 2)).toReal h))

theorem Cube.leaf (h : TransitiveZF M) {r : Mixed.Family} (hr : family r ∈ M)
    (ht : Finitary M r) (hm : Increasing M r) :
    ∃ c ∈ M, ∀ X ∈ reals M, ∀ Y, Cube c X Y ↔ X ∈ r := by
  have td := (complement_term h ((first M 1).toReal h)).mem (Term.param hr)
  obtain ⟨c,hc,he⟩ := pair_graph h (P := fun s _ => sᶜ ∉ r)
    (td.neg.congr fun _ _ => not_congr mem_family)
  obtain ⟨k,hk⟩ := ht
  refine ⟨c,hc,fun X hx Y => ⟨?_,?_⟩⟩
  · intro hd
    let s := Iio k \ X
    have fs : s.Finite := (finite_Iio k).subset sdiff_subset
    have hs := Two.finite_real h fs
    have e : sᶜ ∈ r := by
      by_contra hn
      exact hd s ∅ fs finite_empty ((he s hs _ (empty_real h)).mpr hn)
        (fun _ ha => ha.2) (empty_subset _)
    apply (hk X hx _ (compl_mem_reals h hs) ?_).mpr e
    intro i hi
    exact ⟨fun hxi hsi => hsi.2 hxi,fun hsi => by_contra fun hxi => hsi ⟨hi,hxi⟩⟩
  · intro e s t hs ht' hst hs' _
    have hs'' := Two.finite_real h hs
    exact (he s hs'' _ (Two.finite_real h ht')).mp hst
      (hm X hx _ (compl_mem_reals h hs'') (fun _ hx' hsx => hs' hsx hx') e)

end Idempotent_Ultrafilters.Universe.Rel
