module

public import Idempotent_Ultrafilters.RelTukey
public import Idempotent_Ultrafilters.RelFront
public import Idempotent_Ultrafilters.RelGeneration

/-!
# A cofinal map gives an internal finite-test certificate

For a monotone map on a selective family, the positive information in a
finite part of the input suffices to force each positive output digit on a
suitable cone. This gives a closed monotone certificate directly, without
introducing a code for continuous functions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p q : Mixed.Family} {g : V}

namespace Tukey

/-- The finite information in `t` forces output digit `k`. -/
def Hits (p : Mixed.Family) (g : V) (t : Set ℕ) (k : ℕ) :=
  ∀ Y ∈ p, t ⊆ Y → k ∈ value g Y

theorem hits_def (h : TransitiveZF M) (wp : family p ∈ M) (mg : g ∈ M)
    {d : ℕ} {t : Env d → Set ℕ} {k : Env d → ℕ} (ht : RealTerm M t) (hk : Number M k) :
    Definable M fun v => Hits p g (t v) (k v) := by
  unfold Hits
  have mp : Term M (fun _ : Env d => family p) := Term.param wp
  apply allMembers h mp
  have y := (first M d).toReal h
  exact (subsetReal h ht.weaken y).imp ((Term.param mg).relation y hk.lift h)

def Settles (M : Set V) (p : Mixed.Family) (g : V) (i : ℕ) (X : Set ℕ) :=
  ∀ t ∈ reals M, t ⊆ Iic i → ∀ k ≤ i, ¬ Hits p g t k →
    ∃ Y ∈ p, t ⊆ Y ∧ X ⊆ Y ∧ k ∉ value g Y

theorem settles_def (h : TransitiveZF M) (wp : family p ∈ M) (mg : g ∈ M)
    {d : ℕ} {i : Env d → ℕ} {x : Env d → Set ℕ} (hi : Number M i) (hx : RealTerm M x) :
    Definable M fun v => Settles M p g (i v) (x v) := by
  have b : RealTerm M (fun v => Iic (i v)) :=
    realAbstraction h (fun v j => j ≤ i v) (Diagonal.le ((first M d).num h) hi.lift)
  unfold Settles
  apply FilterTest.forallReal h
  have t := (first M d).toReal h
  apply (subsetReal h t b.weaken).imp
  apply allNat h
  have k := (first M (d+1)).num h
  apply (Diagonal.le k hi.lift.lift).imp
  apply (hits_def h wp mg t.weaken k).neg.imp
  have mp : Term M (fun _ : Env (d+2) => family p) := Term.param wp
  apply someMember h mp
  have y := (first M (d+2)).toReal h
  exact (subsetReal h t.weaken.weaken y).and
    ((subsetReal h hx.weaken.weaken.weaken y).and ((Term.param mg).relation y k.lift h).neg)

/-- Only finite intersections are taken at an individual stage. -/
theorem settles_exists (hp : Mixed.FreeOn (reals M) p) (g : V) (i : ℕ) :
    ∃ X ∈ p, Settles M p g i X := by
  have ex (t : Set ℕ) (k : ℕ) : ∃ Y ∈ p, ¬ Hits p g t k → t ⊆ Y ∧ k ∉ value g Y := by
    by_cases a : Hits p g t k
    · exact ⟨_,hp.univ,fun b => (b a).elim⟩
    · unfold Hits at a
      push Not at a
      obtain ⟨Y,hy,ty,no⟩ := a
      exact ⟨_,hy,fun _ => ⟨ty,no⟩⟩
  choose Y hy miss using ex
  have big := Pure.finite_intersection hp (finite_Iic i).powerset
    (fun t => {j | ∀ k ∈ Iic i, j ∈ Y t k})
    (fun t _ => Pure.finite_intersection hp (finite_Iic i) (Y t) fun k _ => hy t k)
  exact ⟨_,big,fun t _ ti k ki bad =>
    ⟨_,hy t k,(miss t k bad).1,fun _ a => a t ti k ki,(miss t k bad).2⟩⟩

theorem Map.cone (a : Map g q p) (h : TransitiveZF M) (dc : DependentChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (mg : g ∈ M) :
    ∃ H ∈ p, ∀ X ∈ p, X ⊆ H → ∀ k ∈ value g X, ∃ t ⊆ X, t.Finite ∧ Hits p g t k := by
  have x := (Term.var M (1 : Fin 2)).toReal h
  have dx : Definable M fun v : Env 2 => asReal (v 1) ∈ p :=
    (x.mem (Term.param wp)).congr fun _ _ => mem_family
  obtain ⟨W,mw,w⟩ := choose_rows h dc (P := fun i X => X ∈ p ∧ Settles M p g i X)
    (dx.and (settles_def h wp mg ((first M 1).num h) x)) (fun i => by
      obtain ⟨X,hx,s⟩ := settles_exists hp.1 g i
      exact ⟨_,hp.1.subset hx,hx,s⟩)
  obtain ⟨H,hh,diag⟩ := Pure.diagonal h hp mw (fun i => (w i).1)
  refine ⟨H,hh,fun X hx sub k hk => ?_⟩
  obtain ⟨i,hi,ki⟩ := free_disjoint hp.1 hx (Pure.tail h hp.1 k)
  have fin : (X ∩ Iic i).Finite := (finite_Iic i).subset inter_subset_right
  refine ⟨_,inter_subset_left,fin,?_⟩
  by_contra bad
  obtain ⟨Y,hy,ty,wy,no⟩ := (w i).2 _ (Two.finite_real h fin)
    inter_subset_right k (Nat.le_of_lt ki) bad
  apply no
  refine a.2.1 X hx Y hy ?_ hk
  intro j hj
  rcases le_or_gt j i with ji|ij
  · exact ty ⟨hj,ji⟩
  · exact wy (diag i (sub hi) j (sub hj) ij)

end Tukey

theorem TukeyBelow.cube (t : TukeyBelow M q p) (h : TransitiveZF M) (dc : DependentChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hq : IsUF M q) :
    ∃ c ∈ M, ∀ X ∈ reals M, X ∈ q ↔ ∃ Y ∈ p, Cube c X Y := by
  obtain ⟨g,mg,a⟩ := t
  obtain ⟨H,hh,cone⟩ := a.cone h dc hp wp mg
  let P (s t : Set ℕ) := ∃ k ∈ s, Tukey.Hits p g t k
  have test : Pure.StemTest M P := by
    intro d s t hs ht
    unfold P
    apply exNat h
    have k := (first M d).num h
    exact (FilterTest.digit k hs.weaken).and (Tukey.hits_def h wp mg ht.weaken k)
  obtain ⟨c,mc,ec⟩ := Pure.stem_table h test
  refine ⟨c,mc,fun X hx => ⟨fun e => ?_,?_⟩⟩
  · obtain ⟨Y,hy,sub⟩ := a.2.2 X e
    refine ⟨Y,hy,fun s t fs ft st sn ty => ?_⟩
    obtain ⟨k,ks,force⟩ := (ec s (Two.finite_real h fs) t (Two.finite_real h ft)).mp st
    exact sn ks (sub (force Y hy ty))
  · rintro ⟨Y,hy,sat⟩
    have big := hp.1.inter hy hh
    refine hq.upward (a.1 _ big) hx (fun k hk => ?_)
    obtain ⟨t,ty,ft,force⟩ := cone _ big inter_subset_right k hk
    by_contra kn
    have fs := finite_singleton k
    exact sat {k} t fs ft ((ec _ (Two.finite_real h fs) _ (Two.finite_real h ft)).mpr
      ⟨k,rfl,force⟩) (singleton_subset_iff.mpr kn) (ty.trans inter_subset_left)

theorem TukeyBelow.generated (t : TukeyBelow M q p) (h : TransitiveZF M)
    (hc : InternalChoice M) (hp : SelectiveOn M p) (wp : family p ∈ M)
    (hq : IsUF M q) : Generated M p q := by
  obtain ⟨_,mc,e⟩ := t.cube h (hc.dependentChoice h) hp wp hq
  exact (of_cube h hc hp wp hq mc e).generated h hc hp wp hq

end Idempotent_Ultrafilters.Universe.Rel
