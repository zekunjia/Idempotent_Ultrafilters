module

public import Idempotent_Ultrafilters.PureCapture

/-! # Acceptance above every finite stem from density -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

theorem bad_extend {i : ℕ} (hi : i ∈ A) (si : s ⊆ Iic i)
    (hbad : ¬ Captured M w F s)
    (step : ∀ k ∈ A, ∀ t ⊆ Iic k, ¬ Captured M w F t →
      ∀ j ∈ A, k < j → ¬ Captured M w F (insert j t))
    (n : ℕ) (t : Set ℕ) (sub : t ⊆ A ∩ Ioi i) (tn : t ⊆ Iio n) :
    ¬ Captured M w F (s ∪ t) := by
  induction n generalizing t with
  | zero =>
    have e : t = ∅ := eq_empty_of_forall_notMem fun _ hj => Nat.not_lt_zero _ (tn hj)
    simpa [e] using hbad
  | succ n ih =>
    by_cases hn : n ∈ t
    · let u := t \ {n}
      have us : u ⊆ A ∩ Ioi i := sdiff_subset.trans sub
      have ue : u ⊆ Iio n := fun _ hj => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (tn hj.1)) hj.2
      obtain ⟨k,hk,ik,kn,upper⟩ := last_before hi (sub hn).2
      have sk : s ∪ u ⊆ Iic k :=
        union_subset (si.trans (Iic_subset_Iic.mpr ik)) (fun _ hj => upper _ (us hj).1 (ue hj))
      have hq := step k hk _ sk (ih u us ue) n (sub hn).1 kn
      rw [← union_insert, show insert n u = t from insert_sdiff_self_of_mem hn] at hq
      exact hq
    · exact ih t sub (fun _ hj => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (tn hj))
        (fun e => hn (e ▸ hj)))

def front (w : Mixed.Family) (D : V) : Mixed.Family :=
  {s | s.Finite ∧ ∃ B ∈ w, Mathias.Valid s B ∧ ZFSet.pair (real s) (real B) ∈ D}

theorem front_mem (h : TransitiveZF M) (hw : family w ∈ M) (hd : D ∈ M)
    (hu : Mixed.FreeOn (reals M) w) : family (front w D) ∈ M := by
  let P (t : Set ℕ) := ∃ B ∈ reals M, B ∈ w ∧ Mathias.Valid t B ∧
    ZFSet.pair (real t) (real B) ∈ D
  have e : front w D = {t ∈ reals M | P t} := by
    ext t
    exact ⟨fun ⟨f,B,hb,v,p⟩ => ⟨Two.finite_real h f,B,hu.subset hb,hb,v,p⟩,
      fun ⟨_,B,_,hb,v,p⟩ => ⟨v.1,B,hb,v,p⟩⟩
  rw [e]
  apply byRule h P
  unfold P
  apply exReal h
  have b := (first M 1).toReal h
  have a := ((first M 0).toReal h).weaken
  exact ((b.mem (Term.param hw)).congr fun _ _ => mem_family).and
    ((Mathias.valid_def h a b).and ((Term.param hd).relation a b h))

theorem dense_capture (h : TransitiveZF M) (hw : family w ∈ M) (hd : D ∈ M)
    (hu : Mixed.FreeOn (reals M) w) (hn : PicksNumbers M w) (ht : PicksStems M w)
    (he : ForcingName.Dense {p : Cond M w | Mathias.code p.val ∈ D})
    (hs : s.Finite) : Captured M w (front w D) s := by
  by_contra bad
  obtain ⟨A,ha,hit⟩ := bad_tail h hw (front_mem h hw hd hu) hu hn ht
  obtain ⟨k,sk⟩ := finite_high s hs
  obtain ⟨i,hi,ki⟩ := (large_infinite h hu ha).exists_gt k
  have si := sk.trans (Iic_subset_Iic.mpr ki.le)
  have hb := hu.inter ha (tail h hu i)
  let p : Cond M w := ⟨⟨s,hs,_,hu.subset hb,large_infinite h hu hb,
    fun _ hj _ hl => lt_of_le_of_lt (si hj) hl.2⟩,hb⟩
  obtain ⟨q,hq,le⟩ := he p
  have hq' : q.val.s ∈ front w D :=
    ⟨q.val.fin,q.val.A,q.property,⟨q.val.fin,q.val.inf,q.val.lt⟩,hq⟩
  obtain ⟨n,qn⟩ := finite_high _ q.val.fin
  have qq : q.val.s \ s ⊆ A ∩ Ioi i :=
    fun _ hj => (le.2.1 hj.1).resolve_left hj.2
  have e := bad_extend hi si bad hit (n+1) _ qq fun _ hj => Nat.lt_succ_of_le (qn hj.1)
  rw [union_sdiff_cancel le.1] at e
  apply e
  refine ⟨_,hu.univ,fun E _ _ _ => ⟨0,?_⟩⟩
  simpa using hq'

end Pure

end Idempotent_Ultrafilters.Universe
