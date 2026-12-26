module

public import Idempotent_Ultrafilters.Frames

/-!
# Limits along interleaved intervals

At stage k, the finite prediction holds on a band of indices up to the next
cutoff. The block at stage k+1 preserves every relevant query there. For two
interleaved chains one union of bands is large, and the same choice works for
both input coordinates.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter List

def predict (p : ℕ → Frame) (j : Bool) : Bits :=
  fun i => ((p (i+1)).s j).getD i false

def band (p : ℕ → Frame) (cut : ℕ → ℕ) : Set ℕ :=
  {n | ∃ k, (p k).n ≤ n ∧ n < cut k}

theorem cover_bands {p q : ℕ → Frame} {U : Ultrafilter ℕ} (hf : Free U)
    (h : ∀ k, (p k).n < (q k).n) (h' : ∀ k, (q k).n < (p (k+1)).n) :
    band p (fun k => (q k).n) ∈ U ∨ band q (fun k => (p (k+1)).n) ∈ U := by
  have hm : StrictMono (fun k => (p k).n) :=
    strictMono_nat_of_lt_succ fun k => (h k).trans (h' k)
  apply Ultrafilter.union_mem_iff.mp
  refine mem_of_superset (hf.tail (p 0).n) ?_
  intro n hn
  have hu : ∃ k, n < (p (k+1)).n := ⟨n, hm.id_le (n+1)⟩
  let k := Nat.find hu
  have hk : n < (p (k+1)).n := Nat.find_spec hu
  have hlo : (p k).n ≤ n := by
    rcases eq_or_ne k 0 with he | he
    · rw [he]
      exact hn
    · have hprev := Nat.find_min hu (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero he)] at hprev
      exact le_of_not_gt hprev
  rcases lt_or_ge n (q k).n with hlt | hge
  · exact .inl ⟨k, hlo, hlt⟩
  · exact .inr ⟨k, hge, hk⟩

theorem read_limit {T : Test} {p : ℕ → Frame} {cut : ℕ → ℕ} {z : Input}
    {U V : Ultrafilter ℕ} {D : Set ℕ → Prop} (hU : Free U) (hd : TailRule D V) (hx : T.X ∈ U)
    (hb : band p cut ∈ U) (hr : ∀ k, Ready T (p k)) (ha : ∀ k, Aligned (p k) z)
    (hn : ∀ k, Next T (p k) (cut k) (p (k+1))) (hc : ∀ k, (p k).n ≤ cut k)
    (j : Bool) :
    ∃ A : Set ℕ, (D A ↔ {i | coord z j i = true} ∈ V) ∧
      answers U T.H A = predict p j := by
  have hcut : StrictMono cut :=
    strictMono_nat_of_lt_succ fun k => (hn k).2.1.trans_le (hc _)
  have hlen : StrictMono (fun k => ((p k).a j).length) :=
    strictMono_nat_of_lt_succ fun k => ((hn k).2.2 j).2.2.2.1
  have hslen : StrictMono (fun k => ((p k).s j).length) :=
    strictMono_nat_of_lt_succ fun k => ((hn k).2.2 j).2.2.1
  have hs {r k : ℕ} (h : r ≤ k) : (p r).s j <+: (p k).s j := by
    induction h with
    | refl => exact prefix_refl _
    | step _ ih => exact ih.trans (((hn _).2.2 j).2.1)
  obtain ⟨A, hprod, hlim⟩ := realize (a := fun k => (p k).a j)
    (fun k => ((hn k).2.2 j).1) hlen.id_le (fun k => ha k j)
  refine ⟨A, hprod D V hd, ?_⟩
  funext i
  rw [Bool.eq_iff_iff]
  simp only [answers, decide_eq_true_eq]
  have hh : ∀ᶠ n in U, n ∈ T.H i A ↔ predict p j i = true := by
    filter_upwards [hx, hb, hU.tail (cut i)] with n hx' hb' hi'
    obtain ⟨k, hkn, hnk⟩ := hb'
    have hik : i < k := hcut.lt_iff_lt.mp (lt_of_le_of_lt hi' hnk)
    have hi : i < ((p k).s j).length := hik.trans_le (hslen.id_le k)
    have hi₀ : i < ((p (i+1)).s j).length := hslen.id_le (i+1)
    have he := ((hn k).2.2 j).2.2.2.2 A (hlim (k+1)) i hi n hnk
    have he' := (hr k j).2.2 i hi n hkn hx'
    rw [he, he', predict, getD_eq_getElem?_getD, getElem?_eq_getElem hi₀,
      Option.getD_some, (hs (show i + 1 ≤ k from hik)).getElem hi₀]
  exact (eventually_congr hh).trans eventually_const

end Idempotent_Ultrafilters.Rows
