module

public import Idempotent_Ultrafilters.MassWindow
public import Idempotent_Ultrafilters.MassReturn

/-! # Positive returns from windows of asymptotically full mass -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Filter

variable {M : Set V} {d : Space M} {s : V}

/-- The part of a stream satisfying a simultaneous reading is itself a stream. -/
theorem Reads.part {Q : ℕ → V → Prop} {T : Set d.P → Prop}
    (q : d.Reads Q T) (hs : d.Event s) :
    ∃ t, d.Event t ∧ ∀ i, readAt t i = ZFSet.sep (Q i) (readAt s i) := by
  obtain ⟨t,ht,et,_⟩ := (Reads.atom hs).conj q
  refine ⟨t,ht,fun i => ?_⟩
  ext x
  rw [et,ZFSet.mem_sep]
  exact and_iff_right_of_imp (fun e => d.alg.sub _ (hs.2.2.1 i) e.1)

private theorem positive_piece {ι : Type*} [Finite ι] {t : ι → V} {Y : ℕ → V} {ε : ℝ}
    (he : 0 < ε) (hs : d.Event s) (big : 3 * ε < volume d.w s)
    (my : ∀ i, Y i ∈ M) (full : ∀ᶠ i in atTop, 1 - ε < d.w (Y i))
    (ht : ∀ b, d.Event (t b))
    (cover : ∀ i x, x ∈ readAt s i → x ∈ Y i → ∃ b, x ∈ readAt (t b) i) :
    ∃ b, 0 < volume d.w (t b) := by
  by_contra! no
  obtain ⟨δ,hd,est⟩ := small_cover (M := M) (X := d.X) (ι := ι) he
  have low (b : ι) : ∀ᶠ i in atTop, d.w (readAt (t b) i) < δ :=
    ((ht b).2.tendsto d.model d.alg d.charge).eventually (gt_mem_nhds ((no b).trans_lt hd))
  have large : ∀ᶠ i in atTop, 3 * ε < d.w (readAt s i) :=
    (hs.2.tendsto d.model d.alg d.charge).eventually (lt_mem_nhds big)
  obtain ⟨i,hi,yi,li⟩ := (large.and (full.and (eventually_all.mpr low))).exists
  have ms := hs.2.at_mem d.model d.alg i
  have tiny : d.w (readAt s i ∩ Y i) < ε :=
    est d.model d.w d.charge _ (fun b => readAt (t b) i) (internal_inter d.model ms (my i))
      (fun b => (ht b).2.at_mem d.model d.alg i)
      (fun x e => cover i x (ZFSet.mem_inter.mp e).1 (ZFSet.mem_inter.mp e).2) li
  have bd := (d.charge.bounded _ (Reflection.union_mem d.model ms (my i))).2
  linarith [d.charge.inclusion_exclusion d.model ms (my i)]

theorem Atlas.returns_of_exhausts {L : d.Atlas} {u : d.Shift} {X : Set ℕ}
    (cover : ∀ F : Finset V, (∀ a ∈ F, a ∈ L.labels) → ∀ k : ℕ,
      ∃ R : ℕ → ℕ → V, Exhausts d.w R ∧ (∀ n i, R n i ∈ M) ∧
        (∀ n i x, x ∈ R n i → ∃ m ≤ n, k ≤ m ∧ m ∈ X ∧ ∀ a ∈ F, L.Match u a m i x)) :
    L.Returns u X := by
  intro F hf k s hs pos
  obtain ⟨R,ex,mr,er⟩ := cover F hf k
  have he : 0 < volume d.w s / 4 := by positivity
  obtain ⟨n,hn⟩ := ex _ he
  let I := {m : Fin (n+1) // k ≤ m.val ∧ m.val ∈ X}
  have pieces (b : I) := (Reads.finite F (R := fun a => L.Match u a b.val.val)
    (T := fun a H => L.Correct H a b.val.val ∧ L.Correct (u.iso '' H) a b.val.val)
    (fun a ha => L.match_reads u (hf a ha) b.val.val)).part hs
  choose t ht et using pieces
  have cov (i : ℕ) (x : V) (hx : x ∈ readAt s i) (hy : x ∈ R n i) :
      ∃ b : I, x ∈ readAt (t b) i := by
    obtain ⟨m,mn,km,mx,e⟩ := er n i x hy
    refine ⟨⟨⟨m,Nat.lt_succ_of_le mn⟩,km,mx⟩,?_⟩
    rw [et,ZFSet.mem_sep]
    exact ⟨hx,e⟩
  obtain ⟨b,hb⟩ := positive_piece he hs (by linarith) (mr n) hn ht cov
  have half := half_pos hb
  refine ⟨b.val.val,b.property.1,b.property.2,_,half,?_⟩
  filter_upwards [((ht b).2.tendsto d.model d.alg d.charge).eventually
    (lt_mem_nhds (half_lt_self hb))] with i hi
  rw [← et b i]
  exact hi.le

end Idempotent_Ultrafilters.Universe.Mass.Space
