module

public import Idempotent_Ultrafilters.RawQuotientHit
public import Idempotent_Ultrafilters.CompareSupport

/-!
# Overlap of two independently interpreted reals

If the possible digits cannot be made almost disjoint below a pair
of conditions, every product generic through the pair reads two reals
with arbitrarily large common digits.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P) {u v : V}

private def SharedDigit (u v : V) (k : ℕ) (z : V) :=
  ∃ a ∈ S.carrier, ∃ b ∈ S.carrier, ZFSet.pair a b = z ∧ ∃ i : ℕ, k < i ∧
    S.memberAt a (S.standard (nat i)) u ∧ S.memberAt b (S.standard (nat i)) v

private theorem shared_digit_def (h : TransitiveZF M) (hu : u ∈ M) (hv : v ∈ M) (k : ℕ) :
    Definable M (fun w : Env 1 => S.SharedDigit u v k (w 0)) := by
  unfold SharedDigit
  apply Tower.bex h (Term.param S.inside)
  apply Tower.bex h (Term.param S.inside)
  have a := (first M 1).weaken
  have b := first M 2
  apply ((a.pair b h).eq (first M 0).weaken.weaken).and
  apply exNat h
  have i := (first M 3).num h
  have t := S.standard_term h i
  apply (((Term.param (nat_mem_model h k)).mem i).congr fun _ _ => nat_mem).and
  exact (S.memberAt_def h a.weaken t (Term.param hu)).and
    (S.memberAt_def h b.weaken t (Term.param hv))

private theorem digit_in_value (h : TransitiveZF M) (hu : u ∈ M)
    {F : Set P} (hf : S.GroundGeneric F) {X : Set ℕ} (hx : S.value F u = real X)
    {p : P} (hp : p ∈ F) {i : ℕ} (hi : S.memberAt (S.code p) (S.standard (nat i)) u) :
    i ∈ X := by
  have hn := S.standard_mem h (nat_mem_model h i)
  have e := S.atomic_mem_truth hf.1 (S.meets h hf) hn hu
  rw [S.standard_value hf.1.inhabited,hx,mem_real] at e
  exact e.mpr ⟨p,hp,(S.member_iff h hn hu p).mp hi⟩

theorem overlap (h : TransitiveZF M) (hu : u ∈ M) (hv : v ∈ M) {p q : P}
    (inter : ∀ a ≤ p, ∀ b ≤ q, (S.support u a ∩ S.support v b).Infinite)
    {G : Set (P × P)} (hg : (S.prod S h).GroundGeneric G) (hp : (p,q) ∈ G)
    {X Y : Set ℕ} (hx : S.value (Prod.fst '' G) u = real X)
    (hy : S.value (Prod.snd '' G) v = real Y) : (X ∩ Y).Infinite := by
  intro fin
  obtain ⟨k,hk⟩ := fin.bddAbove
  have refine_hit : ∀ c ∈ G, ∃ r ≤ c, S.SharedDigit u v k ((S.prod S h).code r) := by
    intro c hc
    obtain ⟨d,_,dc,dp⟩ := hg.1.common hc hp
    obtain ⟨i,⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩,ki⟩ := (inter d.1 dp.1 d.2 dp.2).exists_gt k
    exact ⟨(a,b),⟨ha.trans dc.1,hb.trans dc.2⟩,_,S.point a,_,S.point b,rfl,i,ki,ea,eb⟩
  obtain ⟨r,hr,a,_,b,_,ep,i,ki,ea,eb⟩ :=
    (S.prod S h).hit_of_refinable h hg (F := S.SharedDigit u v k)
      (S.shared_digit_def h hu hv k) refine_hit
  have eq : ZFSet.pair a b = ZFSet.pair (S.code r.1) (S.code r.2) := ep
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
  have ix := S.digit_in_value h hu (S.prod_fst_generic S h hg) hx
    (Set.mem_image_of_mem Prod.fst hr) ea
  have iy := S.digit_in_value h hv (S.prod_snd_ground S h hg) hy
    (Set.mem_image_of_mem Prod.snd hr) eb
  exact ki.not_ge (hk (show i ∈ X ∩ Y from ⟨ix,iy⟩))

end Idempotent_Ultrafilters.Universe.Site
