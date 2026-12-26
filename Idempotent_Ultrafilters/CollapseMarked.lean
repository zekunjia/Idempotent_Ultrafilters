module

public import Idempotent_Ultrafilters.InaccessibleCut
public import Idempotent_Ultrafilters.RawGather

/-!
# Dense decisions marking the possible values of an enumeration

For a name and a natural argument, a condition either rules out every
value below the cut, or forces one and records that value in one of its
rows. The forcing name need not be forced to be a function. Functionality
is used only in the extension where the name is evaluated.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Mark

open ForcingName

variable {M : Set V} {K x y : V} {T : Type} [Preorder T] (S : Site M T) {k : ℕ}

def Output (x i y p : V) := S.memberAt p (S.standard (ZFSet.pair i y)) x

def Marked (K x i p : V) :=
  (∃ y ∈ K, Output S x i y p ∧ ∃ X ∈ K, ∃ j ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair X j) y ∈ p) ∨
  ∀ q ∈ S.carrier, S.refines q p → ∀ y ∈ K, ¬ Output S x i y q

theorem output_def (h : TransitiveZF M) (hx : x ∈ M) {i y p : Env k → V}
    (hi : Term M i) (hy : Term M y) (hp : Term M p) :
    Definable M fun v => Output S x (i v) (y v) (p v) :=
  S.memberAt_def h hp (S.standard_term h (hi.pair hy h)) (Term.param hx)

theorem marked_def (h : TransitiveZF M) (hk : K ∈ M) (hx : x ∈ M)
    {i p : Env k → V} (hi : Term M i) (hp : Term M p) :
    Definable M fun v => Marked S K x (i v) (p v) := by
  unfold Marked
  apply Definable.or
  · apply Tower.bex h (Term.param hk)
    have y := first M k
    refine (output_def S h hx hi.weaken y hp.weaken).and ?_
    apply Tower.bex h (Term.param hk)
    apply Tower.bex h (Term.param h.infinity)
    have key := (first M (k+1)).weaken.pair (first M (k+2)) h
    exact hp.weaken.weaken.weaken.relation key y.weaken.weaken h
  · apply Tower.ball h (Term.param S.inside)
    have q := first M k
    refine (S.test q hp.weaken).imp ?_
    apply Tower.ball h (Term.param hk)
    exact (output_def S h hx hi.weaken.weaken (first M (k+1)) q.weaken).neg

theorem build (h : TransitiveZF M) (hk : K ∈ M) (hx : x ∈ M) :
    ∃ R ∈ M, ∀ n : ℕ, ∀ p : T,
      ZFSet.pair (nat n) (S.code p) ∈ R ↔ Marked S K x (nat n) (S.code p) := by
  obtain ⟨R,hr,he⟩ := relation_set h h.infinity S.inside (R := Marked S K x)
    (marked_def S h hk hx (first M 1) (first M 0).weaken)
  refine ⟨R,hr,fun n p => ?_⟩
  rw [he]
  constructor
  · rintro ⟨i,_,q,_,hm,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact hm
  · exact fun hm => ⟨_,nat_mem_omega n,_,S.point p,hm,rfl⟩

theorem output_mono (h : TransitiveZF M) (hx : x ∈ M) {n : ℕ} (hy : y ∈ M)
    {p q : T} (he : q ≤ p) (hp : Output S x (nat n) y (S.code p)) :
    Output S x (nat n) y (S.code q) := by
  have hm := S.standard_mem h (ordered_mem h (nat_mem_model h n) hy)
  exact (S.member_iff h hm hx q).mpr
    (Assertion.stronger _ he ((S.member_iff h hm hx p).mp hp))

theorem output_value (h : TransitiveZF M) {G : Set T} (hg : S.GroundGeneric G)
    (hx : x ∈ M) (n : ℕ) (hy : y ∈ M) :
    ZFSet.pair (nat n) y ∈ S.value G x ↔ ∃ p ∈ G, Output S x (nat n) y (S.code p) := by
  have hm := S.standard_mem h (ordered_mem h (nat_mem_model h n) hy)
  have ht := S.atomic_mem_truth hg.1 (S.meets h hg) hm hx
  rw [S.standard_value hg.1.inhabited] at ht
  exact ht.trans (exists_congr fun p => and_congr_right fun _ =>
    (S.member_iff h hm hx p).symm)

/-- The marker stores every value actually taken by a functional
interpretation at the given argument. -/
theorem records (h : TransitiveZF M) (hk : K ∈ M) {G : Set T} (hg : S.GroundGeneric G)
    (hx : x ∈ M) (hf : Functional (S.value G x)) (n : ℕ) (hy : y ∈ K)
    (he : ZFSet.pair (nat n) y ∈ S.value G x) {p : T} (hp : p ∈ G)
    (hd : Marked S K x (nat n) (S.code p)) :
    ∃ X ∈ K, ∃ i ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair X i) y ∈ S.code p := by
  rcases hd with ⟨z,hz,hz',hm⟩|hn
  · have hz'' := (output_value S h hg hx n (h.transitive hk hz)).mpr ⟨p,hp,hz'⟩
    rwa [hf he hz'']
  · obtain ⟨r,hr,hr'⟩ := (output_value S h hg hx n (h.transitive hk hy)).mp he
    obtain ⟨q,_,hqp,hqr⟩ := hg.1.common hp hr
    exact (hn _ (S.point q) ((S.law _ _).mpr hqp) y hy
      (output_mono S h hx (h.transitive hk hy) hqr hr')).elim

end Idempotent_Ultrafilters.Universe.Collapse.Mark
