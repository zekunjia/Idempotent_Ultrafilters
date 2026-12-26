module

public import Idempotent_Ultrafilters.CollapsePerm
public import Idempotent_Ultrafilters.UniverseEncoding

/-!
# A binary real from a single collapse row

For the n-th bit scan the positions indexed by the pairing polynomial
at (n,j), in increasing order of j. Ignore all values except the first
zero or one. The definition by visible entries makes sense even when
the evaluating set of conditions is not generic.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName
open Block (entry)

variable {M : Set V} {K X y : V} {G : Set (P K)}

namespace Coin

def Seen (X : V) (G : Set (P K)) (i : ℕ) (y : V) :=
  ∃ p ∈ G, entry X i y ∈ (decode K p).val

def Bit (X : V) (G : Set (P K)) (n j : ℕ) (u : Bool) :=
  Seen X G (Bases.cell n j) (nat u.toNat)

def FirstBit (X : V) (G : Set (P K)) (n : ℕ) (u : Bool) :=
  ∃ j : ℕ, Bit X G n j u ∧ ∀ k < j, ∀ v : Bool, ¬ Bit X G n k v

theorem add_entry (p : Condition K) (hx : X ∈ K) (hy : y ∈ X) (i : ℕ)
    (hn : ∀ t, entry X i t ∉ p.val) :
    ∃ q ≤ p, entry X i y ∈ q.val := by
  let z := entry X i y
  have hf : Functional (insert z p.val) := by
    intro a t u et eu
    rw [ZFSet.mem_insert_iff] at et eu
    rcases et with e|e
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact (ZFSet.pair_inj.mp (eu.resolve_right (hn u))).2.symm
    · rcases eu with g|g
      · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp g
        exact (hn t e).elim
      · exact p.graph e g
  have hr : ∀ t ∈ insert z p.val, Row K t := by
    intro t ht
    rcases ZFSet.mem_insert_iff.mp ht with rfl|ht'
    · exact ⟨X,hx,_,nat_mem_omega i,y,hy,rfl⟩
    · exact p.row _ ht'
  exact ⟨⟨_,FiniteV.insert p.fin z,hf,hr⟩,fun _ h => ZFSet.mem_insert_of_mem _ h,
    ZFSet.mem_insert _ _⟩

theorem hit_definable (h : TransitiveZF M) (hk : K ∈ M)
    (hg : (site h hk).GroundGeneric G) {Q : V → Prop}
    (hd : Definable M (fun v : Env 1 => Q (v 0)))
    (he : ∀ p : Condition K, ∃ q ≤ p, Q q.val) : ∃ p ∈ G, Q (decode K p).val := by
  obtain ⟨B,hb,eb⟩ := hd.separate h (site h hk).inside
  have dense : Dense {p | (site h hk).code p ∈ B} := by
    intro p
    obtain ⟨q,hq,hq'⟩ := he (decode K p)
    refine ⟨(decode K).symm q,(eb _).mpr ⟨(site h hk).point _,?_⟩,?_⟩
    · change Q (decode K ((decode K).symm q)).val
      rwa [Equiv.apply_symm_apply]
    · change decode K ((decode K).symm q) ≤ decode K p
      rwa [Equiv.apply_symm_apply]
  obtain ⟨p,hp,e⟩ := hg.2 _ hb dense
  exact ⟨p,hp,((eb _).mp e).2⟩

theorem value_in {i : ℕ} (p : Condition K) (he : entry X i y ∈ p.val) : y ∈ X := by
  obtain ⟨Y,_,j,z,hz,eq⟩ := Block.item p he
  obtain ⟨rfl,rfl,rfl⟩ := Block.entry_inj.mp eq
  exact hz

theorem total (h : TransitiveZF M) (hk : K ∈ M) (hx : X ∈ K) (hy : y ∈ X)
    (hg : (site h hk).GroundGeneric G) (i : ℕ) :
    ∃ p ∈ G, ∃ z ∈ X, entry X i z ∈ (decode K p).val := by
  have hm := h.transitive hk hx
  apply hit_definable h hk hg (Q := fun c => ∃ z ∈ X, entry X i z ∈ c)
  · apply Tower.bex h (Term.param hm)
    have n : Number M (fun _ : Env 2 => i) := Term.param (nat_mem_model h i)
    exact (Block.entry_term h (Term.param hm) n (first M 1)).mem (first M 0).weaken
  · intro p
    by_cases e : ∃ z, entry X i z ∈ p.val
    · obtain ⟨z,hz⟩ := e
      exact ⟨p,le_rfl,z,value_in p hz,hz⟩
    obtain ⟨q,hq,hz⟩ := add_entry p hx hy i (fun z hz => e ⟨z,hz⟩)
    exact ⟨q,hq,y,hy,hz⟩

theorem occurs (h : TransitiveZF M) (hk : K ∈ M) (hx : X ∈ K) (hy : y ∈ X)
    (hg : (site h hk).GroundGeneric G) (n : ℕ) :
    ∃ j, Seen X G (Bases.cell n j) y := by
  have hm := h.transitive hk hx
  have test : Definable M (fun v : Env 1 =>
      ∃ j, entry X (Bases.cell n j) y ∈ v 0) := by
    apply exNat h
    have x : Number M (fun _ : Env 2 => n) := Term.param (nat_mem_model h n)
    have j := (first M 1).num h
    exact (Block.entry_term h (Term.param hm) (numbered h x j)
      (Term.param (h.transitive hm hy))).mem (first M 0).weaken
  have den (p : Condition K) : ∃ q ≤ p, ∃ j, entry X (Bases.cell n j) y ∈ q.val := by
    obtain ⟨b,hb⟩ := Block.bound p
    have hle : b ≤ Bases.cell n b :=
      (Nat.le_add_left b n).trans ((Nat.le_mul_self _).trans (Nat.le_add_right _ _))
    obtain ⟨q,hq,e⟩ := add_entry p hx hy (Bases.cell n b)
      (fun t ht => hle.not_gt (hb _ _ t ht))
    exact ⟨q,hq,b,e⟩
  obtain ⟨p,hp,j,he⟩ := hit_definable h hk hg
    (Q := fun c => ∃ j, entry X (Bases.cell n j) y ∈ c) test den
  exact ⟨j,p,hp,he⟩

theorem single (hg : IsFilter G) {i : ℕ} {z : V}
    (hy : Seen X G i y) (hz : Seen X G i z) : y = z := by
  obtain ⟨p,hp,he⟩ := hy
  obtain ⟨q,hq,hd⟩ := hz
  obtain ⟨r,_,rp,rq⟩ := hg.common hp hq
  exact (decode K r).graph (rp he) (rq hd)

theorem dichotomy (h : TransitiveZF M) (hk : K ∈ M) (hx : X ∈ K)
    (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (hg : (site h hk).GroundGeneric G) (n : ℕ) :
    FirstBit X G n false ↔ ¬ FirstBit X G n true := by
  classical
  constructor
  · rintro ⟨i,hi,ei⟩ ⟨j,hj,ej⟩
    rcases lt_trichotomy i j with e|rfl|e
    · exact ej i e false hi
    · have eq : 0 = (1 : ℕ) := nat_inj (single hg.1 hi hj)
      exact Nat.zero_ne_one eq
    · exact ei j e true hj
  · intro hn
    have both (v : Bool) : ∃ j, Bit X G n j v := by
      cases v
      · exact occurs h hk hx h0 hg n
      · exact occurs h hk hx h1 hg n
    have ex : ∃ j, ∃ v, Bit X G n j v := by
      obtain ⟨j,hj⟩ := both false
      exact ⟨j,false,hj⟩
    obtain ⟨v,hv⟩ := Nat.find_spec ex
    have first (k) (hk : k < Nat.find ex) (w : Bool) (he : Bit X G n k w) : False :=
      Nat.find_min ex hk ⟨w,he⟩
    cases v
    · exact ⟨_,hv,first⟩
    · exact (hn ⟨_,hv,first⟩).elim

end Coin

def coin (X : V) (G : Set (P K)) : Set ℕ := {n | Coin.FirstBit X G n true}

theorem coin_flip (h : TransitiveZF M) (hk : K ∈ M) {X : V} (hx : X ∈ K)
    (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) {G : Set (P K)} (hg : (site h hk).GroundGeneric G)
    (b : ℕ) (f : P K ≃o P K)
    (hf : ∀ q : P K, ∀ i : ℕ, b ≤ i → ∀ u : Bool,
      ZFSet.pair (ZFSet.pair X (nat i)) (nat u.toNat) ∈ (decode K (f q)).val ↔
      ZFSet.pair (ZFSet.pair X (nat i)) (nat (!u).toNat) ∈ (decode K q).val) :
    ∀ n : ℕ, b ≤ n → (n ∈ coin X (f '' G) ↔ n ∉ coin X G) := by
  intro n hn
  have toggle (k : ℕ) (u : Bool) :
      Coin.Bit X (f '' G) n k u ↔ Coin.Bit X G n k (!u) := by
    have hle : b ≤ Bases.cell n k := hn.trans (Nat.le_add_left _ _)
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,e⟩
      exact ⟨q,hq,(hf q _ hle u).mp e⟩
    · rintro ⟨q,hq,e⟩
      exact ⟨f q,Set.mem_image_of_mem f hq,(hf q _ hle u).mpr e⟩
  change Coin.FirstBit X (f '' G) n true ↔ ¬ Coin.FirstBit X G n true
  rw [← Coin.dichotomy h hk hx h0 h1 hg n]
  apply exists_congr
  intro j
  apply and_congr (toggle j true)
  constructor
  · intro h' k hk u hu
    exact h' k hk (!u) ((toggle k _).mpr (by simpa using hu))
  · intro h' k hk u hu
    exact h' k hk (!u) ((toggle k _).mp hu)

end Idempotent_Ultrafilters.Universe.Collapse
