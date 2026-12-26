module

public import Idempotent_Ultrafilters.InternalIdealFields

/-! # First-order witnesses for arbitrary finite ordered unions

Each entry in a witness is a pair of an initial index and the code
of an ordered union. A nonterminal entry refers to a later index with
a strictly smaller code. Thus the witness cannot introduce any
additional infinite or circular derivations.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Words

variable {M : Set V} {i j k m n : ℕ} {w : ℕ → ℕ → ℕ}

def Derivation (w : ℕ → ℕ → ℕ) (D : V) :=
  ∀ i t : ℕ, ZFSet.pair (nat i) (nat t) ∈ D → ∃ j, i < j ∧
    (t = w i j ∨ ∃ k b, j < k ∧ ZFSet.pair (nat k) (nat b) ∈ D ∧ t = w i j + b)

def Packet (M : Set V) (w : ℕ → ℕ → ℕ) (i t : ℕ) :=
  ∃ D ∈ M, ZFSet.pair (nat i) (nat t) ∈ D ∧ Derivation w D

theorem Packet.start (h : TransitiveZF M) (ij : i < j) :
    Packet M w i (w i j) := by
  have m := ordered_mem h (nat_mem_model h i) (nat_mem_model h (w i j))
  refine ⟨_,insert_mem h m h.empty,ZFSet.mem_insert _ _,fun a b he => ?_⟩
  simp only [ZFSet.mem_insert_iff,ZFSet.notMem_empty,or_false,ZFSet.pair_inj,
    nat_inj.eq_iff] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨_,ij,Or.inl rfl⟩

theorem Packet.prepend (p : Packet M w k n) (h : TransitiveZF M)
    (ij : i < j) (jk : j < k) : Packet M w i (w i j + n) := by
  obtain ⟨D,md,e,r⟩ := p
  have m := ordered_mem h (nat_mem_model h i) (nat_mem_model h (w i j + n))
  refine ⟨_,insert_mem h m md,ZFSet.mem_insert _ _,fun a b he => ?_⟩
  rcases ZFSet.mem_insert_iff.mp he with he|he
  · obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.mp he
    obtain rfl := nat_inj h₁
    obtain rfl := nat_inj h₂
    exact ⟨_,ij,Or.inr ⟨_,_,jk,ZFSet.mem_insert_of_mem _ e,rfl⟩⟩
  obtain ⟨j',aj,d⟩ := r _ _ he
  refine ⟨j',aj,d.imp_right ?_⟩
  rintro ⟨k',b',e',f',g'⟩
  exact ⟨_,_,e',ZFSet.mem_insert_of_mem _ f',g'⟩

def Ordered (u : ℕ → ℕ → Word) : Prop :=
  ∀ i j k m, i < j → j < k → k < m → hi (u i j) < lo (u k m)

variable {u : ℕ → ℕ → Word}

def entries (u : ℕ → ℕ → Word) (i j : ℕ) := encode (u i j)

theorem Ordered.read (ord : Ordered u) (h : TransitiveZF M)
    {ls : List (ℕ × ℕ)} (ok : (i :: j :: indices ls).Pairwise (· < ·)) :
    lo (assemble u i j ls) = lo (u i j) ∧
      Packet M (entries u) i (encode (assemble u i j ls)) := by
  induction ls generalizing i j with
  | nil =>
    have ij := (List.pairwise_cons.mp ok).1 j (by simp)
    exact ⟨rfl,Packet.start h ij⟩
  | cons x ls ih =>
    obtain ⟨k,m⟩ := x
    obtain ⟨hh,ok'⟩ := List.pairwise_cons.mp ok
    obtain ⟨hj,ok''⟩ := List.pairwise_cons.mp ok'
    have ij := hh j (by simp)
    have jk := hj k (by simp [indices])
    have km := (List.pairwise_cons.mp ok'').1 m (by simp)
    obtain ⟨eq,p⟩ := ih ok''
    have sep := ord i j k m ij jk km
    rw [← eq] at sep
    rw [assemble,encode_glue sep]
    exact ⟨lo_glue sep,p.prepend h ij jk⟩

theorem Ordered.write (ord : Ordered u) (p : Packet M (entries u) i n) :
    ∃ j ls, (i :: j :: indices ls).Pairwise (· < ·) ∧
      lo (assemble u i j ls) = lo (u i j) ∧ encode (assemble u i j ls) = n := by
  obtain ⟨D,_,cell,der⟩ := p
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    obtain ⟨j,ij,d⟩ := der i n cell
    rcases d with e|⟨k,b,jk,mem,e⟩
    · exact ⟨j,[],by simp [indices,ij],rfl,e.symm⟩
    have pos : 0 < entries u i j := lt_of_le_of_lt (Nat.zero_le _) (lo_lt_encode _)
    obtain ⟨m,ls,ok,eq,en⟩ := ih b (by omega) mem
    have km := (List.pairwise_cons.mp ok).1 m (by simp)
    have sep := ord i j k m ij jk km
    rw [← eq] at sep
    refine ⟨j,(k,m) :: ls,?_,?_⟩
    · have extend {p q : ℕ} {l : List ℕ} (pq : p < q) (t : (q :: l).Pairwise (· < ·)) :
          (p :: q :: l).Pairwise (· < ·) := by
        apply List.pairwise_cons.mpr
        refine ⟨fun z hz => ?_,t⟩
        rcases List.mem_cons.mp hz with rfl|e'
        · exact pq
        exact lt_trans pq ((List.pairwise_cons.mp t).1 _ e')
      exact extend ij (extend jk ok)
    · rw [assemble,encode_glue sep,en]
      exact ⟨lo_glue sep,e.symm⟩

end Idempotent_Ultrafilters.Universe.Arrays
