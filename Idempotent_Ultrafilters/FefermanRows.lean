module

public import Idempotent_Ultrafilters.FefermanAvoid

/-!
# Individual Cohen reals without the set collecting them

This separates the finite-stage model from the symmetric construction
that retains the unordered set of all the rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open Collapse.Block (entry)

variable {M : Set V} {G : Set (P rows)} {h : TransitiveZF M}

private theorem together (hg : (cohen h).GroundGeneric G) (i j b : ℕ) :
    ∃ n ≥ b, n ∈ realAt i G ∧ n ∈ realAt j G := by
  let Q (z : V) := ∃ n ≥ b,
    entry (alphabet i) n ZFSet.omega ∈ z ∧ entry (alphabet j) n ZFSet.omega ∈ z
  have d : Definable M fun v : Env 1 => Q (v 0) := by
    apply exNat h
    have n := (first M 1).num h
    have e (k : ℕ) := (Block.entry_term h
      (Term.param (show alphabet k ∈ M from h.pairing _ (nat_mem_model h k) _ h.infinity))
      n (Term.param h.infinity)).mem (first M 0).weaken
    exact ((n.mem (Term.param (nat_mem_model h b))).neg.congr (fun _ _ => by simp)).and
      ((e i).and (e j))
  have dense (p : Condition rows) : ∃ q ≤ p, Q q.val := by
    obtain ⟨a,bound⟩ := Block.bound p
    let n := max a b
    have an : a ≤ n := le_max_left _ _
    have bn : b ≤ n := le_max_right _ _
    have row (k : ℕ) : alphabet k ∈ rows := ZFSet.mem_range.mpr ⟨k,rfl⟩
    have one (k : ℕ) : ZFSet.omega ∈ alphabet k := ZFSet.mem_pair.mpr (.inr rfl)
    have fresh (k : ℕ) (t : V) : entry (alphabet k) n t ∉ p.val :=
      fun e => an.not_gt (bound _ _ _ e)
    obtain ⟨q,qp,mq⟩ := Coin.add_entry p (row i) (one i) n (fresh i)
    by_cases eq : i = j
    · subst j
      exact ⟨q,qp,n,bn,mq,mq⟩
    let z := entry (alphabet i) n ZFSet.omega
    have sub : insert z p.val ⊆ q.val := fun _ m =>
      (ZFSet.mem_insert_iff.mp m).elim (fun e => e.symm ▸ mq) (fun e => qp e)
    let s : Condition rows := ⟨_,FiniteV.insert p.fin z,
      fun _ _ _ hy hz => q.graph (sub hy) (sub hz),fun _ m => q.row _ (sub m)⟩
    have bg (u : V) : entry (alphabet j) n u ∉ s.val := by
      intro m
      have same := (ZFSet.mem_insert_iff.mp m).resolve_right (fresh j u)
      exact eq (alphabet_inj (Block.entry_inj.mp same).1.symm)
    obtain ⟨r,rs,mr⟩ := Coin.add_entry s (row j) (one j) n bg
    exact ⟨r,fun _ m => rs (ZFSet.mem_insert_of_mem _ m),n,bn,rs (ZFSet.mem_insert _ _),mr⟩
  obtain ⟨p,hp,n,lo,x,y⟩ := Coin.hit_definable h (rows_mem h) hg (Q := Q) d dense
  exact ⟨n,lo,⟨p,hp,x⟩,⟨p,hp,y⟩⟩

theorem no_collection (hg : (cohen h).GroundGeneric G) :
    family (Set.range (fun i => realAt i G)) ∉ model h G := by
  intro m
  obtain ⟨i,b,J,_,eq,flip⟩ := unseen_tail hg m
  obtain ⟨j,e⟩ := eq.mpr ⟨i,rfl⟩
  obtain ⟨n,hb,p,q⟩ := together hg i j b
  exact (flip n hb).mp (e ▸ q) p

end Idempotent_Ultrafilters.Universe.Feferman
