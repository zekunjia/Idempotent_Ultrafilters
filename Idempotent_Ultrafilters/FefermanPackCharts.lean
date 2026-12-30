module

public import Idempotent_Ultrafilters.FefermanPackMoves
public import Idempotent_Ultrafilters.FefermanPackAction
public import Idempotent_Ultrafilters.FefermanLabelAllowed

/-! # Internal definitions of the two address permutations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse
open scoped Classical

variable {M : Set V}

set_option synthInstance.maxSize 512

variable {m k n d l : ℕ} {c : V} {i j : Env m → ℕ}

theorem split_number (h : TransitiveZF M) (x : Number M i) :
    (Number M fun u => (i u).unpair.1) ∧ Number M fun u => (i u).unpair.2 := by
  have p := (Term.param (BinarySplit.standard_pairing h)).readAt x h
  have e : ∀ a, Nat.pairEquiv.symm a = a.unpair := fun _ => rfl
  constructor
  · simpa only [e,readAt_graph,BinarySplit.entry,leftPart_pair,num_nat] using (p.leftPart h).num h
  · simpa only [e,readAt_graph,BinarySplit.entry,rightPart_pair,num_nat] using (p.rightPart h).num h

theorem pair_number (h : TransitiveZF M) (x : Number M i) (y : Number M j) :
    Number M (fun u => Nat.pair (i u) (j u)) :=
  (BinarySplit.standard_pairing h).inverse h x y

private theorem literal (h : TransitiveZF M) (a : ℕ) :
    Number M (fun _ : Env m => a) := Term.param (nat_mem_model h a)

private theorem equal (h : TransitiveZF M) (x : Number M i) (a : ℕ) :
    Definable M (fun u => i u = a) :=
  (x.eq (literal h a)).congr fun _ _ => nat_inj.eq_iff

private theorem branch {p : Env m → Prop} [DecidablePred p] (a : Definable M p)
    (x : Number M i) (y : Number M j) : Number M fun u => if p u then i u else j u := by
  apply Term.of_graph
  · intro u hu
    dsimp only
    split
    · exact x.closed _ hu
    · exact y.closed _ hu
  have t : Definable M fun u : Env (m+1) => p (drop u) := a.reindex Fin.succ
  apply ((t.and ((first M m).eq x.lift)).or
    (t.neg.and ((first M m).eq y.lift))).congr
  intro u _
  change _ ↔ u 0 = nat (if p (drop u) then i (drop u) else j (drop u))
  by_cases e : p (drop u) <;> simp [e]

private theorem target_def (h : TransitiveZF M) (mc : c ∈ M)
    (x : Number M i) (y : Number M j) :
    Definable M (fun u => target c k n d l (i u) (j u)) := by
  have z := (split_number h y).1
  have p := (x.unordered (Term.param h.infinity) h).mem (Term.param mc)
  have q := (equal h x k).and ((z.mem (literal h n)).congr fun _ _ => nat_mem)
  exact ((x.mem (literal h d)).congr fun _ _ => nat_mem).and
    ((Diagonal.le (literal h l) y).and (p.or q).neg)

theorem fetch_chart (h : TransitiveZF M) : Chart M (fetch k n d l) := by
  intro r i j x y
  obtain ⟨a,b⟩ := split_number h y
  have s := (equal h x d).and (Diagonal.le (literal h l) y)
  have t := (equal h x k).and ((equal h a n).and (Diagonal.le (literal h l) b))
  simp only [fetch,apply_ite Prod.fst,apply_ite Prod.snd]
  exact ⟨branch s (literal h k) (branch t (literal h d) x),
    branch s (pair_number h (literal h n) y) (branch t b y)⟩

theorem place_chart (h : TransitiveZF M) (mc : c ∈ M) : Chart M (place c k n d l) := by
  intro r i j x y
  obtain ⟨a,b⟩ := split_number h y
  have s := (equal h x d).and (target_def (k := k) (n := n) (d := d) (l := l) h mc a b)
  have t := target_def (k := k) (n := n) (d := d) (l := l) h mc x y
  simp only [place,apply_ite Prod.fst,apply_ite Prod.snd]
  exact ⟨branch s a (branch t (literal h d) x),
    branch s b (branch t (pair_number h x y) y)⟩

end Idempotent_Ultrafilters.Universe.Feferman.Pack
