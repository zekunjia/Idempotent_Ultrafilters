module

public import Idempotent_Ultrafilters.MassObserveDigits

/-!
# Reading columns from a listing complete modulo null events

A constant event need not occur verbatim in the listing. A row which
agrees with it modulo the event preorder gives the same answer along
every generic filter. The relation recognizing such rows is computed
in the ground model, before indexing in the outer model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

namespace Complete

def Copies (d : System N W v R) (j i : V) (k : ℕ) := ∀ n,
  let x := row N (coords N d.H) j n
  let y := row N (coords N d.H) i k
  d.stage.site.refines x y ∧ d.stage.site.refines y x

variable {d : System N W v R} {s : ℕ → Member d.B}
  {T : Law.Tests} {X : Set ℕ} {z : Law.Sample}

theorem copies_iff (j i : Member d.B) (k : ℕ) :
    Copies d j.val i.val k ↔ ∀ n,
      let x := row N (coords N d.H) j.val n
      let y := row N (coords N d.H) i.val k
      Below d.w x y ∧ Below d.w y x := by
  apply forall_congr'
  intro n
  have a := (Visible.row d j n).event.2
  have b := (Visible.row d i k).event.2
  exact and_congr (below_iff d.model d.stage.alg d.stage.charge a b).symm
    (below_iff d.model d.stage.alg d.stage.charge b a).symm

theorem copies_exists (q : d.Complete s) (i k : ℕ) :
    ∃ j, Copies d (s j).val (s i).val k := by
  have e := (Visible.row d (s i) k).event
  obtain ⟨a,ma,h⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem
    d.charge d.full _ (constant_mem d.model e.1) (fun _ => e)
  obtain ⟨j,r⟩ := q ⟨a,ma⟩
  refine ⟨j,(copies_iff (s j) (s i) k).mpr fun n => ?_⟩
  have t := (r n).symm
  rw [h n] at t
  exact t

theorem copies_relation (d : System N W v R) (k : ℕ) :
    ∃ B ∈ N, ∀ j i : Member d.B,
      ZFSet.pair j.val i.val ∈ B ↔ Copies d j.val i.val k := by
  have t : Definable N fun u : Env 2 => Copies d (u 0) (u 1) k := by
    apply allNat d.model
    have p := Term.param (n := 3) (coords_mem d.model d.universe_mem)
    have x := row_term d.model p (first N 1).weaken ((first N 2).num d.model)
    have y := row_term d.model p (Term.var N (1 : Fin 2)).weaken (m := fun _ => k)
      (Term.param (nat_mem_model d.model k))
    exact (d.stage.site.test x y).and (d.stage.site.test y x)
  obtain ⟨B,mB,e⟩ := relation_set d.model d.labels_mem d.labels_mem
    (R := fun j i => Copies d j i k) t
  refine ⟨B,mB,fun j i => ?_⟩
  rw [e]
  constructor
  · rintro ⟨a,_,b,_,p,r⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
    exact p
  exact fun p => ⟨_,j.property,_,i.property,p,rfl⟩

theorem copies_answer (a : d.Single s numbers.toEmbedding T X z)
    {j i k : ℕ} (e : Copies d (s j).val (s i).val k) : z.2 j = true ↔ T i z k = true := by
  obtain ⟨⟨Y,_,inf,h⟩,_,_,hit,_⟩ := a
  obtain ⟨b,p⟩ := h j
  obtain ⟨n,hn,ny⟩ := Diagonal.high inf b
  rw [← p n ny hn,hit,hit]
  have x := (Visible.row d (s j) n).event
  have y := (Visible.row d (s i) k).event
  obtain ⟨l,r⟩ := (copies_iff (s j) (s i) k).mp e n
  exact ⟨fun a => a.mono x y l,fun a => a.mono y x r⟩

theorem column (q : d.Complete s) (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (a : d.Single s numbers.toEmbedding T X z)
    (mz : Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W) (k : ℕ) :
    {i | T i z k = true} ∈ reals W := by
  obtain ⟨B,mB,e⟩ := copies_relation d k
  have eq : {i | T i z k = true} =
      {i | ∃ j, z.2 j = true ∧ ZFSet.pair (s j).val (s i).val ∈ B} := by
    ext i
    constructor
    · intro t
      obtain ⟨j,c⟩ := q.copies_exists i k
      exact ⟨j,(copies_answer a c).mpr t,(e _ _).mpr c⟩
    rintro ⟨j,b,c⟩
    exact (copies_answer a ((e _ _).mp c)).mp b
  rw [eq]
  have out : {j | z.2 j = true} ∈ reals W := (Dyadic.sample_parts h mz).2
  apply (realAbstraction h (fun _ : Env 0 => fun i =>
    ∃ j, z.2 j = true ∧ ZFSet.pair (s j).val (s i).val ∈ B) _).closed Fin.elim0
      (fun i => Fin.elim0 i)
  apply exNat h
  have j := (first W 1).num h
  have i := ((first W 0).num h).lift
  exact (FilterTest.digit j (A := fun _ => {j | z.2 j = true}) (Term.param out)).and
    ((Term.param (inc mB)).relation (Diagonal.term h ms j) (Diagonal.term h ms i) h)

end Complete

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
