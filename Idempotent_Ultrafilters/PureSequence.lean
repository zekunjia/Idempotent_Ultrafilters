module

public import Idempotent_Ultrafilters.PureSelectors
public import Idempotent_Ultrafilters.PureSite

/-!
# Countable fusion of requirements on almost subsets

Each requirement concerns all internal infinite sets almost contained
in a given reservoir. A diagonal pseudointersection therefore suffices
to meet the entire coded sequence. Adding back a prescribed finite stem
does not disturb these requirements.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

variable {M : Set V} {w : Mixed.Family} {k : ℕ}

def Sweeps (M : Set V) (w : Mixed.Family) (D : V) (A : Set ℕ) : Prop :=
  ∀ X ∈ reals M, X.Infinite → (X \ A).Finite →
    ∃ p ∈ through M w X, Mathias.code p.val ∈ D

theorem hit_def (h : TransitiveZF M) (hw : family w ∈ M)
    {d : Env k → V} {x : Env k → Set ℕ} (hd : Term M d) (hx : RealTerm M x) :
    Definable M fun v => ∃ p ∈ through M w (x v), Mathias.code p.val ∈ d v := by
  have test : Definable M fun v => ∃ s ∈ reals M, ∃ B ∈ reals M,
      Mathias.Valid s B ∧ B ∈ w ∧ s ⊆ x v ∧ x v ⊆ s ∪ B ∧
        ZFSet.pair (real s) (real B) ∈ d v := by
    apply exReal h
    apply exReal h
    have s := ((first M k).toReal h).weaken
    have b := (first M (k+1)).toReal h
    have a := hx.weaken.weaken
    apply (Mathias.valid_def h s b).and
    apply ((b.mem (Term.param hw)).congr fun _ _ => mem_family).and
    exact (subsetReal h s a).and ((subsetReal h a (Ramp.join h s b)).and
      (hd.weaken.weaken.relation s b h))
  apply test.congr
  intro v _
  constructor
  · rintro ⟨s,_,B,hB,⟨fin,inf,lt⟩,hb,e,f,hd'⟩
    exact ⟨⟨⟨s,fin,B,hB,inf,lt⟩,hb⟩,⟨e,f⟩,hd'⟩
  · rintro ⟨p,hp,hd'⟩
    exact ⟨_,Two.finite_real h p.val.fin,_,p.val.mem,⟨p.val.fin,p.val.inf,p.val.lt⟩,
      p.property,hp.1,hp.2,hd'⟩

theorem sweeps_def (h : TransitiveZF M) (hw : family w ∈ M)
    {d : Env k → V} {a : Env k → Set ℕ} (hd : Term M d) (ha : RealTerm M a) :
    Definable M fun v => Sweeps M w (d v) (a v) := by
  unfold Sweeps
  apply FilterTest.forallReal h
  have x := (first M k).toReal h
  exact (infinite_def h x).imp ((almost_def h x ha.weaken).imp (hit_def h hw hd.weaken x))

theorem Sweeps.restrict {D : V} {A B : Set ℕ} (ha : Sweeps M w D A) (hb : (B \ A).Finite) :
    Sweeps M w D B := by
  intro X hx hi hf
  apply ha X hx hi
  apply (hf.union hb).subset
  rintro i ⟨e,f⟩
  by_cases hi' : i ∈ B
  · exact Or.inr ⟨hi',f⟩
  · exact Or.inl ⟨e,hi'⟩

theorem select_sequence (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) {P : ℕ → Set ℕ → Prop} (hp : NumberTest M P)
    (he : ∀ n, ∃ B ∈ w, P n B) :
    ∃ A ∈ w, ∀ n, ∃ B ∈ w, P n B ∧ (A \ B).Finite := by
  obtain ⟨A,ha,ht⟩ := select_stems h hc hw hs (NumberTest.stem h hp)
    (fun s _ => number_exists hs.1 he s)
  refine ⟨A,ha,fun n => ?_⟩
  obtain ⟨i,hi,hn⟩ := unbounded h hs.1 ha n
  obtain ⟨B,hb,e,tail⟩ := ht i hi {n} (singleton_subset_iff.mpr hn)
  exact ⟨B,hb,e n rfl,(finite_Iic i).subset fun j hj =>
    le_of_not_gt fun lt => hj.2 (tail j hj.1 lt)⟩

variable {d : ℕ → V}

theorem sweep_sequence (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) (hd : omegaGraph d ∈ M)
    (he : ∀ n, ∃ A ∈ w, Sweeps M w (d n) A) :
    ∃ A ∈ w, ∀ n, Sweeps M w (d n) A := by
  have hp : NumberTest M (fun i B => Sweeps M w (d i) B) :=
    fun hi hb => sweeps_def h hw (Diagonal.term h hd hi) hb
  obtain ⟨A,ha,ht⟩ := select_sequence h hc hw hs hp he
  refine ⟨A,ha,fun n => ?_⟩
  obtain ⟨_,_,e,hf⟩ := ht n
  exact e.restrict hf

theorem sweep_through (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) (hd : omegaGraph d ∈ M)
    (he : ∀ n, ∃ A ∈ w, Sweeps M w (d n) A) (q : Cond M w) :
    ∃ A ∈ w, q ∈ through M w A ∧ ∀ n, Sweeps M w (d n) A := by
  obtain ⟨B,hb,ht⟩ := sweep_sequence h hc hw hs hd he
  have hq := hs.1.inter q.property hb
  have ha := union_real h (Two.finite_real h q.val.fin) (hs.1.subset hq)
  refine ⟨_,hs.1.upward hq ha subset_union_right,
    ⟨subset_union_left,union_subset_union_right q.val.s inter_subset_left⟩,fun n => ?_⟩
  exact (ht n).restrict (q.val.fin.subset fun _ e => e.1.resolve_right fun he' => e.2 he'.2)

end Idempotent_Ultrafilters.Universe.Pure
