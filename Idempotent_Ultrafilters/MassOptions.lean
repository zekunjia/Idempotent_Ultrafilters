module

public import Idempotent_Ultrafilters.MassIntersection
public import Idempotent_Ultrafilters.MassSiteCCC
public import Idempotent_Ultrafilters.SampleCardList
public import Idempotent_Ultrafilters.SampleBoard

/-! # Uniformly bounded options for an enumerated family of dense sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Sample.Card

variable {M W : Set V} {d : Space M} {N : SampleNames d.site}
  {D : Sample.Board N}

private theorem options_book (d : Space M) :
    ∃ A ∈ M, ∀ f, f ∈ A ↔ f ∈ M ∧
      f ⊆ ZFSet.prod ZFSet.omega d.site.carrier ∧
      (∀ i, readAt f i ∈ d.site.carrier) ∧
      ∀ x ∈ d.site.carrier, ∃ i, d.site.Overlap x (readAt f i) := by
  let h := d.model
  have mp : ZFSet.prod ZFSet.omega d.site.carrier ∈ M :=
    ((Term.param (n := 0) h.infinity).product (Term.param d.site.inside) h).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨U,hu,eu⟩ := h.power _ mp
  have mt := Term.param (n := 1) h.empty
  obtain ⟨A,ma,ea⟩ := (offered_def h d.site (mt.pair (mt.pair (first M 0) h) h)).separate h hu
  refine ⟨A,ma,fun f => ?_⟩
  simp only [ea,eu,Offered,option,graph,rightPart_pair,and_assoc]

private theorem options_sequence (hc : InternalChoice M) (hw : TransitiveZF W)
    (cw : DependentChoice W) (sub : M ⊆ W) (ix : D.Indexed W) :
    ∃ A ∈ M, ∃ f : ℕ → V, omegaGraph f ∈ W ∧ (∀ i, f i ∈ A) ∧
    ∃ p : ℕ → ℕ → d.P, (∀ i j, d.site.code (p i j) = readAt (f i) j) ∧
      (∀ i j, d.site.code (p i j) ∈ D.tests i) ∧ ∀ i q, ∃ j, Site.Together q (p i j) := by
  have : Nonempty d.P := ⟨D.p 0⟩
  obtain ⟨A,ma,ea⟩ := d.options_book
  let Q (i : ℕ) (x : V) := x ∈ A ∧ ∀ j, readAt x j ∈ D.tests i
  have defQ : Definable W fun v : Env 2 => Q (num (v 0)) (v 1) := by
    unfold Q
    apply ((first W 0).weaken.mem (Term.param (sub ma))).and
    apply allNat hw
    exact ((first W 0).weaken.weaken.readAt ((first W 2).num hw) hw).mem
      (Diagonal.term hw ix.2.2 ((first W 1).num hw).lift)
  have exQ (i) : ∃ f ∈ W, Q i f := by
    obtain ⟨p,mp,inD,co⟩ := d.site.options d.model hc (d.ccc hc)
      ⟨D.tests i,D.ground i,fun _ => Iff.rfl⟩ (D.dense i)
    refine ⟨_,sub mp,(ea _).mpr ⟨mp,?_,?_,?_⟩,?_⟩
    · intro z hz
      obtain ⟨j,rfl⟩ := mem_omegaGraph.mp hz
      exact ZFSet.mem_prod.mpr ⟨_,nat_mem_omega j,_,d.site.point (p j),rfl⟩
    · intro j
      rw [readAt_graph]
      exact d.site.point _
    · intro x hx
      obtain ⟨q,rfl⟩ := (d.site.elements x).mp hx
      obtain ⟨j,hj⟩ := co q
      exact ⟨j,by rw [readAt_graph]; exact (d.site.overlap_iff ..).mpr hj⟩
    · intro j
      rw [readAt_graph]
      exact inD j
  obtain ⟨f,mf,ok⟩ := choose_sequence hw cw defQ exQ
  have el (i) := (ea _).mp (ok i).1
  choose p ep using fun i j => (d.site.elements _).mp ((el i).2.2.1 j)
  refine ⟨A,ma,f,mf,fun i => (ok i).1,p,ep,fun i j => ?_,fun i q => ?_⟩
  · rw [ep]
    exact (ok i).2 j
  · obtain ⟨j,hj⟩ := (el i).2.2.2 _ (d.site.point q)
    exact ⟨j,(d.site.overlap_iff ..).mp (by rwa [ep])⟩

private theorem translate (hw : TransitiveZF W) (ix : D.Indexed W)
    {f : ℕ → V} (mf : omegaGraph f ∈ W) {p : ℕ → ℕ → d.P}
    (ep : ∀ i j, d.site.code (p i j) = readAt (f i) j)
    {k : ℕ → ℕ} (mk : MapCode W k) :
    ∃ l, MapCode W l ∧ ∀ i, ∀ j < k i, ∃ z < l i, D.p z = p i j := by
  let R (i n : ℕ) := ∀ j < k i, ∃ z < n, d.site.code (D.p z) = readAt (f i) j
  have dr : Diagonal.BinaryTest W R := by
    intro t i n hi hn
    unfold R
    apply allNat hw
    have j := (first W t).num hw
    apply ((j.mem (apply_number hw mk hi).lift).congr fun _ _ => nat_mem).imp
    apply exNat hw
    have z := (first W (t+1)).num hw
    exact ((z.mem hn.lift.lift).congr fun _ _ => nat_mem).and
      ((Diagonal.term hw ix.1 z).eq ((Diagonal.term hw mf hi.lift.lift).readAt j.lift hw))
  have ex (i) : ∃ n, R i n := by
    choose y ey using fun j => D.onto (p i j)
    obtain ⟨n,b⟩ := ((Set.finite_Iio (k i)).image y).bddAbove
    exact ⟨n+1,fun j m => ⟨_,Nat.lt_succ_of_le (b ⟨j,m,rfl⟩),by rw [ey,ep]⟩⟩
  refine ⟨Diagonal.pick ex,omegaGraph_of_term hw
    (Diagonal.least hw dr ex ((first W 0).num hw)),fun i j hj => ?_⟩
  obtain ⟨z,hz,ez⟩ := Diagonal.pick_spec ex i j hj
  exact ⟨z,hz,d.site.inj (ez.trans (ep i j).symm)⟩

/-- In the larger model, every finite sublist of the requests can be met
within fixed deadlines, on an event of mass arbitrarily close to one. -/
theorem deadlines (hc : InternalChoice M) (hw : TransitiveZF W)
    (cw : DependentChoice W) (sub : M ⊆ W) (ix : D.Indexed W) (r : ℕ) :
    ∃ k, MapCode W k ∧ ∀ n : ℕ, ∃ u, d.Event u ∧ 1 - frac 1 r < volume d.w u ∧
      ∀ H, d.site.GroundGeneric H → d.Hit H u →
      ∀ i < n, ∃ j < k i, D.p j ∈ H ∧ D.diagram.request i j := by
  obtain ⟨A,ma,f,mf,sf,p,ep,mi,co⟩ := options_sequence hc hw cw sub ix
  obtain ⟨k,mk,b⟩ := d.cutoffs (hc.dependentChoice d.model) hw sub ma mf sf p ep co r
  obtain ⟨l,ml,e⟩ := translate hw ix mf ep mk
  refine ⟨l,ml,fun n => ?_⟩
  obtain ⟨u,hu,v,hit⟩ := many_options ep r b n
  refine ⟨u,hu,v,fun H hg hu i hi => ?_⟩
  obtain ⟨j,hj,hp⟩ := (hit H hg).mp hu i hi
  obtain ⟨z,hz,ez⟩ := e i j hj
  exact ⟨z,hz,by rwa [ez],by show d.site.code (D.p z) ∈ D.tests i; rw [ez]; exact mi i j⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
