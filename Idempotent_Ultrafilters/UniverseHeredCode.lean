module

public import Idempotent_Ultrafilters.UniverseHeredSmallClosure
public import Idempotent_Ultrafilters.UniverseReadAt
public import Idempotent_Ultrafilters.UniverseSetTerms

/-!
# Pointed relation codes for hereditarily countable objects

Membership is irreflexive, so the diagonal of a relation on the natural
numbers can mark the index of its distinguished object. An enumeration
may repeat values and have extra outputs outside its intended transitive
set. Restricting its graph gives a simulation, whose uniqueness under
foundation makes decoding independent of the enumeration.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {x y : V}

namespace HeredCode

variable {R A f : V} {k : ℕ}

def Marks (R f : V) (k : ℕ) :=
  ∀ i j : ℕ, ZFSet.pair (nat i) (nat j) ∈ R ↔
    readAt f i ∈ readAt f j ∨ (i = k ∧ j = k)

def Presents (M : Set V) (R x : V) :=
  ∃ A ∈ M, x ∈ A ∧ A.IsTransitive ∧ ∃ f ∈ M,
    (∀ z ∈ A, ∃ i, readAt f i = z) ∧ ∃ k, readAt f k = x ∧ Marks R f k

theorem Presents.small (p : Presents M R x) (h : TransitiveZF M) : HeredSmall M x := by
  obtain ⟨A,ma,hx,tr,f,mf,cover,_⟩ := p
  refine ⟨A,ma,hx,?_,tr⟩
  exact SmallSet.by_term h ((Term.param mf).readAt ((first M 0).num h) h) cover

theorem marks_def (h : TransitiveZF M) {l : ℕ} {r g : Env l → V} {n : Env l → ℕ}
    (hr : Term M r) (hg : Term M g) (hn : Number M n) :
    Definable M fun v => Marks (r v) (g v) (n v) := by
  unfold Marks
  apply allNat h
  apply allNat h
  have i := ((first M l).num h).lift
  have j := (first M (l+1)).num h
  have t := hg.weaken.weaken
  apply (hr.weaken.weaken.relation i j h).iff
  apply ((t.readAt i h).mem (t.readAt j h)).or
  exact ((i.eq hn.lift.lift).congr fun _ _ => nat_inj.eq_iff).and
    ((j.eq hn.lift.lift).congr fun _ _ => nat_inj.eq_iff)

theorem presents_def (h : TransitiveZF M) {l : ℕ} {r a : Env l → V}
    (hr : Term M r) (ha : Term M a) :
    Definable M fun v => Presents M (r v) (a v) := by
  unfold Presents
  apply Hierarchy.exValue
  have A := first M l
  apply (ha.weaken.mem A).and
  apply (Hierarchy.transitive_def h A).and
  apply Hierarchy.exValue
  have g := first M (l+1)
  apply Definable.and
  · apply Tower.ball h A.weaken
    apply exNat h
    exact (g.weaken.weaken.readAt ((first M (l+3)).num h) h).eq (first M (l+2)).weaken
  · apply exNat h
    have i := (first M (l+2)).num h
    exact ((g.weaken.readAt i h).eq ha.weaken.weaken.weaken).and
      (marks_def h hr.weaken.weaken.weaken g.weaken i)

theorem encode (h : TransitiveZF M) (hx : HeredSmall M x) :
    ∃ R ∈ internalPower M (ZFSet.prod ZFSet.omega ZFSet.omega), Presents M R x := by
  obtain ⟨A,ma,hx,⟨f,mf,fu,ef⟩,tr⟩ := hx
  have cover (z : V) (hz : z ∈ A) : ∃ i, readAt f i = z := by
    obtain ⟨i,hi⟩ := ef z hz
    exact ⟨i,by rw [readAt,checkedGraph,ite_eq_left fu,fu.apply_eq hi]⟩
  obtain ⟨k,root⟩ := cover x hx
  let Q (i j : V) := readAt f (num i) ∈ readAt f (num j) ∨ (i = nat k ∧ j = nat k)
  have d : Definable M (fun v : Env 2 => Q (v 0) (v 1)) := by
    have i := first M 1
    have j := (first M 0).weaken
    have t := Term.param (n := 2) mf
    have n := Term.param (n := 2) (nat_mem_model h k)
    exact ((t.readAt (i.num h) h).mem (t.readAt (j.num h) h)).or ((i.eq n).and (j.eq n))
  obtain ⟨R,mr,er⟩ := relation_set h h.infinity h.infinity (R := Q) d
  refine ⟨R,mem_internalPower.mpr ⟨mr,?_⟩,A,ma,hx,tr,f,mf,cover,k,root,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,_,rfl⟩ := (er _).mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hi,hj⟩
  · intro i j
    rw [er]
    constructor
    · rintro ⟨a,_,b,_,q,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      simpa only [Q,num_nat,nat_inj.eq_iff] using q
    · exact fun q => ⟨_,nat_mem_omega i,_,nat_mem_omega j,
        by simpa only [Q,num_nat,nat_inj.eq_iff],rfl⟩

private def edges (R : V) : Set ℕ :=
  {n | ∃ i j, Bases.cell i j = n ∧ i ≠ j ∧ ZFSet.pair (nat i) (nat j) ∈ R}

private theorem edges_iff (p : Marks R f k) (i j : ℕ) :
    Bases.cell i j ∈ edges R ↔ readAt f i ∈ readAt f j := by
  constructor
  · rintro ⟨a,b,e,ne,m⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
    exact ((p _ _).mp m).resolve_right fun h => ne (h.1.trans h.2.symm)
  · intro m
    refine ⟨i,j,rfl,?_,(p _ _).mpr (Or.inl m)⟩
    rintro rfl
    exact ZFSet.mem_irrefl _ m

private noncomputable def restrict (A f : V) :=
  omegaGraph (readAt f) ∩ ZFSet.prod ZFSet.omega A

private theorem restrict_iff (i : ℕ) :
    ZFSet.pair (nat i) x ∈ restrict A f ↔ readAt f i = x ∧ x ∈ A := by
  rw [restrict,ZFSet.mem_inter,pair_mem_omegaGraph,ZFSet.pair_mem_prod,
    and_iff_right (nat_mem_omega i)]

private theorem simulation (p : Marks R f k) (tr : A.IsTransitive)
    (cover : ∀ z ∈ A, ∃ i, readAt f i = z) (U : V) :
    CountableCode.Simulation (edges R) U (restrict A f) := by
  intro i z _ e
  obtain ⟨rfl,hi⟩ := (restrict_iff i).mp e
  constructor
  · intro j edge
    have m := (edges_iff p j i).mp edge
    exact ⟨_,m,(restrict_iff _).mpr ⟨rfl,tr.subset_of_mem hi m⟩⟩
  · intro y hy
    have m := tr.subset_of_mem hi hy
    obtain ⟨j,rfl⟩ := cover y m
    exact ⟨j,(edges_iff p j i).mpr hy,(restrict_iff _).mpr ⟨rfl,m⟩⟩

theorem Presents.unique (p : Presents M R x) (q : Presents M R y) : x = y := by
  obtain ⟨A,_,hx,ta,f,_,cf,i,ex,ef⟩ := p
  obtain ⟨B,_,hy,tb,g,_,cg,j,ey,eg⟩ := q
  have diag := (ef i i).mpr (Or.inr ⟨rfl,rfl⟩)
  obtain rfl := (((eg i i).mp diag).resolve_left (ZFSet.mem_irrefl _)).1
  exact CountableCode.Simulation.unique (ta.union tb)
    (simulation ef ta cf _) (simulation eg tb cg _)
    (ZFSet.mem_union.mpr (Or.inl hx)) (ZFSet.mem_union.mpr (Or.inr hy))
    ((restrict_iff i).mpr ⟨ex,hx⟩) ((restrict_iff i).mpr ⟨ey,hy⟩)

/-- Invalid codes decode to the empty set. -/
def Reads (M : Set V) (R x : V) :=
  Presents M R x ∨ (¬ ∃ y ∈ M, Presents M R y) ∧ x = ∅

theorem reads_def (h : TransitiveZF M) {l : ℕ} {r a : Env l → V}
    (hr : Term M r) (ha : Term M a) :
    Definable M fun v => Reads M (r v) (a v) := by
  unfold Reads
  apply (presents_def h hr ha).or
  apply Definable.and
  · apply Definable.neg
    apply Hierarchy.exValue
    exact presents_def h hr.weaken (first M l)
  · exact ha.eq (Term.param h.empty)

theorem total (h : TransitiveZF M) (R : V) :
    ∃ x, HeredSmall M x ∧ ∀ y, Reads M R y ↔ y = x := by
  by_cases p : ∃ x ∈ M, Presents M R x
  · obtain ⟨x,mx,px⟩ := p
    refine ⟨x,px.small h,fun y => ⟨?_,?_⟩⟩
    · rintro (py | ⟨no,_⟩)
      · exact py.unique px
      · exact (no ⟨x,mx,px⟩).elim
    · rintro rfl
      exact Or.inl px
  · refine ⟨∅,HeredSmall.of_omega_subset h h.empty (ZFSet.empty_subset _),fun y => ⟨?_,?_⟩⟩
    · rintro (py | ⟨_,eq⟩)
      · exact (p ⟨y,(py.small h).mem h,py⟩).elim
      · exact eq
    · exact fun e => Or.inr ⟨p,e⟩

end HeredCode

/-- One definable function on all internal binary relations enumerates
exactly the hereditarily countable objects. -/
theorem hered_codes (h : TransitiveZF M) :
    ∃ f : V → V, Endomap M f ∧ ∀ x, HeredSmall M x ↔
      ∃ R ∈ internalPower M (ZFSet.prod ZFSet.omega ZFSet.omega), f R = x := by
  choose f sm read using HeredCode.total h
  refine ⟨f,?_,fun x => ⟨?_,?_⟩⟩
  · intro l r hr
    apply Term.of_graph (fun _ _ => (sm _).mem h)
    exact (HeredCode.reads_def h hr.weaken (first M l)).congr fun _ _ => read _ _
  · intro hx
    obtain ⟨R,mr,p⟩ := HeredCode.encode h hx
    exact ⟨R,mr,((read R x).mp (Or.inl p)).symm⟩
  · rintro ⟨R,_,rfl⟩
    exact sm R

theorem hered_set (h : TransitiveZF M) :
    ∃ H ∈ M, ∀ x, x ∈ H ↔ HeredSmall M x := by
  obtain ⟨f,hf,onto⟩ := hered_codes h
  have m := ((Term.param h.infinity).product (Term.param h.infinity) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨H,mh,eh⟩ := (hf (first M 0)).image h (internalPower_mem h m)
  exact ⟨H,mh,fun x => (eh x).trans (onto x).symm⟩

end Idempotent_Ultrafilters.Universe
