module

public import Idempotent_Ultrafilters.FixedParameter
public import Idempotent_Ultrafilters.InnerCover

/-! # Real and ordinal covers in the hull with a fixed parameter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fixed

open ForcingName Hierarchy

variable {M : Set V} {b : V}

def model (M : Set V) (b : V) := inner M (params M b)

theorem sub (M : Set V) (b : V) : model M b ⊆ M := inner_sub

theorem expands (M : Set V) (b : V) : realInner M ⊆ model M b := by
  rintro x ⟨T,mt,xt,t⟩
  refine ⟨T,mt,xt,fun y hy => ?_⟩
  obtain ⟨⟨my,ny⟩,d⟩ := t _ hy
  exact ⟨⟨my,ny.mono (includes M b)⟩,d⟩

theorem zf (h : TransitiveZF M) (mb : b ∈ M) : TransitiveZF (model M b) :=
  (visible h mb).transitiveZF h (expands M b (realInner.zf h).infinity)

theorem same (h : TransitiveZF M) (b : V) : reals (model M b) = reals M :=
  Set.Subset.antisymm (fun _ e => sub M b e)
    (fun _ e => expands M b (show _ ∈ reals (realInner M) by rwa [realInner.same_reals h]))

theorem seed_inside (h : TransitiveZF M) {x : V} (hx : x ∈ M ∩ seedParams M) :
    x ∈ seedParams (model M b) := by
  refine seedParams.least (T := seedParams (model M b)) h (fun _ _ => seedParams.ordinal)
    (fun A ha => seedParams.real (A := A) ?_) (fun _ ha _ hb => Seed.ordered ha hb) hx
  rwa [same h b]

theorem bound_codes (h : TransitiveZF M) (mb : b ∈ M) {A : V} (ha : A ∈ model M b) :
    ∃ B ∈ model M b, (∀ p ∈ B, p ∈ seedParams (model M b)) ∧
      ∀ y ∈ A, ∃ p ∈ B, Reads M b p y := by
  let inst := numbers h b
  let R (y p : V) := p ∈ seedParams M ∧ Reads M b p y
  have hd := (OrdinalSeed.seed_param h (top M (params M b) 1)).and
    (reads_named h mb (top M (params M b) 1) (top M (params M b) 0).weaken)
  obtain ⟨C,hc,he⟩ := collect h (R := R) hd.forget (sub M b ha) (fun _ hy =>
    (reads_iff h mb).mp (inner_hull (inner_down ha hy)))
  obtain ⟨L,hl,cl⟩ := bounded h hc
  have ht := OrdinalSeed.seed_param h (top M (params M b) 0)
  obtain ⟨B,hb,eb⟩ := ht.forget.separate h (hl.mem h)
  have code (p) (hp : p ∈ B) : p ∈ M ∩ seedParams M :=
    ⟨h.transitive hb hp,((eb _).mp hp).2⟩
  have hn := layer_named (S := params M b) h (fun _ _ o => includes M b (seedParams.ordinal o)) hl
  refine ⟨B,(visible h mb).by_mem h hb ?_ (fun _ hp => expands M b (seedParams.mem_inner h (code _ hp))),
    fun _ hp => seed_inside h (code _ hp),?_⟩
  · exact (((top M (params M b) 0).mem (hull_expr hn)).and ht).congr
      (fun _ _ => (eb _).symm)
  · intro y hy
    obtain ⟨p,hp,e⟩ := he y hy
    exact ⟨p,(eb _).mpr ⟨hl.transitive h cl hp,e.1⟩,e.2⟩

theorem seed_cover (h : TransitiveZF M) (mb : b ∈ M) : SeedCover (model M b) := by
  intro A ha
  obtain ⟨B,hb,hp,he⟩ := bound_codes h mb ha
  let T := top M (params M b)
  obtain ⟨F,hf,ef⟩ := relation_set h (sub M b hb) (sub M b ha) (R := Reads M b)
    (reads_named h mb (T 1) (T 0).weaken).forget
  refine ⟨B,hb,hp,F,(visible h mb).by_mem h hf ?_ ?_,?_,?_⟩
  · have hb' := hull_expr (n := 1) (inner_hull hb)
    have ha' := hull_expr (n := 2) (inner_hull ha)
    have ht : Named M (params M b) (fun v : Env 1 =>
        ∃ p ∈ B, ∃ y ∈ A, Reads M b p y ∧ ZFSet.pair p y = v 0) := by
      apply hb'.someIn h
      apply ha'.someIn h
      exact (reads_named h mb (T 1).weaken (T 2)).and
        (((T 1).weaken.pair (T 2) h).eq (T 0).weaken.weaken)
    exact ht.congr fun _ _ => (ef _).symm
  · intro z hz
    obtain ⟨p,hp',y,hy,_,rfl⟩ := (ef _).mp hz
    exact ordered_mem (zf h mb) (inner_down hb hp') (inner_down ha hy)
  · intro p y z hy hz
    obtain ⟨a,_,b,_,e,eq⟩ := (ef _).mp hy
    obtain ⟨c,_,d,_,f,eq'⟩ := (ef _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq'
    exact Reads.unique h e f
  · intro y hy
    obtain ⟨p,hp',e⟩ := he _ hy
    exact ⟨p,hp',(ef _).mpr ⟨p,hp',y,hy,e,rfl⟩⟩

theorem cover (h : TransitiveZF M) (mb : b ∈ M) : Cover (model M b) := by
  have hn := zf h mb
  exact (seed_cover h mb).cover_of_coding (C := SeedCode (model M b)) hn (pure_order hn)
    ⟨seedCode_def hn,SeedCode.unique hn,fun _ _ _ a => a.pure,seedCode_exists hn⟩

end Idempotent_Ultrafilters.Universe.Fixed
