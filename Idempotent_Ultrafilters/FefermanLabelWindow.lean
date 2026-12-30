module

public import Idempotent_Ultrafilters.FefermanLabelStage

/-! # Reading the permitted labels inside one common extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M W : Set V} {h : TransitiveZF M} {G : Set (P rows)} {c F : V}

theorem block.insert_spare (ac : block c) (k : ℕ) : block (insert (alphabet k) c) := by
  refine ⟨ac.1.insert _,fun z hz => ?_⟩
  rcases ZFSet.mem_insert_iff.mp hz with rfl|m
  · exact ZFSet.mem_range.mpr ⟨k,rfl⟩
  exact ac.2 m

theorem Allowed.inside {k n : ℕ} {p : V} (a : Allowed c k n p) :
    ∀ z ∈ p, Row (insert (alphabet k) c) z := by
  intro z hz
  rcases a z hz with ⟨x,hx,i,hi,y,hy,rfl⟩|⟨j,b,rfl,_⟩
  · exact ⟨x,ZFSet.mem_insert_of_mem _ hx,i,hi,y,hy,rfl⟩
  refine ⟨_,ZFSet.mem_insert _ _,_,nat_mem_omega j,if b then ZFSet.omega else nat k,?_,rfl⟩
  cases b <;> simp [alphabet]

def observed (F c : V) (k n : ℕ) (t : V) : Set ℕ :=
  {m | ∃ z ∈ F, ZFSet.pair z (nat m) ∈ t ∧ Allowed c k n z}

theorem observed_term (w : TransitiveZF W) (mf : F ∈ W) (mc : c ∈ W) (k : ℕ)
    {d : ℕ} {t : Env d → V} {n : Env d → ℕ} (hn : Number W n) (ht : Term W t) :
    RealTerm W fun u => observed F c k (n u) (t u) := by
  apply realAbstraction w (fun u m => ∃ z ∈ F,
    ZFSet.pair z (nat m) ∈ t u ∧ Allowed c k (n u) z)
  apply Tower.bex w (Term.param mf)
  have z := first W (d+1)
  exact ((z.pair ((first W d).num w).lift w).mem ht.weaken.weaken).and
    (allowed_def w mc k hn.lift.lift z)

noncomputable def window (h : TransitiveZF M) (G : Set (P rows)) (ac : block c) (k : ℕ) :=
  let a := insert (alphabet k) c
  let b := ac.insert_spare k
  (site h (stage_mem h b.1 b.2)).labels (trace a G)

theorem observed_iff (h : TransitiveZF M) (ac : block c) (k n : ℕ) (t : V) (m : ℕ) :
    m ∈ observed (window h G ac k) c k n t ↔ ∃ p ∈ G,
      ZFSet.pair (Collapse.decode rows p).val (nat m) ∈ t ∧
        Allowed c k n (Collapse.decode rows p).val := by
  let a := insert (alphabet k) c
  constructor
  · rintro ⟨z,mz,mt,al⟩
    obtain ⟨⟨q,p,hp,e⟩,rfl⟩ := ZFSet.mem_range.mp mz
    refine ⟨p,hp,?_⟩
    rw [← e]
    exact ⟨mt,al⟩
  rintro ⟨p,hp,mt,al⟩
  let r := Collapse.decode rows p
  let q : Condition a := ⟨r.val,r.fin,r.graph,al.inside⟩
  have e : (Collapse.decode a ((Collapse.decode a).symm q)).val = r.val :=
    congrArg Condition.val (Equiv.apply_symm_apply _ _)
  exact ⟨r.val,ZFSet.mem_range.mpr ⟨⟨_,p,hp,e⟩,e⟩,mt,al⟩

noncomputable def tests (h : TransitiveZF M) :=
  internalPower M (ZFSet.prod (cohen h).carrier ZFSet.omega)

theorem data_mem (h : TransitiveZF M) : ZFSet.prod (cohen h).carrier ZFSet.omega ∈ M :=
  ((Term.param (cohen h).inside).product (Term.param h.infinity) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem labels_iff (h : TransitiveZF M) (ac : block c) (k n : ℕ) (X : Set ℕ) :
    X ∈ labels h G c k n ↔ ∃ t ∈ tests h, observed (window h G ac k) c k n t = X := by
  constructor
  · rintro ⟨t,m,e⟩
    let D := ZFSet.prod (cohen h).carrier ZFSet.omega
    refine ⟨t ∩ D,mem_internalPower.mpr ⟨internal_inter h m (data_mem h),
      fun _ a => (ZFSet.mem_inter.mp a).2⟩,?_⟩
    ext i
    rw [observed_iff,e]
    apply exists_congr
    intro p
    have good : ZFSet.pair (Collapse.decode rows p).val (nat i) ∈ D :=
      ZFSet.pair_mem_prod.mpr ⟨(cohen h).point p,nat_mem_omega _⟩
    rw [ZFSet.mem_inter,and_iff_left good]
  rintro ⟨t,m,rfl⟩
  exact ⟨t,(mem_internalPower.mp m).1,observed_iff h ac k n t⟩

end Idempotent_Ultrafilters.Universe.Feferman
