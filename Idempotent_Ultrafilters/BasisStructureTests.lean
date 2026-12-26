module

public import Idempotent_Ultrafilters.BasisStructure
public import Idempotent_Ultrafilters.RelationAbsolute
public import Idempotent_Ultrafilters.RawGather
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseEncoding

/-! # Absolute tests for countable coded structures -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisStructure

open ForcingName

variable {M : Set V} {r d X Y : Set ℕ} {f : ℕ → ℕ}

def Founded (S : Mixed.Family) (r : Set ℕ) :=
  ∀ X ∈ S, (∃ i, i ∈ X) → ∃ i ∈ X, ∀ j ∈ X, ¬ edge r j i

theorem edge_test (h : TransitiveZF M) (mr : r ∈ reals M) :
    Diagonal.BinaryTest M (edge r) := by
  intro k a b ha hb
  exact FilterTest.digit (numbered h ha hb)
    (show RealTerm M (fun _ : Env k => r) from Term.param mr)

/-- Testing for a minimum in every nonempty internal subset suffices,
even if the model omits some subsets of the countable domain. -/
theorem founded_iff (h : TransitiveZF M) (mr : r ∈ reals M) :
    Founded (reals M) r ↔ WellFounded (edge r) := by
  refine ⟨fun hf => ?_,fun wf X _ ne => wf.has_min X ne⟩
  obtain ⟨R,mR,eR⟩ := relation_set h h.infinity h.infinity
    (R := fun x y => edge r (num x) (num y))
    (edge_test h mr ((first M 1).num h) ((first M 0).num h).lift)
  have link (i j) : ZFSet.pair (nat i) (nat j) ∈ R ↔ edge r i j := by
    rw [eR]
    constructor
    · rintro ⟨a,_,b,_,e,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      simpa only [num_nat] using e
    · intro e
      exact ⟨_,nat_mem_omega _,_,nat_mem_omega _,by simpa only [num_nat],rfl⟩
  have hi : ∀ B ∈ M, B ⊆ ZFSet.omega → (∃ x, x ∈ B) →
      ∃ x ∈ B, ∀ y ∈ B, ZFSet.pair y x ∉ R := by
    rintro B mb sub ⟨x,hx⟩
    obtain ⟨X,rfl⟩ := subset_omega_iff.mp sub
    obtain ⟨n,hn,_⟩ := mem_real_iff.mp hx
    obtain ⟨i,ei,least⟩ := hf X mb ⟨n,hn⟩
    refine ⟨nat i,mem_real.mpr ei,fun y hy => ?_⟩
    obtain ⟨j,hj,rfl⟩ := mem_real_iff.mp hy
    exact fun e => least j hj ((link j i).mp e)
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro C ne
  obtain ⟨_,⟨i,hi',rfl⟩,least⟩ := external_minimal h h.infinity mR hi (nat '' C)
    (by rintro _ ⟨n,_,rfl⟩; exact nat_mem_omega n) (ne.image nat)
  exact ⟨i,hi',fun j hj e => least (nat j) ⟨j,hj,rfl⟩ ((link j i).mpr e)⟩

def Total (d : Set ℕ) := ∀ n, ∃ i, edge d n i ∧ ∀ j, edge d n j → i = j

def Positions (r d : Set ℕ) :=
  ∀ n i, edge d n i → ∀ j, edge r j i ↔ ∃ m < n, edge d m j

def Mark (r d : Set ℕ) (x : ℕ) (X : Set ℕ) :=
  ∀ i, edge r i x ↔ ∃ n ∈ X, edge d n i

theorem Total.function (ht : Total d) (h : TransitiveZF M) (md : d ∈ reals M) :
    ∃ f, MapCode M f ∧ ∀ i j, edge d i j ↔ f i = j := by
  have total : ∀ i, ∃ j, edge d i j := fun i =>
    let ⟨j,e,_⟩ := ht i
    ⟨j,e⟩
  have hu : Unary M (Diagonal.pick total) := fun a => Diagonal.least h (edge_test h md) total a
  refine ⟨_,hu.graph_mem h,fun i j => ?_⟩
  have p := Diagonal.pick_spec total i
  obtain ⟨k,_,u⟩ := ht i
  exact ⟨fun e => (u _ p).symm.trans (u _ e),fun e => e ▸ p⟩

theorem positions_iff (e : ∀ i j, edge d i j ↔ f i = j) :
    Positions r d ↔ Numerals r f := by
  simp only [Positions,Numerals,e]
  exact ⟨fun g n => g n _ rfl,by rintro g n _ rfl; exact g n⟩

theorem mark_iff (e : ∀ i j, edge d i j ↔ f i = j) {x : ℕ} :
    Mark r d x X ↔ Names r f x X := by
  simp only [Mark,Names,e]

def Test (S : Mixed.Family) (φ : Formula 2) (X Y : Set ℕ) :=
  ∃ r ∈ S, Founded S r ∧ Extensional r ∧
    ∃ d ∈ S, Total d ∧ Positions r d ∧ ∃ x y, Mark r d x X ∧ Mark r d y Y ∧
      sat r φ (Fin.cons x (Fin.cons y Fin.elim0))

theorem represents_iff (h : TransitiveZF M) (φ : Formula 2) :
    Represents M φ X Y ↔ Test (reals M) φ X Y := by
  constructor
  · rintro ⟨r,mr,wf,ext,f,mf,nums,x,y,hx,hy,holds⟩
    have e (i j) : edge (codeGraph f) i j ↔ f i = j := cell_mem
    exact ⟨r,mr,(founded_iff h mr).mpr wf,ext,_,numeric_real h mf,
      fun i => ⟨_,(e i _).mpr rfl,fun j => (e i j).mp⟩,(positions_iff e).mpr nums,
      x,y,(mark_iff e).mpr hx,(mark_iff e).mpr hy,holds⟩
  · rintro ⟨r,mr,wf,ext,d,md,t,pos,x,y,hx,hy,holds⟩
    obtain ⟨f,mf,e⟩ := t.function h md
    exact ⟨r,mr,(founded_iff h mr).mp wf,ext,f,mf,(positions_iff e).mp pos,
      x,y,(mark_iff e).mp hx,(mark_iff e).mp hy,holds⟩

end Idempotent_Ultrafilters.Universe.BasisStructure
