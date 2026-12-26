module

public import Idempotent_Ultrafilters.FibreDescent
public import Idempotent_Ultrafilters.GroundTests

/-!
# Equivalent formulations of the P-point and selectivity properties

For a free ultrafilter, the constant-or-injective selection property
implies simultaneous diagonal thinning. First take a pseudointersection;
then separate its points into sufficiently distant finite intervals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

open Filter Set

variable {p : Ultrafilter ℕ}

theorem pPoint_iff_countable :
    PPoint p ↔ Free p ∧ ∀ F : Set (Set ℕ), F.Countable → (∀ A ∈ F, A ∈ p) →
      ∃ X ∈ p, X.Infinite ∧ ∀ A ∈ F, (X \ A).Finite := by
  refine and_congr_right fun hf => ⟨?_,?_⟩
  · intro h F hc hp
    obtain ⟨f,e⟩ := (hc.insert univ).exists_eq_range (insert_nonempty _ _)
    have all (i) : f i ∈ p := by
      have hi : f i ∈ insert univ F := e.symm ▸ mem_range_self i
      rcases hi with u | u
      · rw [u]; exact univ_mem
      · exact hp _ u
    obtain ⟨X,hx,hX⟩ := h f all
    refine ⟨X,hx,Forcing.infinite_mem hf hx,fun A ha => ?_⟩
    obtain ⟨i,rfl⟩ := (show A ∈ range f from e ▸ mem_insert_of_mem _ ha)
    obtain ⟨k,hk⟩ := hX i
    exact (finite_Iio k).subset fun j hj => lt_of_not_ge fun hle => hj.2 (hk j hle hj.1)
  · intro h A ha
    obtain ⟨X,hx,_,hX⟩ := h (range A) (countable_range A) (by rintro _ ⟨i,rfl⟩; exact ha i)
    refine ⟨X,hx,fun i => ?_⟩
    obtain ⟨k,hk⟩ := (hX _ (mem_range_self i)).bddAbove
    exact ⟨k+1,fun j hj he => by_contra fun hn => (show k < j from hj).not_ge (hk ⟨he,hn⟩)⟩

namespace Selective

/-- The function selection property, including nonprincipality. -/
def Selects (p : Ultrafilter ℕ) : Prop :=
  Free p ∧ ∀ f : ℕ → ℕ, ∃ A ∈ p, Forcing.Simple f A

theorem Selects.pPoint (hp : Selects p) : PPoint p := by
  by_contra h
  obtain ⟨f,hf,hn⟩ := InnerFactor.exists_admissible hp.1 h
  obtain ⟨A,ha,hA⟩ := hp.2 f
  rcases hA with ⟨k,hk⟩ | hA
  · apply hf k
    rw [Ultrafilter.mem_map]
    exact mem_of_superset ha (fun i hi => hk i hi)
  · refine hn ⟨A,ha,fun i => ?_⟩
    exact Finite.of_injOn (show MapsTo f {n ∈ A | f n = i} {i} from fun _ e => e.2)
      (hA.mono fun _ e => e.1) (finite_singleton i)

private theorem decides (p : Ultrafilter ℕ) (c : ℕ → Prop) :
    ∃ b : Prop, {i | c i ↔ b} ∈ p := by
  by_cases h : {i | c i} ∈ p
  · exact ⟨True,by simpa using h⟩
  · exact ⟨False,by simp only [iff_false]; exact Ultrafilter.compl_mem_iff_notMem.mpr h⟩

/-- Thin to leave at least the specified gap after each chosen point. -/
theorem Selects.gaps (hp : Selects p) (L : ℕ → ℕ) :
    ∃ A ∈ p, ∀ i ∈ A, ∀ j ∈ A, i < j → L i ≤ j := by
  let next (n : ℕ) := max n ((Finset.range n).sup L) + 1
  let b := Nat.rec (motive := fun _ => ℕ) 0 fun _ k => next k
  have inc : StrictMono b := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_succ_of_le (le_max_left _ _)
  have hit (i : ℕ) : ∃ k, i < b k := ⟨i+1,(Nat.lt_succ_self i).trans_le (inc.id_le _)⟩
  let dec (i : ℕ) : DecidablePred (fun k => i < b k) := fun k => Nat.decLt i (b k)
  let f (i : ℕ) := @Nat.find _ (dec i) (hit i)
  have upper (i) : i < b (f i) := @Nat.find_spec _ (dec i) (hit i)
  obtain ⟨A,ha,hA⟩ := hp.2 f
  rcases hA with ⟨k,hk⟩ | hA
  · exact (Forcing.infinite_mem hp.1 ha ((finite_Iio (b k)).subset fun i hi =>
      show i < b k from (hk i hi) ▸ upper i)).elim
  obtain ⟨c,hc⟩ := decides p (fun i => 2 ∣ f i)
  refine ⟨_,inter_mem ha hc,?_⟩
  rintro i ⟨hi,ci⟩ j ⟨hj,cj⟩ hij
  have lo : f i ≤ f j := @Nat.find_min' _ (dec i) (hit i) (f j) (hij.trans (upper j))
  have ne : f i ≠ f j := fun e => hij.ne (hA hi hj e)
  have par : 2 ∣ f i ↔ 2 ∣ f j := ci.trans cj.symm
  have sep : f i + 1 < f j := by omega
  have le : b (f i + 1) ≤ j := le_of_not_gt (@Nat.find_min _ (dec j) (hit j) _ sep)
  exact le_trans (Finset.le_sup (f := L) (Finset.mem_range.mpr (upper i)))
    ((le_max_right _ _).trans ((Nat.le_succ _).trans le))

theorem Selects.ramsey (hp : Selects p) : IsSelective p := by
  refine ⟨hp.1,fun c => ?_⟩
  choose b hb using fun i => decides p (c i)
  obtain ⟨d,hd⟩ := decides p b
  obtain ⟨X,hx,hX⟩ := hp.pPoint.2 _ hb
  choose L hL using hX
  obtain ⟨A,ha,hA⟩ := hp.gaps L
  refine ⟨_,inter_mem (inter_mem ha hd) hx,d,?_⟩
  rintro i ⟨⟨hi,bi⟩,_⟩ j ⟨⟨hj,_⟩,xj⟩ hij
  exact (hL i j (hA i hi j hj hij) xj).trans bi

theorem IsSelective.selects (hp : IsSelective p) : Selects p := by
  refine ⟨hp.1,fun f => ?_⟩
  obtain ⟨A,ha,hA⟩ := hp.2 (fun i j => f i = f j)
  exact ⟨A,ha,Forcing.simple_of_homogeneous f ⟨A,Forcing.infinite_mem hp.1 ha⟩ hA⟩

theorem selects_iff : Selects p ↔ IsSelective p := ⟨Selects.ramsey,IsSelective.selects⟩

end Selective

end Idempotent_Ultrafilters
