module

public import Idempotent_Ultrafilters.IdealExtraInputs
public import Idempotent_Ultrafilters.UniverseEnum
public import Idempotent_Ultrafilters.UniverseTrackDiagonal

/-! # Internal interval quotients and their relabeling

An increasing enumeration can be extended on even arguments to a permutation:
the unused values include the odd-indexed terms, hence can themselves be
enumerated in the model. The interval quotient is kept separate from the
permutation, so that equality of interval images is visible.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V}

/-- The permutation has an internal graph, not just a prescribed restriction
to an internal set. No choice principle is needed to enumerate the gaps. -/
theorem even_permutation (h : TransitiveZF M) {f : ℕ → ℕ} (mf : MapCode M f)
    (sm : StrictMono f) :
    ∃ π : Equiv.Perm ℕ, MapCode M π ∧ ∀ i, π (i+i) = f (i+i) := by
  let E := range (fun i => f (i+i))
  have me : E ∈ reals M := by
    have i := (first M 1).num h
    exact Diagonal.range_mem h (apply_number h mf (plus h i i))
  have inf : Eᶜ.Infinite := by
    have inj : Function.Injective (fun i : ℕ => f (i+i+1)) := by
      intro i j e
      have := sm.injective (show f (i+i+1) = f (j+j+1) from e)
      omega
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩ ⟨j,e⟩
    have := sm.injective (show f (j+j) = f (i+i+1) from e)
    omega
  obtain ⟨s,ms,ss,rs⟩ := enumerate_real h (compl_mem_reals h me) inf
  have gap (i : ℕ) : s i ∉ E := show s i ∈ Eᶜ from rs ▸ mem_range_self i
  let R (n y : ℕ) := ∃ i : ℕ, (n = i+i ∧ f n = y) ∨ (n = i+i+1 ∧ s i = y)
  have dr : Diagonal.BinaryTest M R := by
    intro k n y hn hy
    unfold R
    apply exNat h
    have i := (first M k).num h
    have j := plus h i i
    exact ((eqNat hn.lift j).and (eqNat (apply_number h mf hn.lift) hy.lift)).or
      ((eqNat hn.lift (j.succ h)).and (eqNat (apply_number h ms i) hy.lift))
  have ex (n : ℕ) : ∃ y, R n y := by
    by_cases e : n = n/2 + n/2
    · exact ⟨f n,n/2,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨s (n/2),n/2,Or.inr ⟨by omega,rfl⟩⟩
  let g := Diagonal.pick ex
  have mg : MapCode M g :=
    omegaGraph_of_term h (Diagonal.least h dr ex ((first M 0).num h))
  have spec (n) : R n (g n) := Diagonal.pick_spec ex n
  have ev (i : ℕ) : g (i+i) = f (i+i) := by
    obtain ⟨j,⟨_,e⟩|⟨e,_⟩⟩ := spec (i+i)
    · exact e.symm
    · omega
  have od (i : ℕ) : g (i+i+1) = s i := by
    obtain ⟨j,⟨e,_⟩|⟨e,e'⟩⟩ := spec (i+i+1)
    · omega
    · rw [← e',show j = i by omega]
  have inj : Function.Injective g := by
    intro n m e
    obtain ⟨i,⟨rfl,_⟩|⟨rfl,_⟩⟩ := spec n <;>
      obtain ⟨j,⟨rfl,_⟩|⟨rfl,_⟩⟩ := spec m
    · exact sm.injective ((ev i).symm.trans (e.trans (ev j)))
    · exact (gap j ⟨i,(ev i).symm.trans (e.trans (od j))⟩).elim
    · exact (gap i ⟨j,(ev j).symm.trans (e.symm.trans (od i))⟩).elim
    · rw [ss.injective ((od i).symm.trans (e.trans (od j)))]
  have sur : Function.Surjective g := by
    intro y
    by_cases he : y ∈ E
    · obtain ⟨i,rfl⟩ := he
      exact ⟨_,ev i⟩
    · obtain ⟨i,rfl⟩ := show y ∈ range s from rs.symm ▸ (show y ∈ Eᶜ from he)
      exact ⟨_,od i⟩
  exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,mg,ev⟩

/-- Below any reservoir forcing a free family, there is an internal monotone
finite-to-one quotient giving equal images, and an internal permutation of
its labels giving a retraction onto the generic ultrafilter. -/
theorem interval_recovery (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hr : RamseyDomain M) (hu : UniformDomain M) {x : V} (hx : x ∈ M)
    {A : Set ℕ} (ma : A ∈ reals M) (ai : A.Infinite)
    (hf : ∀ G, Generic G → A ∈ genericFamily G → Mixed.FreeOn (reals M) (readFamily h x G)) :
    ∃ r ∈ reals M, r ⊆ A ∧ r.Infinite ∧ ∃ (k : ℕ → ℕ) (π : Equiv.Perm ℕ),
      MapCode M k ∧ Monotone k ∧ Function.Surjective k ∧ (∀ i, {n | k n = i}.Finite) ∧
      MapCode M π ∧ MapCode M (π ∘ k) ∧ Function.Surjective (π ∘ k) ∧
      (∀ i, {n | (π ∘ k) n = i}.Finite) ∧ (∀ n ∈ r, (π ∘ k) n = n) ∧
      ∀ G, Generic G → r ∈ genericFamily G →
        Projection M (readFamily h x G) (genericFamily G) (π ∘ k) ∧
        ∀ C ∈ reals M, k ⁻¹' C ∈ readFamily h x G ↔ k ⁻¹' C ∈ genericFamily G := by
  obtain ⟨D,md,da,di,ct⟩ := ramsey_contact h hm hc hr hu hx A ma ai hf
  obtain ⟨Y,my,yd,yi,g,mg,_,fg,geq⟩ := scatter_surjective h hc md di
  obtain ⟨f,mf,inside,sep⟩ := Blocks.chain h hc mg mg fg fg ⟨Y,my,yi⟩
  have sm : StrictMono f := fun i j hij => sep i j hij _ _ (.inl rfl) (.inl rfl)
  obtain ⟨k,mk,mono,decode⟩ := Blocks.decoder h mg mg mf sm sep
  have ret (i : ℕ) : k (f i) = i := decode _ _ (.inl rfl)
  have sur : Function.Surjective k := fun i => ⟨_,ret i⟩
  have fin (i : ℕ) : {n | k n = i}.Finite := by
    apply (finite_Iio (f (i+1))).subset
    intro n hn
    change n < f (i+1)
    apply lt_of_not_ge
    intro e
    have le := mono e
    rw [ret,show k n = i from hn] at le
    exact (Nat.not_succ_le_self i) le
  obtain ⟨π,mπ,onEven⟩ := even_permutation h mf sm
  have mcomp : MapCode M (π ∘ k) :=
    omegaGraph_of_term h (apply_number h (f := π) mπ (apply_number h mk ((first M 0).num h)))
  let r := range (fun i => f (i+i))
  have mr : r ∈ reals M := by
    have i := (first M 1).num h
    exact Diagonal.range_mem h (apply_number h mf (plus h i i))
  have ri : r.Infinite := by
    apply infinite_range_of_injective
    intro i j e
    have := sm.injective (show f (i+i) = f (j+j) from e)
    omega
  have ry : r ⊆ Y := by
    rintro _ ⟨i,rfl⟩
    exact inside (mem_range_self _)
  have fix (n) (hn : n ∈ r) : (π ∘ k) n = n := by
    obtain ⟨i,rfl⟩ := hn
    rw [Function.comp_apply,ret,onEven]
  have agrees : ∀ i ∈ r, ∀ j, Words.band D i j → (π ∘ k) j = i := by
    rintro _ ⟨i,rfl⟩ j hj
    have eq := geq _ (ry (mem_range_self i)) j hj
    rw [Function.comp_apply,decode j (i+i) (.inr (.inl eq)),onEven]
  have ra := ry.trans (yd.trans da)
  refine ⟨r,mr,ra,ri,k,π,mk,mono,sur,fin,mπ,mcomp,π.surjective.comp sur,?_,fix,?_⟩
  · intro i
    exact (fin (π.symm i)).subset fun n hn =>
      π.injective ((show π (k n) = i from hn).trans (π.apply_symm_apply i).symm)
  · intro G hG hR
    have b := hG.free h
    have proj := ct.project (ry.trans yd) mcomp agrees hG hR (hf _ hG (b.upward hR ma ra))
    refine ⟨proj,fun C mc => ?_⟩
    have mi := image_real h mπ mc
    have e := proj _ mi
    rw [preimage_comp,preimage_image_eq _ π.injective] at e
    rw [e]
    constructor
    · intro hc'
      apply b.upward (b.inter hR hc') (preimage_real h mk mc)
      intro n hn
      change k n ∈ C
      apply π.injective.mem_set_image.mp
      change (π ∘ k) n ∈ π '' C
      rw [fix n hn.1]
      exact hn.2
    · intro hc'
      apply b.upward (b.inter hR hc') mi
      exact fun n hn => ⟨k n,hn.2,fix n hn.1⟩

end Idempotent_Ultrafilters.Universe
