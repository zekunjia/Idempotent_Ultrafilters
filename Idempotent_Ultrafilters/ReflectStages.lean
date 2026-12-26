module

public import Idempotent_Ultrafilters.ReflectBounds
public import Idempotent_Ultrafilters.UniverseFusion

/-!
# Closing a chain of internal layers under existential witnesses

Each step is the least certified cumulative layer containing the previous
stage and enough witnesses for every subformula. This gives a definable
successor operation, so the entire sequence belongs to the model even
without dependent choice.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Reflection

open ForcingName Hierarchy

variable {M : Set V} {n k : ℕ} {X Y Z : V}

def Witness (M : Set V) (φ : Formula (n+1)) (v : Env n) (y : V) :=
  φ.sat M (Fin.cons y v)

theorem witness_test (φ : Formula (n+1)) : Test M (Witness M φ) := by
  intro k v y hv hy
  exact sat_def φ (hv.cons hy)

/-- All existential subformulas with arguments in the input stage have
witnesses in the output stage whenever they have witnesses in the model. -/
def Ready (M : Set V) (X Y : V) : {n : ℕ} → Formula n → Prop
  | _, .eq _ _ | _, .mem _ _ => True
  | _, .neg a => Ready M X Y a
  | _, .and a b => Ready M X Y a ∧ Ready M X Y b
  | _, .ex a => Ready M X Y a ∧ Bounds M (Witness M a) X Y

theorem ready_def_of_bounds {N : Set V} {x y : Env k → V} (hx : Term M x)
    (test : ∀ {m : ℕ} (a : Formula (m+1)),
      Definable M (fun v => Bounds N (Witness N a) (x v) (y v))) (φ : Formula n) :
    Definable M (fun v => Ready N (x v) (y v) φ) := by
  induction φ with
  | eq | mem => exact (hx.eq hx).congr fun _ _ => by simp [Ready]
  | neg a ih => exact ih
  | and a b ih jh => exact ih.and jh
  | ex a ih => exact ih.and (test a)

theorem ready_def (h : TransitiveZF M) {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) (φ : Formula n) :
    Definable M (fun v => Ready M (x v) (y v) φ) :=
  ready_def_of_bounds hx (fun a => bounds_def h (witness_test a) hx hy) φ

theorem Ready.mono {φ : Formula n} (hr : Ready M X Y φ) (hs : Y ⊆ Z) :
    Ready M X Z φ := by
  induction φ with
  | eq | mem => trivial
  | neg a ih => exact ih hr
  | and a b ih jh => exact ⟨ih hr.1,jh hr.2⟩
  | ex a ih => exact ⟨ih hr.1,hr.2.mono hs⟩

theorem union_mem (h : TransitiveZF M) (hx : X ∈ M) (hy : Y ∈ M) : X ∪ Y ∈ M := by
  have hu := h.unions _ (h.pairing _ hx _ hy)
  rwa [ZFSet.sUnion_pair] at hu

theorem ready_exists_of_bounds {N : Set V} (h : TransitiveZF M)
    (supply : ∀ {m : ℕ} (a : Formula (m+1)),
      ∃ Y ∈ M, (∀ z ∈ Y, z ∈ N) ∧ Bounds N (Witness N a) X Y) (φ : Formula n) :
    ∃ Y ∈ M, (∀ z ∈ Y, z ∈ N) ∧ Ready N X Y φ := by
  have step {U T : V} (su : ∀ z ∈ U, z ∈ N) (st : ∀ z ∈ T, z ∈ N) :
      ∀ z ∈ U ∪ T, z ∈ N :=
    fun z e => (ZFSet.mem_union.mp e).elim (su z) (st z)
  induction φ with
  | eq | mem => exact ⟨∅,h.empty,fun _ e => (ZFSet.notMem_empty _ e).elim,trivial⟩
  | neg a ih => exact ih
  | and a b ih jh =>
    obtain ⟨Y,hy,sy,he⟩ := ih
    obtain ⟨Z,hz,sz,hf⟩ := jh
    exact ⟨_,union_mem h hy hz,step sy sz,he.mono (fun _ t => ZFSet.mem_union.mpr (Or.inl t)),
      hf.mono (fun _ t => ZFSet.mem_union.mpr (Or.inr t))⟩
  | ex a ih =>
    obtain ⟨Y,hy,sy,he⟩ := ih
    obtain ⟨Z,hz,sz,hf⟩ := supply a
    exact ⟨_,union_mem h hy hz,step sy sz,he.mono (fun _ t => ZFSet.mem_union.mpr (Or.inl t)),
      hf.mono (fun _ t => ZFSet.mem_union.mpr (Or.inr t))⟩

theorem ready_exists (h : TransitiveZF M) (hx : X ∈ M) (φ : Formula n) :
    ∃ Y ∈ M, Ready M X Y φ := by
  have supply {m : ℕ} (a : Formula (m+1)) :
      ∃ Y ∈ M, (∀ z ∈ Y, z ∈ M) ∧ Bounds M (Witness M a) X Y := by
    obtain ⟨Y,my,b⟩ := witnesses h (witness_test a) hx
    exact ⟨Y,my,fun _ e => h.transitive my e,b⟩
  obtain ⟨Y,my,_,ok⟩ := ready_exists_of_bounds h supply φ
  exact ⟨Y,my,ok⟩

def Next (M : Set V) (φ : Formula n) (X Y : V) := X ∈ Y ∧ Ready M X Y φ

theorem good_def (h : TransitiveZF M) {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) (φ : Formula n) :
    Definable M (fun v => Good M (Next M φ) (x v) (y v)) :=
  (layer_def hy).and ((hx.mem hy).and (ready_def h hx hy φ))

theorem next_def (h : TransitiveZF M) {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) (φ : Formula n) :
    Definable M (fun v => Least M (Next M φ) (x v) (y v)) := by
  unfold Least
  apply (good_def h hx hy φ).and
  apply allValue
  exact ((first M k).mem hy.weaken).imp (good_def h hx.weaken (first M k) φ).neg

theorem next_exists (h : TransitiveZF M) (hx : X ∈ M) (φ : Formula n) :
    ∃ Y, Least M (Next M φ) X Y := by
  obtain ⟨Z,hz,hr⟩ := ready_exists h hx φ
  obtain ⟨Y,hy,hp⟩ := bounded h (h.pairing _ hx _ hz)
  have hxy : X ∈ Y := hy.transitive h hp (ZFSet.mem_pair.mpr (Or.inl rfl))
  have hzy : Z ∈ Y := hy.transitive h hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact exists_least (X := Y) ⟨hy,hxy,hr.mono (fun _ ht => hy.transitive h hzy ht)⟩

theorem next_map (h : TransitiveZF M) (φ : Formula n) :
    ∃ F : V → V, Endomap M F ∧ ∀ X ∈ M, Layer M (F X) ∧ Next M φ X (F X) := by
  have ex (X : V) : ∃ Y, X ∈ M → Least M (Next M φ) X Y := by
    by_cases hx : X ∈ M
    · obtain ⟨Y,hy⟩ := next_exists h hx φ
      exact ⟨Y,fun _ => hy⟩
    · exact ⟨∅,fun hm => (hx hm).elim⟩
  choose F hf using ex
  refine ⟨F,?_,fun X hx => (hf X hx).1⟩
  intro k t ht
  apply Term.of_graph (fun v hv => (hf _ (ht.closed v hv)).1.1.mem h)
  apply (next_def h ht.weaken (first M k) φ).congr
  intro w hw
  have he := hf _ (ht.weaken.closed w hw)
  exact ⟨fun hy => Least.unique h hy he,fun eq => eq.symm ▸ he⟩

def Chain (M : Set V) (φ : Formula n) (s : ℕ → V) :=
  (∀ i, Layer M (s i)) ∧ ∀ i, Next M φ (s i) (s (i+1))

theorem chain_exists (h : TransitiveZF M) (φ : Formula n) {A : V} (ha : A ∈ M) :
    ∃ s : ℕ → V, ZFSet.range s ∈ M ∧ A ∈ s 0 ∧ Chain M φ s := by
  obtain ⟨X,hx,he⟩ := bounded h ha
  obtain ⟨F,hf,hh⟩ := next_map h φ
  let s : ℕ → V := Nat.rec X (fun _ x => F x)
  have graph : omegaGraph s ∈ M := orbit_mem h hf (hx.mem h) rfl (fun _ => rfl)
  have hl (i) : Layer M (s i) := by
    induction i with
    | zero => exact hx
    | succ i ih => exact (hh _ (ih.mem h)).1
  exact ⟨s,Fusion.range_mem h graph,he,hl,fun i => (hh _ ((hl i).mem h)).2⟩

end Idempotent_Ultrafilters.Universe.Reflection
