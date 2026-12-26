module

public import Idempotent_Ultrafilters.UniverseAbstract
public import Idempotent_Ultrafilters.UniverseGraphs

/-!
# An internal maximality principle for inclusion

The chain hypothesis is imposed only on chains which belong to the
transitive universe. A choice graph on the internal subsets of A gives
a progressive map if there is no maximal element. Its least tower is
obtained by separation. A cut argument shows that the tower is itself
a chain, so that its union gives a contradiction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

/-- A choice graph selecting an element of each nonempty internal subset
of the given set. It need not act on any external subsets. -/
def Picks (M : Set V) : Prop :=
  ∀ A ∈ M, ∃ f ∈ M, Functional f ∧
    ∀ x ∈ M, x ⊆ A → (∃ y, y ∈ x) → applyGraph f x ∈ x

variable {M : Set V} {k : ℕ} {x y : Env k → V}

namespace Tower

def Chain (C : V) := ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a

def Closed (M : Set V) (a : V) (f : V → V) (T : V) :=
  a ∈ T ∧ (∀ x ∈ T, f x ∈ T) ∧
  ∀ C ∈ M, C ⊆ T → (∃ x, x ∈ C) → Chain C → ZFSet.sUnion C ∈ T

def Extreme (f : V → V) (T x : V) :=
  ∀ y ∈ T, y ⊆ x → ¬ x ⊆ y → f y ⊆ x

/-- Uniformity in the input variable, at every finite arity. -/
def Map (M : Set V) (f : V → V) : Prop :=
  ∀ {k : ℕ} {x : Env k → V}, Term M x → Term M (fun v => f (x v))

theorem sub (h : TransitiveZF M) (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => x v ⊆ y v) := by
  let z := first M k
  apply ((z.mem hx.weaken).imp (z.mem hy.weaken)).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun g _ hz => g _ (h.transitive (hx.closed _ hv) hz) hz,fun g _ _ hz => g hz⟩

theorem ball (h : TransitiveZF M) (hx : Term M x) (P : Env k → V → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Definable M (fun v => ∀ z ∈ x v, P v z) := by
  apply (((first M k).mem hx.weaken).imp hp).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun g z hz => g z (h.transitive (hx.closed _ hv) hz) hz,fun g z _ => g z⟩

theorem bex (h : TransitiveZF M) (hx : Term M x) (P : Env k → V → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Definable M (fun v => ∃ z ∈ x v, P v z) := by
  apply (((first M k).mem hx.weaken).and hp).ex.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨z,_,hz,g⟩ => ⟨z,hz,g⟩,fun ⟨z,hz,g⟩ => ⟨z,h.transitive (hx.closed _ hv) hz,hz,g⟩⟩

theorem nonempty (h : TransitiveZF M) (hx : Term M x) :
    Definable M (fun v => ∃ z, z ∈ x v) := by
  apply ((first M k).mem hx.weaken).ex.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun ⟨z,_,hz⟩ => ⟨z,hz⟩,fun ⟨z,hz⟩ => ⟨z,h.transitive (hx.closed _ hv) hz,hz⟩⟩

theorem chain (h : TransitiveZF M) (hx : Term M x) :
    Definable M (fun v => Chain (x v)) := by
  unfold Chain
  apply ball h hx
  apply ball h hx.weaken
  let a := (first M k).weaken
  let b := first M (k+1)
  exact (sub h a b).or (sub h b a)

theorem unionTerm (h : TransitiveZF M) (hx : Term M x) :
    Term M (fun v => ZFSet.sUnion (x v)) := by
  have hm (v) (hv : ∀ i, v i ∈ M) := h.unions _ (hx.closed v hv)
  apply Term.of_graph hm
  let z := first M (k+1)
  have he := bex h hx.weaken.weaken (fun v y => v 0 ∈ y)
    (z.weaken.mem (first M (k+2)))
  apply ((z.mem (first M k).weaken).iff he).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun hg => h.extensionality (hv 0) (hm (drop v) (fun i => hv i.succ))
    (fun y hy => (hg y hy).trans ZFSet.mem_sUnion.symm),
    fun hg y _ => by rw [hg]; exact ZFSet.mem_sUnion⟩

variable {a A T : V} {f : V → V}

noncomputable def greater (A x : V) := ZFSet.sep (fun y => x ⊆ y ∧ ¬ y ⊆ x) A

theorem greaterMap (h : TransitiveZF M) (ha : A ∈ M) : Map M (greater A) := by
  intro k x hx
  have hm (v) (hv : ∀ i, v i ∈ M) : greater A (x v) ∈ M := by
    let z := first M k
    obtain ⟨y,hy,he⟩ := ((sub h hx.weaken z).and (sub h z hx.weaken).neg).slice h ha hv
    have eq : greater A (x v) = y := by
      ext b
      simp only [he,greater,ZFSet.mem_sep,drop_cons,Fin.cons_zero]
    rwa [eq]
  apply Term.of_graph hm
  let z := first M (k+1)
  have hs := (sub h hx.weaken.weaken z).and (sub h z hx.weaken.weaken).neg
  apply ((z.mem (first M k).weaken).iff ((z.mem (Term.param ha)).and hs)).all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨fun hg => h.extensionality (hv 0) (hm (drop v) (fun i => hv i.succ))
    (fun y hy => by rw [greater,ZFSet.mem_sep]; exact hg y hy),
    fun hg y _ => by rw [hg,greater,ZFSet.mem_sep]; rfl⟩

theorem closed (h : TransitiveZF M) (ha : a ∈ M) (hf : Map M f) (hx : Term M x) :
    Definable M (fun v => Closed M a f (x v)) := by
  unfold Closed
  apply Definable.and ((Term.param ha).mem hx)
  apply Definable.and (ball h hx _ ((hf (first M k)).mem hx.weaken))
  let c := first M k
  have hc := (sub h c hx.weaken).imp ((nonempty h c).imp
    ((chain h c).imp ((unionTerm h c).mem hx.weaken)))
  apply hc.all.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero]

/-- Least closed subset, quantified over internal sets only. -/
structure Least (M : Set V) (a A T : V) (f : V → V) : Prop where
  internal : T ∈ M
  subset : T ⊆ A
  closed : Closed M a f T
  le : ∀ U ∈ M, Closed M a f U → T ⊆ U

theorem least (h : TransitiveZF M) (ha : a ∈ M) (hA : A ∈ M) (hf : Map M f)
    (hcl : Closed M a f A) : ∃ T, Least M a A T f := by
  let t := first M 1
  have p := ((closed h ha hf t).imp ((first M 0).weaken.mem t)).all
  obtain ⟨T,hT,he⟩ := p.separate h hA
  have ht (z : V) : z ∈ T ↔ z ∈ A ∧ ∀ U ∈ M, Closed M a f U → z ∈ U := by
    simpa only [drop_cons,Fin.cons_zero] using he z
  have hsub : T ⊆ A := fun z hz => ((ht z).mp hz).1
  have hl (U) (hu : U ∈ M) (huc : Closed M a f U) : T ⊆ U :=
    fun z hz => ((ht z).mp hz).2 U hu huc
  refine ⟨T,hT,hsub,⟨(ht a).mpr ⟨hcl.1,fun _ _ g => g.1⟩,?_,?_⟩,hl⟩
  · intro z hz
    exact (ht _).mpr ⟨hcl.2.1 z (hsub hz),fun U hu g => g.2.1 _ (hl U hu g hz)⟩
  · intro C hc hs hn hh
    exact (ht _).mpr ⟨hcl.2.2 C hc (subset_trans hs hsub) hn hh,
      fun U hu g => g.2.2 C hc (subset_trans hs (hl U hu g)) hn hh⟩

theorem sub_union {x C : V} (hx : x ∈ C) : x ⊆ ZFSet.sUnion C :=
  fun _ hz => ZFSet.mem_sUnion_of_mem hz hx

theorem union_sub {x C : V} (h : ∀ y ∈ C, y ⊆ x) : ZFSet.sUnion C ⊆ x := by
  intro z hz
  obtain ⟨y,hy,he⟩ := ZFSet.mem_sUnion.mp hz
  exact h _ hy he

namespace Least

variable (t : Least M a A T f) (h : TransitiveZF M)

/-- Induction over the least tower only needs separation for the specific
property being proved, not closure under arbitrary external subclasses. -/
theorem induct (t : Least M a A T f) (h : TransitiveZF M) (P : V → Prop)
    (hp : Definable M (fun v : Env 1 => P (v 0))) (hb : P a)
    (hs : ∀ x ∈ T, P x → P (f x))
    (hu : ∀ C ∈ M, C ⊆ T → (∃ z, z ∈ C) → Chain C →
      (∀ z ∈ C, P z) → P (ZFSet.sUnion C)) :
    ∀ x ∈ T, P x := by
  obtain ⟨U,hU,he⟩ := hp.separate h t.internal
  have hl : Closed M a f U := by
    refine ⟨(he _).mpr ⟨t.closed.1,hb⟩,?_,?_⟩
    · intro x hx
      obtain ⟨hx,hp'⟩ := (he _).mp hx
      exact (he _).mpr ⟨t.closed.2.1 _ hx,hs x hx hp'⟩
    · intro C hc hsub hn hh
      have ht : C ⊆ T := fun z hz => ((he z).mp (hsub hz)).1
      exact (he _).mpr ⟨t.closed.2.2 C hc ht hn hh,hu C hc ht hn hh
        (fun z hz => ((he z).mp (hsub hz)).2)⟩
  exact fun x hx => ((he x).mp (t.le U hU hl hx)).2

variable (inc : ∀ x ∈ T, x ⊆ f x)

include t h inc

theorem base : ∀ x ∈ T, a ⊆ x := by
  have ha := h.transitive t.internal t.closed.1
  apply t.induct h (fun x => a ⊆ x) (sub h (Term.param ha) (first M 0))
  · exact subset_refl _
  · exact fun y hy e => subset_trans e (inc y hy)
  · rintro C _ _ ⟨z,hz⟩ _ he
    exact subset_trans (he z hz) (sub_union hz)

/-- At an extreme point the tower cannot penetrate the interval between
the point and its chosen successor. -/
theorem cut {x : V} (hx : x ∈ T) (he : Extreme f T x) :
    ∀ y ∈ T, y ⊆ x ∨ f x ⊆ y := by
  let y := first M 0
  have hm := h.transitive t.internal hx
  have hn := h.transitive t.internal (t.closed.2.1 _ hx)
  apply t.induct h (fun z => z ⊆ x ∨ f x ⊆ z)
    ((sub h y (Term.param hm)).or (sub h (Term.param hn) y))
  · exact .inl (t.base h inc _ hx)
  · rintro z hz (hle|hge)
    · by_cases e : x ⊆ z
      · have hh := subset_antisymm hle e
        exact Or.inr (by rw [hh])
      · exact .inl (he z hz hle e)
    · exact .inr (subset_trans hge (inc z hz))
  · intro C _ _ _ _ hp
    by_cases e : ∀ z ∈ C, z ⊆ x
    · exact .inl (union_sub e)
    · push Not at e
      obtain ⟨z,hz,hnz⟩ := e
      exact .inr (subset_trans ((hp z hz).resolve_left hnz) (sub_union hz))

theorem extreme (hf : Map M f) : ∀ x ∈ T, Extreme f T x := by
  have hd : Definable M (fun v : Env 1 => Extreme f T (v 0)) := by
    unfold Extreme
    apply ball h (Term.param t.internal)
    let x := (first M 0).weaken
    let y := first M 1
    exact (sub h y x).imp ((sub h x y).neg.imp (sub h (hf y) x))
  apply t.induct h _ hd
  · exact fun y hy _ hn => (hn (t.base h inc _ hy)).elim
  · intro x hx he y hy _ hne
    have hle := (t.cut h inc hx he y hy).resolve_right hne
    by_cases e : x ⊆ y
    · rw [subset_antisymm hle e]
    · exact subset_trans (he y hy hle e) (inc x hx)
  · intro C _ hC _ _ hE x hx _ hn
    obtain ⟨y,hy,he⟩ : ∃ y ∈ C, ¬ y ⊆ x := by
      by_contra! hg
      exact hn (union_sub hg)
    have hs : ¬ f y ⊆ x := fun e => he (subset_trans (inc y (hC hy)) e)
    have hxy := (t.cut h inc (hC hy) (hE _ hy) x hx).resolve_right hs
    exact subset_trans (hE _ hy x hx hxy he) (sub_union hy)

theorem total (hf : Map M f) : Chain T := by
  intro x hx y hy
  rcases t.cut h inc hx (t.extreme h inc hf x hx) y hy with e | e
  · exact Or.inr e
  · exact Or.inl (subset_trans (inc x hx) e)

theorem fixed (hf : Map M f) : ∃ x ∈ A, f x ⊆ x := by
  have hm := t.closed.2.2 T t.internal (subset_refl _) ⟨a,t.closed.1⟩ (t.total h inc hf)
  exact ⟨_,t.subset hm,sub_union (t.closed.2.1 _ hm)⟩

end Least

end Tower

/-- The chain condition is relative to M; no external chain need have
an upper bound in A. Choice is used only for the subsets of A. -/
theorem inclusion_max {M : Set V} (h : TransitiveZF M) (hc : Picks M) {A : V}
    (ha : A ∈ M) (hne : ∃ x, x ∈ A)
    (hu : ∀ C ∈ M, C ⊆ A → (∃ x, x ∈ C) →
      (∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x) → ZFSet.sUnion C ∈ A) :
    ∃ x ∈ A, ∀ y ∈ A, x ⊆ y → y ⊆ x := by
  classical
  by_contra! hn
  obtain ⟨a,ha'⟩ := hne
  obtain ⟨g,hg,hfun,hpick⟩ := hc A ha
  let f := fun x => applyGraph g (Tower.greater A x)
  have hf : Tower.Map M f := by
    intro k x hx
    exact (Term.param hg).app (Tower.greaterMap h ha hx) h (fun _ _ => hfun)
  have hs (x : V) (hx : x ∈ A) : f x ∈ A ∧ x ⊆ f x ∧ ¬ f x ⊆ x := by
    have hm : Tower.greater A x ∈ M :=
      (Tower.greaterMap h ha (Term.param (n := 1) (h.transitive ha hx))).closed
        (fun _ => x) (fun _ => h.transitive ha hx)
    obtain ⟨y,hy,hle,hne'⟩ := hn x hx
    have hv : f x ∈ Tower.greater A x :=
      hpick _ hm (fun _ hz => (ZFSet.mem_sep.mp hz).1)
        ⟨y,ZFSet.mem_sep.mpr ⟨hy,hle,hne'⟩⟩
    exact ZFSet.mem_sep.mp hv
  have hcl : Tower.Closed M a f A := ⟨ha',fun x hx => (hs x hx).1,hu⟩
  obtain ⟨T,t⟩ := Tower.least h (h.transitive ha ha') ha hf hcl
  obtain ⟨x,hx,hfix⟩ := t.fixed h (fun y hy => (hs y (t.subset hy)).2.1) hf
  exact (hs x hx).2.2 hfix

end Idempotent_Ultrafilters.Universe
