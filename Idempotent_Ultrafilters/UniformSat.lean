module

public import Idempotent_Ultrafilters.UniformSatRule

/-!
# Correctness of uniform satisfaction for bounded domains

The syntax codes consist solely of ordered pairs and finite ordinals.
A finite certificate is assembled by taking unions of the certificates
for the children and adjoining one new entry. Entries need not be unique:
structural induction forces every certified entry at a genuine code to
give the same truth value on every assignment of the required arity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Bounded

open ForcingName

variable {M : Set V} {W S R r T : V} {n : ℕ}

/-- Hereditarily finite tags, generated using only finite ordinals and pairing. -/
inductive Tag : V → Prop
  | number (i : ℕ) : Tag (nat i)
  | pair {x y : V} (hx : Tag x) (hy : Tag y) : Tag (ZFSet.pair x y)

theorem Tag.mem (ht : Tag r) (h : TransitiveZF M) : r ∈ M := by
  induction ht with
  | number i => exact nat_mem_model h i
  | pair _ _ ih jh => exact ordered_mem h ih jh

theorem Tag.node {i j : V} (p : ℕ) (hi : Tag i) (hj : Tag j) : Tag (tag p i j) :=
  .pair (.number p) (.pair hi hj)

noncomputable def code : {n : ℕ} → Formula n → V
  | _, .eq i j => tag 0 (nat i.val) (nat j.val)
  | _, .mem i j => tag 1 (nat i.val) (nat j.val)
  | _, .neg φ => tag 2 (code φ) (nat 0)
  | _, .and φ ψ => tag 3 (code φ) (code ψ)
  | _, .ex φ => tag 4 (code φ) (nat 0)

theorem code_tag (φ : Formula n) : Tag (code φ) := by
  induction φ with
  | eq i j => exact Tag.node 0 (.number i.val) (.number j.val)
  | mem i j => exact Tag.node 1 (.number i.val) (.number j.val)
  | neg _ ih => exact Tag.node 2 ih (.number 0)
  | and _ _ ih jh => exact Tag.node 3 ih jh
  | ex _ ih => exact Tag.node 4 ih (.number 0)

theorem Rule.mono (hr : Rule M W S r T) (e : S ⊆ R) : Rule M W R r T := by
  obtain ⟨i,hi,j,hj,U,hu,Y,hy,b⟩ := hr
  refine ⟨i,hi,j,hj,U,hu,Y,hy,?_⟩
  rcases b with a | a | ⟨a,p,z⟩ | ⟨a,p,q,z⟩ | ⟨a,p,z⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl ⟨a,e p,z⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,e p,e q,z⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,e p,z⟩)))

theorem empty : Certificate M W ∅ := fun _ _ _ _ he => by simp at he

theorem Certificate.union (hs : Certificate M W S) (hr : Certificate M W R) :
    Certificate M W (S ∪ R) := by
  intro i hi u hu e
  rcases ZFSet.mem_union.mp e with he|he
  · exact (hs _ hi _ hu he).mono fun _ h => ZFSet.mem_union.mpr (Or.inl h)
  · exact (hr _ hi _ hu he).mono fun _ h => ZFSet.mem_union.mpr (Or.inr h)

theorem Certificate.extend (hs : Certificate M W S) (hr : Rule M W S r T) :
    Certificate M W (insert (ZFSet.pair r T) S) := by
  intro i hi u hu e
  have sub : S ⊆ insert (ZFSet.pair r T) S :=
    fun _ h => ZFSet.mem_insert_iff.mpr (Or.inr h)
  rcases ZFSet.mem_insert_iff.mp e with he | he
  · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact hr.mono sub
  · exact (hs _ hi _ hu he).mono sub

def Certified (M : Set V) (W r : V) :=
  ∃ S ∈ M, Certificate M W S ∧ ∃ T ∈ M, ZFSet.pair r T ∈ S

theorem assemble (h : TransitiveZF M) (hw : W ∈ M) (hs : S ∈ M)
    (cert : Certificate M W S) (hr : r ∈ M) (P : V → Prop)
    (hp : Definable M (fun v : Env 1 => P (v 0)))
    (step : ∀ T : V, Judges M W T P → Rule M W S r T) : Certified M W r := by
  obtain ⟨T,ht,he⟩ := judges_exist h hw hp
  exact ⟨_,insert_mem h (ordered_mem h hr ht) hs,cert.extend (step T he),
    T,ht,ZFSet.mem_insert_iff.mpr (Or.inl rfl)⟩

theorem code_certified (h : TransitiveZF M) (hw : W ∈ M) (φ : Formula n) :
    Certified M W (code φ) := by
  have hr := (code_tag φ).mem h
  have z := first M 0
  have w := Term.param (n := 1) hw
  induction φ with
  | eq i j =>
    have a := nat_mem_model h i.val
    have b := nat_mem_model h j.val
    apply assemble h hw h.empty empty hr (EqualAt W (nat i.val) (nat j.val))
      (equal_def h w (Term.param a) (Term.param b) z)
    exact fun _ e => ⟨_,a,_,b,_,h.empty,_,h.empty,Or.inl ⟨rfl,e⟩⟩
  | mem i j =>
    have a := nat_mem_model h i.val
    have b := nat_mem_model h j.val
    apply assemble h hw h.empty empty hr (MemberAt W (nat i.val) (nat j.val))
      (member_def h w (Term.param a) (Term.param b) z)
    exact fun _ e => ⟨_,a,_,b,_,h.empty,_,h.empty,Or.inr (Or.inl ⟨rfl,e⟩)⟩
  | neg ψ ih =>
    have a := (code_tag ψ).mem h
    obtain ⟨S,hs,cert,U,hu,p⟩ := ih a
    apply assemble h hw hs cert hr (fun s => s ∉ U) (z.mem (Term.param hu)).neg
    exact fun _ e => ⟨_,a,_,nat_mem_model h 0,_,hu,_,h.empty,
      Or.inr (Or.inr (Or.inl ⟨rfl,p,e⟩))⟩
  | and ψ χ ih jh =>
    have a := (code_tag ψ).mem h
    have b := (code_tag χ).mem h
    obtain ⟨S,hs,cs,U,hu,p⟩ := ih a
    obtain ⟨R,hr',cr,Y,hy,q⟩ := jh b
    have hsr := h.unions _ (h.pairing _ hs _ hr')
    rw [ZFSet.sUnion_pair] at hsr
    apply assemble h hw hsr (cs.union cr) hr (fun s => s ∈ U ∧ s ∈ Y)
      ((z.mem (Term.param hu)).and (z.mem (Term.param hy)))
    exact fun _ e => ⟨_,a,_,b,_,hu,_,hy,Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl,ZFSet.mem_union.mpr (Or.inl p),ZFSet.mem_union.mpr (Or.inr q),e⟩)))⟩
  | ex ψ ih =>
    have a := (code_tag ψ).mem h
    obtain ⟨S,hs,cert,U,hu,p⟩ := ih a
    apply assemble h hw hs cert hr (Project M W U) (project_def h w (Term.param hu) z)
    exact fun _ e => ⟨_,a,_,nat_mem_model h 0,_,hu,_,h.empty,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,p,e⟩)))⟩

/-- The evaluator needs only closure under syntax codes and stack extension. -/
structure Evaluates (M : Set V) : Prop where
  natural : ∀ j, nat j ∈ M
  syntax_mem : ∀ {n} (φ : Formula n), code φ ∈ M
  extend : ∀ {W s x : V}, W ∈ M → s ∈ M → x ∈ W → ∃ t ∈ M, Stack W t ∧ Push M W s x t

theorem Evaluates.zf (h : TransitiveZF M) : Evaluates M :=
  ⟨nat_mem_model h,fun φ => (code_tag φ).mem h,
    fun hw hs hx => has_push h hw hs (h.transitive hw hx)⟩

theorem Evaluates.sound (h : Evaluates M) (hw : W ∈ M) (cert : Certificate M W S)
    (φ : Formula n) (ht : T ∈ M) (entry : ZFSet.pair (code φ) T ∈ S)
    {v : Env n} (hv : ∀ i, v i ∈ W) {s : V} (hs : s ∈ M) (hk : Stack W s)
    (hts : Tracks W s v) : s ∈ T ↔ φ.sat {z | z ∈ W} v := by
  have rule {d : ℕ} (ψ : Formula d) {U : V} (hu : U ∈ M)
      (e : ZFSet.pair (code ψ) U ∈ S) : Rule M W S (code ψ) U :=
    cert _ (h.syntax_mem ψ) _ hu e
  induction φ generalizing T s with
  | eq i j =>
    obtain ⟨a,_,b,_,U,_,Y,_,e⟩ := rule _ ht entry
    simp [code,Branch] at e
    obtain ⟨⟨rfl,rfl⟩,hj⟩ := e
    rw [hj s hs hk,Formula.sat]
    constructor
    · rintro ⟨z,hz,hi,hj'⟩
      exact ((hts i z hz).mp hi).symm.trans ((hts j z hz).mp hj')
    · exact fun he => ⟨v i,hv i,(hts i _ (hv i)).mpr rfl,(hts j _ (hv i)).mpr he⟩
  | mem i j =>
    obtain ⟨a,_,b,_,U,_,Y,_,e⟩ := rule _ ht entry
    simp [code,Branch] at e
    obtain ⟨⟨rfl,rfl⟩,hj⟩ := e
    rw [hj s hs hk,Formula.sat]
    constructor
    · rintro ⟨z,hz,u,hu,hi,hj',he⟩
      rwa [← (hts i z hz).mp hi,← (hts j u hu).mp hj']
    · exact fun he => ⟨v i,hv i,v j,hv j,(hts i _ (hv i)).mpr rfl,
        (hts j _ (hv j)).mpr rfl,he⟩
  | neg ψ ih =>
    obtain ⟨a,_,b,_,U,hu,Y,_,e⟩ := rule _ ht entry
    simp [code,Branch] at e
    obtain ⟨⟨rfl,rfl⟩,p,hj⟩ := e
    exact (hj s hs hk).trans (not_congr (ih hu p hv hs hk hts))
  | and ψ χ ih jh =>
    obtain ⟨a,_,b,_,U,hu,Y,hy,e⟩ := rule _ ht entry
    simp [code,Branch] at e
    obtain ⟨⟨rfl,rfl⟩,p,q,hj⟩ := e
    exact (hj s hs hk).trans (and_congr (ih hu p hv hs hk hts) (jh hy q hv hs hk hts))
  | ex ψ ih =>
    obtain ⟨a,_,b,_,U,hu,Y,_,e⟩ := rule _ ht entry
    simp [code,Branch] at e
    obtain ⟨⟨rfl,rfl⟩,p,hj⟩ := e
    rw [hj s hs hk,Formula.sat]
    have ext (x : V) (hx : x ∈ W) :=
      Definable.cons_mem (M := {z | z ∈ W}) (x := x) (v := v) hx hv
    constructor
    · rintro ⟨x,hx,t,ht',hk',hp,hit⟩
      exact ⟨x,hx,(ih hu p (ext x hx) ht' hk' (hp.tracks_of_nat h.natural hts)).mp hit⟩
    · rintro ⟨x,hx,hit⟩
      obtain ⟨t,ht',hk',hp⟩ := h.extend hw hs hx
      exact ⟨x,hx,t,ht',hk',hp,(ih hu p (ext x hx) ht' hk' (hp.tracks_of_nat h.natural hts)).mpr hit⟩

theorem sound (h : TransitiveZF M) (hw : W ∈ M) (cert : Certificate M W S)
    (φ : Formula n) (ht : T ∈ M) (entry : ZFSet.pair (code φ) T ∈ S)
    {v : Env n} (hv : ∀ i, v i ∈ W) {s : V} (hs : s ∈ M) (hk : Stack W s)
    (hts : Tracks W s v) : s ∈ T ↔ φ.sat {z | z ∈ W} v :=
  (Evaluates.zf h).sound hw cert φ ht entry hv hs hk hts

end Idempotent_Ultrafilters.Universe.Bounded

namespace Idempotent_Ultrafilters.Universe

open ForcingName Bounded

variable {M : Set V}

/-- The code is independent of both the interpreting universe and the local domain. -/
theorem localTruth_iff (h : TransitiveZF M) (φ : Formula 2)
    {W x a : V} (hw : W ∈ M) (hx : x ∈ W) (ha : a ∈ W) :
    localTruth M (code φ) W x a ↔ φ.sat {z | z ∈ W} (Fin.cons x (fun _ : Fin 1 => a)) := by
  have hv : ∀ i, args a x i ∈ W :=
    Definable.cons_mem (M := {z | z ∈ W}) (x := x) (v := fun _ : Fin 1 => a) hx (fun _ => ha)
  constructor
  · rintro ⟨S,_,hc,T,ht,p,s,hs,hk,he,hm⟩
    exact (sound h hw hc φ ht p hv hs hk (start_iff.mp he)).mp hm
  · intro he
    obtain ⟨S,hS,hc,T,ht,p⟩ := code_certified h hw φ
    obtain ⟨s,hs,hk,hs'⟩ := has_start h hw (h.transitive hw hx) (h.transitive hw ha)
    exact ⟨S,hS,hc,T,ht,p,s,hs,hk,hs',(sound h hw hc φ ht p hv hs hk (start_iff.mp hs')).mpr he⟩

theorem localTruth_code (h : TransitiveZF M) (φ : Formula 2) :
    ∃ r ∈ M, ∀ W ∈ M, ∀ x ∈ W, ∀ a ∈ W,
      localTruth M r W x a ↔ φ.sat {z | z ∈ W} (Fin.cons x (fun _ : Fin 1 => a)) :=
  ⟨code φ,(code_tag φ).mem h,fun _ hw _ hx _ ha => localTruth_iff h φ hw hx ha⟩

theorem localTruth_tag (φ : Formula 2) :
    ∃ r : V, Tag r ∧ ∀ N : Set V, TransitiveZF N → ∀ W ∈ N, ∀ x ∈ W, ∀ a ∈ W,
      localTruth N r W x a ↔ φ.sat {z | z ∈ W} (Fin.cons x (fun _ : Fin 1 => a)) :=
  ⟨code φ,code_tag φ,fun _ h _ hw _ hx _ ha => localTruth_iff h φ hw hx ha⟩

end Idempotent_Ultrafilters.Universe
