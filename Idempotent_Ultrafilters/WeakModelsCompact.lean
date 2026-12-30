module

public import Idempotent_Ultrafilters.LambdaCompleteness

/-! # Finitary consequences of a scheme of closed equations

At each extension, consistency is preserved even after adjoining any
finite portion of the scheme. A positive decision or a refutation of a
witness request may require adjoining such a finite portion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

namespace AliasBackground

variable {Γ : Ctx} {σ : Ty} {rules : ArithmeticRules} {T : Form [] → Prop}

def voidSub (Γ : Ctx) : Subst [] Γ := fun v => nomatch v

def cast (Γ : Ctx) (p : Form []) : Form Γ := p.subst (voidSub Γ)

theorem up_cast (L : List (Form [])) (Γ : Ctx) (σ : Ty) :
    up (L.map (cast Γ)) σ = L.map (cast (σ :: Γ)) := by
  simp only [up,List.map_map,Function.comp_def,cast,Form.wk,Form.subst_subst]
  apply List.map_congr_left
  intro q _
  congr 1
  funext _ i
  exact nomatch i

def HoldsOut (rules : ArithmeticRules) (T : Form [] → Prop) (H : List (Form Γ)) : Prop :=
  ∀ L : List (Form []), (∀ q ∈ L, T q) → ¬ Proof false (H ++ L.map (cast Γ)) .bot rules

theorem HoldsOut.safe {H : List (Form Γ)} (h : HoldsOut rules T H) :
    ¬ Proof false H .bot rules := by
  simpa only [List.map_nil,List.append_nil] using h [] (by simp)

theorem HoldsOut.adjoin {H : List (Form Γ)} (h : HoldsOut rules T H)
    (L : List (Form [])) (hl : ∀ q ∈ L, T q) : HoldsOut rules T (H ++ L.map (cast Γ)) := by
  intro J hj
  have d := h (L ++ J) (List.forall_mem_append.mpr ⟨hl,hj⟩)
  rwa [List.map_append,← List.append_assoc] at d

theorem decide_more {H : List (Form Γ)} (h : HoldsOut rules T H) (p : Form Γ) :
    ∃ J, H ⊆ J ∧ HoldsOut rules T J ∧ (allLogic rules).Decides J p := by
  by_cases s : HoldsOut rules T (p.neg :: H)
  · exact ⟨_,List.subset_cons_of_subset _ (List.Subset.refl _),s,.inr first⟩
  unfold HoldsOut at s
  push Not at s
  obtain ⟨L,hl,d⟩ := s
  exact ⟨_,List.subset_append_left _ _,h.adjoin L hl,.inl (.classical d)⟩

theorem answer_more {H : List (Form Γ)} (h : HoldsOut rules T H) (p : Form (σ :: Γ)) :
    HoldsOut rules T (p :: up H σ) ∨
    ∃ J, H ⊆ J ∧ HoldsOut rules T J ∧ Proof false J (Form.ex σ p).neg rules := by
  by_cases s : HoldsOut rules T (p :: up H σ)
  · exact .inl s
  unfold HoldsOut at s
  push Not at s
  obtain ⟨L,hl,d⟩ := s
  right
  refine ⟨_,List.subset_append_left _ _,h.adjoin L hl,?_⟩
  by_contra no
  apply answer_one (S := allLogic rules) trivial p no
  rw [show up (H ++ L.map (cast Γ)) σ = up H σ ++ up (L.map (cast Γ)) σ
    by simp only [up,List.map_append],up_cast]
  exact d

abbrev Node (rules : ArithmeticRules) (T : Form [] → Prop) :=
  {W : World (allLogic rules) // HoldsOut rules T W.hyp}

abbrev node {H : List (Form Γ)} (s : HoldsOut rules T H) : Node rules T :=
  ⟨⟨Γ,H,s.safe⟩,s⟩

theorem service (W : Node rules T) (r : Request) :
    ∃ U : Node rules T, Nonempty (Extends W.val U.val) ∧ Serves U.val r := by
  rcases r with ⟨Γ,p⟩|⟨Γ,t,p⟩
  · by_cases a : Nonempty (Suffix Γ W.val.ctx)
    · obtain ⟨i⟩ := a
      obtain ⟨L,sub,s,d⟩ := decide_more W.property (p.subst i.sub)
      refine ⟨node s,⟨⟨.refl,?_⟩⟩,?_⟩
      · intro q hq
        simpa only [Suffix.sub,Form.subst_id] using sub hq
      · intro j
        exact Subsingleton.elim i j ▸ d
    exact ⟨W,⟨.refl _⟩,fun i => (a ⟨i⟩).elim⟩
  by_cases a : Nonempty (Suffix Γ W.val.ctx)
  · obtain ⟨i⟩ := a
    let q := p.subst (Subst.lift i.sub)
    rcases answer_more W.property q with s|⟨L,sub,s,d⟩
    · let j : Suffix W.val.ctx (t::W.val.ctx) := .add .refl t
      refine ⟨node s,⟨⟨j,?_⟩⟩,?_⟩
      · intro u hu
        simp only [j,Suffix.sub,Term.wk,Term.rename]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem
          (f := fun u : Form W.val.ctx => u.wk (τ := t)) hu)
      · intro _ u
        rw [Subsingleton.elim u (i.trans j),← lift_comp]
        simp only [j,Suffix.sub,Term.wk,Term.rename]
        exact answer_fresh (allLogic rules) q W.val.hyp
    refine ⟨node s,⟨⟨.refl,?_⟩⟩,fun _ j => .inl ?_⟩
    · intro u hu
      simpa only [Suffix.sub,Form.subst_id] using sub hu
    rw [Subsingleton.elim j i]
    exact d
  exact ⟨W,⟨.refl _⟩,fun _ i => (a ⟨i⟩).elim⟩

theorem chain (W : Node rules T) :
    ∃ C : Chain rules, C.stage 0 = W.val ∧ ∀ n, HoldsOut rules T (C.stage n).hyp := by
  obtain ⟨requests,fair⟩ := issue
  choose nextStage step using service (rules := rules) (T := T)
  let a : ℕ → Node rules T := Nat.rec W (fun i w => nextStage w (requests i))
  have extend {i j} (h : i ≤ j) : Nonempty (Extends (a i).val (a j).val) := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨.refl _⟩
    | succ j _ ih => exact ⟨ih.some.trans (step (a j) (requests j)).1.some⟩
  refine ⟨⟨fun i => (a i).val,fun h => (extend h).some,?_⟩,rfl,fun n => (a n).property⟩
  intro r n
  obtain ⟨j,hj,rfl⟩ := fair r n
  exact ⟨j+1,hj.trans (Nat.le_succ _),(step (a j) (requests j)).2⟩

theorem background {C : Chain rules} (e : Assignment C.tower [])
    (h : ∀ n, HoldsOut rules T (C.stage n).hyp) {p : Form []} (a : T p) :
    C.Holds e p := by
  apply (Chain.decision e p).resolve_right
  intro d
  obtain ⟨n,hn⟩ := d.exists
  apply h n [p] (by simpa)
  have g : p.subst (e.atStage n) = cast (C.tower.ctx n) p := by
    unfold cast
    congr 1
    funext _ i
    exact nomatch i
  change C.At n (p.subst (e.atStage n)).neg at hn
  rw [g] at hn
  exact .mp (hn.mono (List.subset_append_left _ _))
    (.hyp (List.mem_append_right _ (List.mem_cons_self ..)))

theorem complete {p : Form []}
    (h : ∀ (C : Chain rules) (e : Assignment C.tower []),
      (∀ q, T q → C.Holds e q) → C.Holds e p) :
    ∃ H : List (Form []), (∀ q ∈ H, T q) ∧ Proof false H p rules := by
  by_contra bad
  have s : HoldsOut rules T [p.neg] := by
    intro L hl d
    apply bad
    refine ⟨L,hl,.classical ?_⟩
    have eq : (fun q : Form [] => cast [] q) = id := by
      funext q
      change cast [] q = q
      unfold cast
      convert q.subst_id using 1
      congr 1
      funext _ v
      exact nomatch v
    simpa only [eq,List.map_id,List.cons_append,List.nil_append] using d
  obtain ⟨C,hc,ok⟩ := chain (node s)
  let e : Assignment C.tower [] := fun v => nomatch v
  have no : C.Holds e p.neg := by
    have b : ∀ W : World (allLogic rules), W = (node s).val → ∃ q ∈ W.hyp, ∀ (n : ℕ)
        (i : Suffix W.ctx (C.tower.ctx n)), q.subst i.sub = p.neg.subst (e.atStage n) := by
      rintro _ rfl
      refine ⟨p.neg,List.mem_cons_self ..,?_⟩
      intro n i
      congr 1
      funext _ v
      exact nomatch v
    obtain ⟨q,hq,eq⟩ := b _ hc
    refine Filter.Eventually.of_forall fun n => ?_
    rw [← eq n (C.tower.inc (Nat.zero_le n))]
    exact C.move (Nat.zero_le n) (.hyp hq)
  exact no.neg (h C e (fun _ => background e ok))

end AliasBackground
end Idempotent_Ultrafilters.Higher.Lambda.Henkin
