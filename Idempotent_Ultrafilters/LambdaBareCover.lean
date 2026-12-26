module

public import Idempotent_Ultrafilters.LambdaBareDense

/-! # Open representations off uniformly coded exceptional sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain

structure OpenPlan (C : Chain .recursion) [C.Selects] where
  pos : C.Num → C.Num → Prop
  req : C.Num → C.Num → C.Num → Prop
  test : ∀ {Γ} {i p : Args C Γ → C.Num}, Poly C Γ i → Poly C Γ p →
    Checkable C Γ fun v => pos (i v) (p v)
  uniform : ∀ {Γ} {i j p : Args C Γ → C.Num}, Poly C Γ i → Poly C Γ j → Poly C Γ p →
    Checkable C Γ fun v => req (i v) (j v) (p v)
  up : ∀ i, C.Upward (pos i)
  large : ∀ i j, C.Upward (req i j) ∧ C.Dense (req i j)

namespace OpenPlan

def Represents (a : OpenPlan C) (P : C.Num → Elem C R → Prop) :=
  ∀ i x, C.Binary x → C.Meets (a.req i) x → (P i x ↔ ∃ p, C.Fits p x ∧ a.pos i p)

theorem family (a : OpenPlan C) (i : C.Num) : C.Requirements (a.req i) :=
  ⟨a.uniform (.const i),fun j => (a.large i j).1,fun j => (a.large i j).2⟩

def both (a b : OpenPlan C) : OpenPlan C where
  pos i p := a.pos i p ∧ b.pos i p
  req i j p := a.req i j p ∧ b.req i j p
  test i p := (a.test i p).and (b.test i p)
  uniform i j p := (a.uniform i j p).and (b.uniform i j p)
  up i _ _ h e := ⟨a.up i h.1 e,b.up i h.2 e⟩
  large i j := ⟨((a.family i).inter (b.family i)).up j,((a.family i).inter (b.family i)).dense j⟩

def any (a : OpenPlan C) : OpenPlan C where
  pos i p := ∃ n, a.pos (C.pair i n) p
  req i j p := a.req (C.pair i (C.fst j)) (C.snd j) p
  test := by
    intro Γ i p hi hp
    exact Checkable.ex (P := fun v n => a.pos (C.pair (i v) n) (p v))
      (a.test (hi.wk.pair Poly.last) hp.wk)
  uniform i j p := a.uniform (i.pair j.fst) j.snd p
  up i _ _ h e := h.imp fun n d => a.up _ d e
  large _ _ := a.large _ _

end OpenPlan

def Covered (C : Chain .recursion) [C.Selects] (P : C.Num → Elem C R → Prop) :=
  ∃ a : OpenPlan C, a.Represents P

namespace Covered

variable {P Q : C.Num → Elem C R → Prop}

theorem congr (h : C.Covered P) (e : ∀ i x, C.Binary x → (P i x ↔ Q i x)) :
    C.Covered Q := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun i x b d => (e i x b).symm.trans (ha i x b d)⟩

theorem and (h : C.Covered P) (g : C.Covered Q) :
    C.Covered fun i x => P i x ∧ Q i x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a.both b,fun i x bin d => ?_⟩
  have m := meets_inter (A := a.req i) (B := b.req i) d
  change P i x ∧ Q i x ↔ _
  rw [ha i x bin m.1,hb i x bin m.2]
  constructor
  · rintro ⟨⟨p,hp,ep⟩,q,hq,eq⟩
    rcases hp.compare hq with l|l
    · exact ⟨q,hq,a.up i ep l,eq⟩
    exact ⟨p,hp,ep,b.up i eq l⟩
  · rintro ⟨p,hp,e,f⟩
    exact ⟨⟨p,hp,e⟩,p,hp,f⟩

theorem ex {V : C.Num → Elem C R → C.Num → Prop}
    (h : C.Covered (fun i x => V (C.fst i) x (C.snd i))) :
    C.Covered fun i x => ∃ n, V i x n := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a.any,fun i x b d => ?_⟩
  have e (n : C.Num) : V i x n ↔ ∃ p, C.Fits p x ∧ a.pos (C.pair i n) p := by
    have r : C.Meets (a.req (C.pair i n)) x := by
      intro j
      obtain ⟨p,ep,g⟩ := d (C.pair n j)
      exact ⟨p,ep,by simpa only [OpenPlan.any,fst_pair,snd_pair] using g⟩
    simpa only [fst_pair,snd_pair] using ha (C.pair i n) x b r
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨p,r,s⟩ := (e n).mp hn
    exact ⟨p,r,n,s⟩
  · rintro ⟨p,r,n,s⟩
    exact ⟨n,(e n).mpr ⟨p,r,s⟩⟩

end Covered
end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
