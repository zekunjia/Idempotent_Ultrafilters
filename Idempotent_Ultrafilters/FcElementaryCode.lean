module

public import Idempotent_Ultrafilters.FcElementaryTests
public import Idempotent_Ultrafilters.FcDual

/-! # Closure of numerical predicates represented by zero sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term Search

variable {Γ Δ : Ctx} {H : List (Form Γ)} {p q : Form (N::Γ)}

def atIndex (f : Term Γ R) : Term (N::Γ) N := f.wk.atNum (.var .here)

def next (p : Form (N::Γ)) : Form (N::R::Γ) :=
  p.subst (lift (fun v => .var (.there v)))

def shows (f : Term Γ R) (p : Form (N::Γ)) : Form Γ :=
  .all N ((isZero (atIndex f)).iff p)

def represents (p : Form (N::Γ)) : Form Γ :=
  .ex R (shows (.var .here) (next p))

abbrev HasCode (H : List (Form Γ)) (p : Form (N::Γ)) := BasicProof H (represents p)

theorem next_subst (p : Form (N::Γ)) (ρ : Sub Γ Δ) :
    (next p).subst (lift (lift ρ)) = next (p.subst (lift ρ)) := by
  rw [next,next,Form.subst_subst,Form.subst_subst]
  congr 1
  funext _ v
  cases v with
  | here => rfl
  | there v =>
    change (ρ v).wk.wk (u := N) = ((ρ v).wk (u := N)).subst
      (lift (fun a => .var (Var.there (s := R) a)))
    rw [Term.wk_subst]
    rfl

theorem next_drop (p : Form (N::Γ)) (f : Term Γ R) :
    (next p).subst (lift (plug f)) = p := by
  rw [next,Form.subst_subst]
  convert p.subst_id using 1
  congr 1
  funext _ v
  cases v <;> rfl

theorem substitute (p : Form (N::Γ)) (ρ : Sub Γ Δ) :
    (represents p).subst ρ = represents (p.subst (lift ρ)) := by
  simp only [represents,shows,Form.iff,Form.subst,next_subst]
  rfl

theorem shift (p : Form (N::Γ)) : (represents p).wk = represents (next p) :=
  substitute _ _

theorem introduce {f : Term Γ R}
    (e : BasicProof (up H N) ((isZero (atIndex f)).iff p)) : HasCode H p := by
  apply Proof.witness f
  change BasicProof H (.all N ((isZero (atIndex f)).iff ((next p).subst (lift (plug f)))))
  rw [next_drop]
  exact .gen e

theorem from_test {a : Term (N::Γ) N} (d : Abstracts a)
    (e : BasicProof (up H N) ((isZero a).iff p)) : HasCode H p := by
  obtain ⟨f,hf⟩ := d
  exact introduce (f := f) ((zero_congr (hf.mono (List.nil_subset _))).chain e)

theorem code_zero {a : Term (N::Γ) N} (d : Numeric a) : HasCode H (isZero a) :=
  from_test d.bracket (.conj (.intro first) (.intro first))

theorem code_bot : HasCode H .bot :=
  from_test (a := one) (Numeric.num 1).bracket
    (.conj one_ne_zero (.intro (explode first)))

theorem code_congr (d : HasCode H p) (e : BasicProof (up H N) (p.iff q)) :
    HasCode H q := by
  apply Proof.obtain d
  rw [shift]
  have g : BasicProof (up H R) (.all N ((next p).iff (next q))) := (Proof.gen e).wk R
  exact introduce (f := .var .here) ((Proof.atNew first).chain g.add.atNew)

theorem code_imp (a : HasCode H p) (b : HasCode H q) : HasCode H (.imp p q) := by
  apply Proof.obtain a
  have d := b.wk R
  rw [shift] at d ⊢
  apply Proof.obtain d.add
  rw [shift]
  let f : Term (R::R::Γ) R := .var (.there .here)
  let g : Term (R::R::Γ) R := .var .here
  let L := shows g (next (next q)) :: up (shows (.var .here) (next p)::up H R) R
  have hf : BasicProof L (shows f (next (next p))) :=
    .hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩))
  have hg : BasicProof L (shows g (next (next q))) := first
  have x : Numeric (atIndex f) := .app (.var _) (.var _)
  have y : Numeric (atIndex g) := .app (.var _) (.var _)
  have z : Numeric (gate.two (minus (atIndex f)) (atIndex g)) :=
    .app (.app .prim (.app .prim x)) y
  exact from_test z.bracket ((imply_iff _ _).chain (hf.atNew.impIff hg.atNew))

theorem code_neg (a : HasCode H p) : HasCode H p.neg := code_imp a code_bot

theorem code_and (a : HasCode H p) (b : HasCode H q) : HasCode H (.and p q) :=
  code_congr (code_neg (code_imp a (code_neg b))) (conjunction p q)

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
