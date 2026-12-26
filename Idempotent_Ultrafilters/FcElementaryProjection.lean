module

public import Idempotent_Ultrafilters.FcElementaryCode
public import Idempotent_Ultrafilters.NumericalProjection

/-!
# Quantified closure from one projection principle

We display the two numerical identities used for coding positions, so
the substitution argument does not require arbitrary arithmetic rules.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.SmallSearch

open Ty Term
open Lambda.Henkin (Frame)

variable {Γ Δ : Ctx} {H : List (Form Γ)}

def add (a b : Term Γ N) := test₂ Nat.add Primrec.nat_add a b
def mul (a b : Term Γ N) := test₂ Nat.mul Primrec.nat_mul a b

/-- This pairing can be queried in the first-order language of arithmetic. -/
def cell (a b : Term Γ N) := add (mul (add a b) (add a b)) a

def fst (z : Term Γ N) :=
  (un _ ((Primrec.fst.comp Primrec.unpair).comp Frame.reindex_pr)).atNum z

def snd (z : Term Γ N) :=
  (un _ ((Primrec.snd.comp Primrec.unpair).comp Frame.reindex_pr)).atNum z

def positions : Form Γ :=
  let i : Term (N::N::Γ) N := .var (.there .here)
  let j : Term (N::N::Γ) N := .var .here
  .all N (.all N (.and (.eq (fst (cell i j)) i) (.eq (snd (cell i j)) j)))

theorem positions_valid (e : Env Γ) : (positions (Γ := Γ)).holds e := by
  intro i j
  change ℕ at i j
  change (Frame.reindex ((i+j)*(i+j)+i)).unpair.1 = i ∧
    (Frame.reindex ((i+j)*(i+j)+i)).unpair.2 = j
  rw [Frame.reindex_eq,Nat.unpair_pair]
  exact ⟨rfl,rfl⟩

def project (a : Term Γ R) : Form (N::Γ) :=
  .ex N (isZero (a.wk.wk.atNum (cell (.var (.there .here)) (.var .here))))

def projection : Form Γ := .all R (represents (project (.var .here)))

/-- The first coordinate carries the outer variable, the second the witness. -/
def bundle : Sub (N::N::Γ) (N::Γ)
  | _, .here => snd (.var .here)
  | _, .there .here => fst (.var .here)
  | _, .there (.there v) => .var (.there v)

theorem numeric_bundle : NumericSub (bundle (Γ := Γ)) := by
  intro i v
  match v with
  | .here | .there .here => exact .app .prim (.var _)
  | .there (.there _) => cases i <;> exact .var _

private def replaceTwo (a b : Term (N::N::Γ) N) : Sub (N::N::Γ) (N::N::Γ)
  | _, .here => b
  | _, .there .here => a
  | _, .there (.there v) => .var (.there (.there v))

private theorem recode {a b : Term (N::N::Γ) N}
    {L : List (Form (N::N::Γ))}
    (ha : BasicProof L (.eq a (.var (.there .here))))
    (hb : BasicProof L (.eq b (.var .here))) (p : Form (N::N::Γ)) :
    BasicProof L ((p.subst (replaceTwo a b)).iff p) := by
  let edit (i : Bool) (y : Term (N::N::Γ) N) : Sub (N::N::Γ) (N::N::N::Γ) :=
    fun {_} v => match v with
      | .here => if i then y.wk else .var .here
      | .there .here => if i then .var .here else y.wk
      | .there (.there z) => .var (.there (.there (.there z)))
  have editA (x : Term (N::N::Γ) N) :
      (p.subst (edit true b)).inst x = p.subst (replaceTwo x b) := by
    rw [Form.inst,Form.subst_subst]
    congr 1
    funext _ v
    match v with
    | .here => exact b.drop_wk x
    | .there .here => rfl
    | .there (.there z) => rename_i t; cases t with | low k => cases k <;> rfl | high => rfl
  have editB (x : Term (N::N::Γ) N) :
      (p.subst (edit false (.var (.there .here)))).inst x =
        p.subst (replaceTwo (.var (.there .here)) x) := by
    rw [Form.inst,Form.subst_subst]
    congr 1
    funext _ v
    match v with
    | .here | .there .here => rfl
    | .there (.there z) => rename_i t; cases t with | low k => cases k <;> rfl | high => rfl
  have id : p.subst (replaceTwo (.var (.there .here)) (.var .here)) = p := by
    convert p.subst_id using 1
    congr 1
    funext _ v
    match v with
    | .here | .there .here => rfl
    | .there (.there z) => rename_i t; cases t with | low k => cases k <;> rfl | high => rfl
  have e {x y : Term (N::N::Γ) N} (d : BasicProof L (.eq x y))
      (q : Form (N::N::N::Γ)) : BasicProof L ((q.inst x).iff (q.inst y)) :=
    .conj (.intro (.replace q d.add first)) (.intro (.replace q d.sym.add first))
  have l := e ha (p.subst (edit true b))
  have r := e hb (p.subst (edit false (.var (.there .here))))
  rw [editA,editA] at l
  rw [editB,editB,id] at r
  exact l.chain r

theorem unbundle (d : BasicProof H positions) {p : Form (N::N::Γ)} {f : Term Γ R}
    (c : BasicProof H (shows f (p.subst bundle))) :
    BasicProof (up H N) ((project f).iff (.ex N p)) := by
  let i : Term (N::N::Γ) N := .var (.there .here)
  let j : Term (N::N::Γ) N := .var .here
  let z := cell i j
  have b : (((p.subst bundle).subst (lift (fun v => .var (Var.there (s := N) v)))).subst
      (lift (fun v => .var (Var.there (s := N) v)))).inst z =
      p.subst (replaceTwo (fst z) (snd z)) := by
    rw [Form.inst,Form.subst_subst,Form.subst_subst,Form.subst_subst]
    congr 1
    funext _ v
    match v with
    | .here | .there .here => rfl
    | .there (.there z) => rename_i t; cases t with | low k => cases k <;> rfl | high => rfl
  have e := ((c.wk N).wk N).spec z
  simp only [Form.iff,Form.subst,Form.inst] at e
  simp only [Form.inst] at b
  rw [b] at e
  have pos := d.atNew.atNew
  apply Proof.exIff
  have y := e.chain (recode pos.left pos.right p)
  let r : Sub Γ (N::Γ) := fun a => .var (.there a)
  let s : Sub (N::Γ) (N::N::Γ) := fun a => .var (.there a)
  change BasicProof (up (up H N) N) ((isZero
    ((((f.wk (u := N)).subst (lift r)).subst (lift s)).subst (plug z) |>.atNum z)).iff p) at y
  rw [Term.wk_subst,Term.wk_subst,Term.drop_wk] at y
  exact y

theorem code_ex (d : BasicProof H positions) (e : BasicProof H projection)
    {p : Form (N::N::Γ)} (a : HasCode H (p.subst bundle)) : HasCode H (.ex N p) := by
  apply Proof.obtain a
  rw [shift]
  let ρ : Sub Γ (R::Γ) := fun v => .var (.there v)
  have b : next (p.subst bundle) = (p.subst (lift (lift ρ))).subst bundle := by
    rw [next,Form.subst_subst,Form.subst_subst]
    congr 1
    funext _ v
    match v with
    | .here | .there .here => rfl
    | .there (.there z) => rename_i t; cases t with | low k => cases k <;> rfl | high => rfl
  rw [b]
  exact code_congr e.atNew.add (unbundle (d.wk R).add first)

theorem code_all (d : BasicProof H positions) (e : BasicProof H projection)
    {p : Form (N::N::Γ)} (a : HasCode H (p.subst bundle)) : HasCode H (.all N p) :=
  code_congr (code_neg (code_ex d e (p := p.neg) (code_neg a))) Proof.notEx

end Idempotent_Ultrafilters.Higher.Fc.SmallSearch
