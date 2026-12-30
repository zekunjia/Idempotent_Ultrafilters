module

public import Idempotent_Ultrafilters.ArithmeticDegreeSuite
public import Idempotent_Ultrafilters.FcElementaryBracket

/-! # One family of disjoint Baire codes for all tuples of a fixed length -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme

open Chain Ty
open Lambda.Henkin (Frame)

variable {Γ Δ : Ctx} {k : ℕ}

theorem elementary_subst {p : Form Γ} (a : Elementary p)
    {ρ : Sub Γ Δ} (h : NumericSub ρ) : Elementary (p.subst ρ) := by
  induction a generalizing Δ with
  | eq x y => exact .eq (x.substitute h) (y.substitute h)
  | bot => exact .bot
  | imp _ _ x y => exact .imp (x h) (y h)
  | and _ _ x y => exact .and (x h) (y h)
  | ex _ x => exact .ex (x h.liftN)
  | all _ x => exact .all (x h.liftN)

def merge : Sub (N::N::Γ) (N::Γ) := by
  intro σ x
  cases x with
  | here => exact (un _ (Primrec.fst.comp Primrec.unpair)).atNum (.var .here)
  | there y =>
    cases y with
    | here => exact (un _ (Primrec.snd.comp Primrec.unpair)).atNum (.var .here)
    | there z => exact .var z.there

theorem numeric_merge : NumericSub (Γ := N::N::Γ) merge := by
  intro k i
  cases i with
  | here => exact .app .prim (.var _)
  | there i => cases i with
    | here => exact .app .prim (.var _)
    | there => exact .var _

def slots (k : ℕ) (Γ : Ctx) := N::(List.replicate k N ++ Γ)

def reduce : (k : ℕ) → Form (slots k Γ) → Form (N::Γ)
  | 0,p => p
  | k+1,p => reduce k (p.subst (merge (Γ := List.replicate k N ++ Γ)))

theorem reduced {p : Form (slots k Γ)} (a : Elementary p) :
    Elementary (reduce k p) := by
  induction k with
  | zero => exact a
  | succ k ih => exact ih (elementary_subst a numeric_merge)

variable {C : Chain .elementary} (v : C.Framed false)
  (r : C.Num → Thread C.tower N) (hr : ∀ i, embed C (r i) = i)
  (e : Assignment C.tower Γ)

include v hr in
theorem merged (i j : C.Num) {p : Form (N::N::Γ)} (d : Elementary p) :
    C.Holds (Assignment.cons (r (v.model.pair i j)) e) (p.subst merge) ↔
      C.Holds (Assignment.cons (r i) (Assignment.cons (r j) e)) p := by
  rw [holds_subst]
  apply Agree.form _ d
  intro σ x
  cases x with
  | here =>
    change v.model.left (embed C (r (v.model.pair i j))) = embed C (r i)
    erw [hr,hr,Frame.left_pair]
  | there y => cases y with
    | here =>
      change v.model.right (embed C (r (v.model.pair i j))) = embed C (r j)
      erw [hr,hr,Frame.right_pair]
    | there => rfl

def supply : (n : ℕ) → C.Num → (Fin n → C.Num) → Assignment C.tower (slots n Γ)
  | 0,i,_ => Assignment.cons (r i) e
  | n+1,i,x => Assignment.cons (r i) (supply n (x 0) (fun k => x k.succ))

def index : (n : ℕ) → C.Num → (Fin n → C.Num) → C.Num
  | 0,i,_ => i
  | n+1,i,x => index n (v.model.pair i (x 0)) (fun k => x k.succ)

include v hr in
theorem holds_reduced {p : Form (slots k Γ)} (a : Elementary p) (i : C.Num)
    (x : Fin k → C.Num) :
    C.Holds (Assignment.cons (r (index v k i x)) e) (reduce k p) ↔
      C.Holds (supply r e k i x) p := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    refine (ih (elementary_subst a (numeric_merge (Γ := List.replicate k N ++ Γ)))
      (v.model.pair i (x 0)) (fun j => x j.succ)).trans ?_
    cases k with
    | zero => exact merged v r hr e i (x 0) a
    | succ k =>
      exact merged v r hr (supply r e k (x (Fin.succ 0)) (fun j => x j.succ.succ)) i (x 0) a

theorem Suite.tuple_codes {H : List (Form [])} (s : Suite H)
    {p : Form (slots k (R::Γ))} (a : Elementary p) (g : Grounded Γ) :
    BasicProof (projection :: H) (universal (statement (reduce k p))) :=
  s.fixed_codes g (reduced a)

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme
