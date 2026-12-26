module

public import Idempotent_Ultrafilters.LevelSemantics

/-!
# Lookup and satisfaction as relations on finite objects

Each table is specified by constructor clauses. The lookup relation is
empty at every out-of-range index. Neither totality of lookup nor any
validity hypothesis on the names in an assignment is imposed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {α : Type}

def LookupTable (G : Set (List α × ℕ × α)) :=
  (∀ i y, ([],i,y) ∉ G) ∧
  (∀ x l y, (x :: l,0,y) ∈ G ↔ x = y) ∧
  (∀ x l i y, (x :: l,i+1,y) ∈ G ↔ (l,i,y) ∈ G)

theorem lookup_iff (l : List α) (i : ℕ) (x : α) :
    l[i]? = some x ↔ ∃ G, LookupTable G ∧ (l,i,x) ∈ G := by
  constructor
  · intro e
    refine ⟨{p | p.1[p.2.1]? = some p.2.2},⟨?_,?_,?_⟩,e⟩
    · simp
    · simp
    · simp
  · rintro ⟨G,hg,hx⟩
    induction l generalizing i with
    | nil => exact (hg.1 i x hx).elim
    | cons y l ih =>
      cases i with
      | zero => simp [(hg.2.1 _ _ _).mp hx]
      | succ i => simpa only [List.getElem?_cons_succ] using ih i ((hg.2.2 _ _ _ _).mp hx)

def SatTable (U : Set α) (E R : Set (α × α)) (H : Set (Form × List α)) :=
  (∀ i j l, (Form.mem i j,l) ∈ H ↔
    ∃ x y, l[i]? = some x ∧ l[j]? = some y ∧ (x,y) ∈ R) ∧
  (∀ i j l, (Form.eq i j,l) ∈ H ↔
    ∃ x y, l[i]? = some x ∧ l[j]? = some y ∧ (x,y) ∈ E) ∧
  (∀ φ l, (Form.neg φ,l) ∈ H ↔ (φ,l) ∉ H) ∧
  (∀ φ ψ l, (Form.conj φ ψ,l) ∈ H ↔ (φ,l) ∈ H ∧ (ψ,l) ∈ H) ∧
  (∀ φ l, (Form.ex φ,l) ∈ H ↔ ∃ x ∈ U, (φ,x :: l) ∈ H)

theorem holds_iff_table (U : Set α) (E R : Set (α × α)) (φ : Form) (l : List α) :
    φ.Holds U (fun x y => (x,y) ∈ E) (fun x y => (x,y) ∈ R) l ↔
      ∃ H, SatTable U E R H ∧ (φ,l) ∈ H := by
  constructor
  · intro h
    exact ⟨{p | p.1.Holds U (fun x y => (x,y) ∈ E) (fun x y => (x,y) ∈ R) p.2},
      ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,h⟩
  · rintro ⟨H,hH,e⟩
    suffices ∀ a : List α, (φ,a) ∈ H ↔ φ.Holds U (fun x y => (x,y) ∈ E)
        (fun x y => (x,y) ∈ R) a from (this l).mp e
    clear e
    induction φ with
    | mem i j => exact hH.1 i j
    | eq i j => exact hH.2.1 i j
    | neg φ ih => exact fun a => (hH.2.2.1 φ a).trans (not_congr (ih a))
    | conj φ ψ ih jh => exact fun a => (hH.2.2.2.1 φ ψ a).trans (and_congr (ih a) (jh a))
    | ex φ ih =>
      exact fun a => (hH.2.2.2.2 φ a).trans
        (exists_congr fun x => and_congr Iff.rfl (ih (x :: a)))

end Idempotent_Ultrafilters.Constructible
