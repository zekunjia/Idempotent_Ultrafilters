module

public import Idempotent_Ultrafilters.ArithmeticScopeRules

/-!
# Reading finite lists of cylinders and internal branching via one oracle

The even portion of the oracle is the graph of the labels. The odd portion
is the set being evaluated. The syntax does not depend on either real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

open VarTree

variable {indexed : Bool}

class Symbols (C : Frame indexed) : Prop where
  successor : C.DefFn C.succ
  unary : ∀ {f : ℕ → ℕ} (p : Primrec f), C.DefFn (C.unary p)
  binary : ∀ {f g : C.Num → C.Num} {u : ℕ → ℕ → ℕ},
    C.DefFn f → C.DefFn g → ∀ r : Primrec₂ u, C.DefFn fun z => C.binary r (f z) (g z)
  even : ∀ B X n, C.mixed B X (C.binary Primrec.nat_add n n) ↔ C.read B n = C.zero

instance (C : Frame) : Symbols C where
  successor := DefFn.succ C
  unary := DefFn.primrec C
  binary := DefFn.binary
  even := C.mixed_even

structure Data (C : Frame indexed) where
  c : C.Real
  B : C.Real
  X : C.Real
  graph : ∀ z, C.read B z = C.zero ↔ C.read c (C.left z) = C.right z
  bits : C.Bits X

variable {C : Frame indexed} [Symbols C] [C.Odd]

def oracle (d : Data C) := C.mixed d.B d.X

variable {f g : C.Num → C.Num}

omit [C.Odd] in
theorem read_label (a : C.DefFn f) (b : C.DefFn g) :
    Turn C oracle (fun d _ z => C.read d.c (f z) = g z) := by
  have w := a.pair b
  apply (Turn.probe (A := oracle) (Symbols.binary w w Primrec.nat_add)).congr
  intro d Y z
  simp [oracle,Symbols.even,d.graph]

theorem read_bit (a : C.DefFn f) (b : C.DefFn g) :
    Turn C oracle (fun d _ z => C.read d.X (f z) = C.bit (g z) (f z)) := by
  have w := Turn.probe (A := oracle) ((Symbols.successor (C := C)).comp (Symbols.binary a a Primrec.nat_add))
  apply (w.iff (.pure ((Symbols.binary b a Word.bit_pr).eq (DefFn.zero C)))).congr
  intro d Y z
  simp only [oracle,mixed_odd]
  exact ⟨bits_eq (d.bits _) (C.bit_le _ _),fun e => by rw [e]; rfl⟩

theorem along (a : C.DefFn f) :
    Turn C oracle (fun d _ z => C.Along (f z) d.X) := by
  unfold Along
  apply Turn.all
  have w := a.comp (DefFn.left C)
  exact (Turn.pure ((DefFn.right C).lt ((Symbols.unary (C := C) Word.length_pr).comp w))).imp
    (read_bit (DefFn.right C) w)

theorem listed (a : C.DefFn f) : Turn C oracle (fun d _ z =>
    ∃ j, C.LT j (C.unary FixedTree.size_pr (f z)) ∧
      C.Along (C.binary FixedTree.entry_pr (f z) j) d.X) := by
  apply Turn.ex
  have w := a.comp (DefFn.left C)
  exact (Turn.pure ((DefFn.right C).lt ((Symbols.unary (C := C) FixedTree.size_pr).comp w))).and
    (along (Symbols.binary w (DefFn.right C) FixedTree.entry_pr))

theorem leaf : Turn C oracle (fun d _ z => leaves d.c z d.X) := by
  have a := Turn.ex (R := fun (d : Data C) _ z w => C.read d.c z = w ∧
    ∃ j, C.LT j (C.unary FixedTree.size_pr w) ∧ C.Along (C.binary FixedTree.entry_pr w j) d.X)
    ((read_label (DefFn.left C) (DefFn.right C)).and (listed (DefFn.right C)))
  exact a.congr fun _ _ _ => by simp [leaves]

omit [C.Odd] in
theorem node : Turn C oracle (fun d Y z => (op d.c).eval Y z) := by
  have branch := Turn.prev (A := oracle)
    (Symbols.binary (DefFn.left C) (DefFn.right C) FixedTree.child_pr)
  have e := Turn.ex (R := fun _ Y z i => Y (C.binary FixedTree.child_pr z i)) branch
  have u := Turn.all (R := fun _ Y z i => Y (C.binary FixedTree.child_pr z i)) branch
  have v := read_label (DefFn.id C) (DefFn.zero C)
  exact ((v.and e).or (v.neg.and u)).congr fun d Y z => (eval_op d.c Y z).symm

open Internal

def query (p q : Truth.Expr) (i : ℕ) :=
  Nat.pair (numbers p q i) (SatLang.clip (numbers p q i) (SatLang.write 0 0 0))

theorem query_pr (p q : Truth.Expr) : Primrec (query p q) :=
  Primrec₂.natPair.comp (numbers_pr p q)
    (SatLang.clip_pr.comp (numbers_pr p q) (Primrec.const (SatLang.write 0 0 0)))

theorem query_address (C : Frame) (p q : Truth.Expr) (i : C.Num) :
    C.unary (query_pr p q) i = address (C := C) p q i C.zero := by
  have z := Computes.zero C (fun _ => i)
  have a := Computes.var C (fun _ => i) 0
  have b := a.unary (numbers_pr p q)
  exact ((a.unary (query_pr p q)).eq
    (b.binary (b.binary (z.put z z) SatLang.clip_pr) Primrec₂.natPair)).valid fun _ => rfl

theorem graph_real (C : Frame indexed) (c : C.Real) :
    ∃ B, C.Bits B ∧ ∀ z, C.read B z = C.zero ↔ C.read c (C.left z) = C.right z :=
  Numeric.bits (Numeric.eq (Poly.read c Poly.last.left) Poly.last.right)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Scope

/-- The numerical query is independent of the labels, the input bits and the
choice of a compositional table. Its validity holds at every internal height. -/
theorem SatAll.tree_compiles {C : Frame} (h : C.SatAll) :
    ∃ f : ℕ → ℕ, ∃ hf : Primrec f,
      (∀ i, C.Valid (C.unary hf i)) ∧
      ∀ c : C.Real, ∃ B, C.Bits B ∧
        (∀ z, C.read B z = C.zero ↔ C.read c (C.left z) = C.right z) ∧
        ∀ (i : C.Num) (X : C.Real), C.Bits X →
          ((∃ V, VarTree.AtHeight i c X V ∧ C.read V C.zero = C.zero) ↔
            asserts B (C.unary hf i) X) := by
  obtain ⟨p,hp⟩ := node (C := C)
  obtain ⟨q,hq⟩ := leaf (C := C)
  have hu : C.Projects := ⟨C.project_of_sat h⟩
  refine ⟨query p q,query_pr p q,fun i => ?_,fun c => ?_⟩
  · rw [query_address]
    exact address_valid _ _ _ _
  obtain ⟨B,b,d⟩ := graph_real C c
  refine ⟨B,b,d,fun i X x => ?_⟩
  let a : Data C := ⟨c,B,X,d,x⟩
  rw [query_address,VarTree.root_iff hu h.iterations]
  have test (t : C.Real)
      (r : (VarTree.op c).Rows (fun z => VarTree.leaves c z X) (C.column t)) :
      asserts B (address (C := C) p q i C.zero) X ↔ C.column t i C.zero := by
    apply address_iff h B X p q (Y := C.column t)
      (Numeric.column t Poly.last.wk Poly.last)
    · exact fun z => (r.1 z).trans (hq a _ z).symm
    · exact fun j z => (r.2 j z).trans (hp a _ z).symm
  constructor
  · rintro ⟨t,r,e⟩
    exact (test t r).mpr e
  · intro e
    obtain ⟨t,r⟩ := (VarTree.op c).table hu h.iterations
      (A := fun z => VarTree.leaves c z X) (VarTree.leaves_numeric hu c X)
    exact ⟨t,r,(test t r).mp e⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
