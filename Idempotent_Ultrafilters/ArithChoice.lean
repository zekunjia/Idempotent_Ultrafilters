module

public import Idempotent_Ultrafilters.ArithSpace
public import Idempotent_Ultrafilters.ArithRec

/-!
# Arithmetic tests, numerical quantification and uniform choice

A test must be arithmetic along every admissible family, not just on
constant parameters. Pairing the family index and the quantified
variable gives one arithmetic relation to which minimization applies.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

def Test (X : Space) (P : X → Prop) :=
  ∀ {x : ℕ → X}, X.good x → A fun i => P (x i)

namespace Test

variable {X Y : Space} {P Q : X → Prop}

theorem congr (hp : Test X P) (e : ∀ x, Q x ↔ P x) : Test X Q :=
  fun {_} hx => (hp hx).congr fun _ => e _

theorem neg (hp : Test X P) : Test X fun x => ¬ P x :=
  fun {_} hx => (hp hx).neg

theorem conj (hp : Test X P) (hq : Test X Q) : Test X fun x => P x ∧ Q x :=
  fun {_} hx => (hp hx).conj (hq hx)

theorem disj (hp : Test X P) (hq : Test X Q) : Test X fun x => P x ∨ Q x :=
  fun {_} hx => (hp hx).disj (hq hx)

theorem imp (hp : Test X P) (hq : Test X Q) : Test X fun x => P x → Q x :=
  fun {_} hx => (hp hx).imp (hq hx)

theorem iff (hp : Test X P) (hq : Test X Q) : Test X fun x => P x ↔ Q x :=
  fun {_} hx => (hp hx).iff (hq hx)

theorem equal (f g : Map X num) : Test X fun x => f x = g x :=
  fun {_} hx => A.equal (f.preserves hx) (g.preserves hx)

theorem comp (hp : Test X P) (f : Map Y X) : Test Y fun y => P (f y) :=
  fun {_} hy => hp (f.preserves hy)

theorem family {R : (prod X num).carrier → Prop} (hr : Test (prod X num) R)
    {x : ℕ → X} (hx : X.good x) : A fun p : ℕ × ℕ => R (x p.1,p.2) := by
  have e := hr (x := fun i => (x i.unpair.1,i.unpair.2))
    ⟨X.reindex hx (Fn.prim (Primrec.fst.comp Primrec.unpair)),
      Fn.prim (Primrec.snd.comp Primrec.unpair)⟩
  exact (e.pre (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).congr
    fun _ => by simp only [Nat.unpair_pair]

theorem ex {R : (prod X num).carrier → Prop} (hr : Test (prod X num) R) :
    Test X fun x => ∃ n : ℕ, R (x,n) :=
  fun {x} hx => A.ex (P := fun i n => R (x i,n)) (hr.family hx)

theorem all {R : (prod X num).carrier → Prop} (hr : Test (prod X num) R) :
    Test X fun x => ∀ n : ℕ, R (x,n) :=
  fun {x} hx => A.all (P := fun i n => R (x i,n)) (hr.family hx)

theorem comprehension {R : (prod X Y).carrier → Prop} (hr : Test (prod X Y) R) :
    ∃ F : Map X (arrow Y num), ∀ x y, F x y = 0 ↔ R (x,y) := by
  classical
  let f : Map (prod X Y) num :=
    ⟨fun t => if R t then (0 : ℕ) else 1,fun {_} h => Fn.test (hr h)⟩
  refine ⟨f.curry,fun x y => ?_⟩
  change (if R (x,y) then (0 : ℕ) else 1) = 0 ↔ R (x,y)
  simp

theorem choice {P : (prod (prod X Y) num).carrier → Prop}
    (hp : Test (prod (prod X Y) num) P) :
    ∃ F : Map X (arrow Y num), ∀ x y, (∃ n : ℕ, P ((x,y),n)) → P ((x,y),F x y) := by
  classical
  let g (t : (prod X Y).carrier) (n : ℕ) := if P (t,n) then (0 : ℕ) else 1
  have good {x : ℕ → (prod X Y).carrier} (hx : (prod X Y).good x) :
      Fn fun i => leastZero (g (x i)) :=
    Fn.search (f := fun i => g (x i)) (Fn.test (hp.family hx))
  let f : Map (prod X Y) num := ⟨fun t => leastZero (g t),fun {_} hx => good hx⟩
  refine ⟨f.curry,?_⟩
  rintro x y ⟨n,hn⟩
  have zero (i : ℕ) : g (x,y) i = 0 ↔ P ((x,y),i) := by simp [g]
  exact (zero _).mp (search_spec ⟨n,(zero n).mpr hn⟩)

end Test

end Idempotent_Ultrafilters.Higher.Arith
