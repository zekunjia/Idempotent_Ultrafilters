# Definability and existence of idempotent ultrafilters

There is a free ultrafilter $`U`$ on $`\omega`$ such that **neither a free additive idempotent nor an ordered product of two free ultrafilters is arithmetically definable from $`U`$**. Every P-point has this property, but the existence proof does not assume that there are P-points.

This Lean 4 formalization also gives a negative answer to [Di Nasso and Tachtsis’s question][question] about existence in $`\mathsf{ZF}`$, relative to a countable transitive model of $`\mathsf{ZFC}`$ with a strongly inaccessible cardinal. Even with dependent choice, the existence of a free ultrafilter does not imply the existence of a free idempotent. The same construction gives an [independence result for definitions with set quantifiers](#definitions-with-set-quantifiers).

The [arithmetic theorem](#main-results-on-arithmetic-definability) needs no large cardinal hypothesis. The [higher-order arithmetic results](#higher-order-arithmetic) distinguish what can be proved about a given free ultrafilter in three weaker systems.

## Di Nasso and Tachtsis’s question

Write $`\omega=\{0,1,2,\ldots\}`$. An ultrafilter on $`\omega`$ is **free** if it contains no singleton, equivalently, if it is nonprincipal. For $`A\subseteq\omega`$ put $`A-n=\{m:m+n\in A\}`$. The sum of two ultrafilters is defined by

```math
A\in p+q \quad\Longleftrightarrow\quad \{n:A-n\in q\}\in p.
```

An ultrafilter $`q`$ is **idempotent** if $`q+q=q`$. The principal ultrafilter at $`0`$ is idempotent. We ask for a *free* idempotent. This is the same existence question as for idempotents on the positive integers, the convention in [DT18, question (6) in the preprint][question].

Let $`\mathsf{NUF}`$ assert that a free ultrafilter on $`\omega`$ exists, and $`\mathsf{IUF}`$ that a free idempotent on $`\omega`$ exists. Di Nasso and Tachtsis ask whether

```math
\mathsf{ZF}\vdash (\mathsf{NUF}\longrightarrow\mathsf{IUF}).
```

Fernández-Bretón, Navarro-Castillo and Soria-Rojas give a negative answer **assuming a conjecture of Blass** about which ultrafilters belong to a selective-ultrafilter extension of a Solovay model [FNS25, Conjecture 3.22, Theorem 3.23 and Corollary 3.24][conditional]. The proof here rules out free idempotents in the extension without assuming that classification. It does not establish the classification itself.

## Main results on existence

The declarations in this section are in `Idempotent_Ultrafilters.Universe`. The ground-model hypothesis is the existence of a **countable transitive model of $`\mathsf{ZFC}`$ with a strongly inaccessible cardinal**. The cardinal is inaccessible in the model. This hypothesis concerns the existence of a model, not just the consistency of a theory.

| Statement | Lean declaration |
| --- | --- |
| The implication $`\mathsf{IUF}\to\mathsf{NUF}`$ is provable by logic alone. No ground-model hypothesis is needed. | [`Strict.forward`](Idempotent_Ultrafilters/UniverseStrict.lean#L84) |
| Under the ground-model hypothesis the converse is not provable in $`\mathsf{ZF}`$ or in $`\mathsf{ZF}+\mathsf{DC}`$. | [`Strict.strictness_of_ground`](Idempotent_Ultrafilters/UniverseStrict.lean#L93) |
| There are countable transitive models $`M\subseteq T`$ with the same reals and ordinals. In $`M`$ there is a free ultrafilter but no free idempotent. In $`T`$ there are free idempotents but none is definable from an old free ultrafilter, even with set quantifiers. | [`StrongLimit.separation_pair`](Idempotent_Ultrafilters/StrongSeparation.lean#L36), [`AvoidancePair.new`](Idempotent_Ultrafilters/UniverseAvoidance.lean#L73) |
| One ground model yields both of these models and a third, constructible model with a parameter-free definition of a free idempotent. | [`StrongLimit.three_models`](Idempotent_Ultrafilters/SeparationTriple.lean#L30) |

### The two generic extensions

Let $`\kappa`$ be strongly inaccessible in the ground model. Collapse the cardinals below $`\kappa`$ by the Lévy collapse $`\operatorname{Coll}(\omega,{<}\kappa)`$, let $`W`$ be the extension and put $`N=L(\mathbb R)^W`$. Here and below a real is a subset of $`\omega`$. The following conclusions hold for **every** choice of the indicated generics ([`Collapse.over_reals`](Idempotent_Ultrafilters/CollapseOverReals.lean#L20)).

| Model | Construction | Ultrafilters on $`\omega`$ |
| --- | --- | --- |
| $`N`$ | The least inner model of $`W`$ containing all its reals and ordinals. | No free ultrafilter ([`Collapse.no_inner_free`](Idempotent_Ultrafilters/CollapseAvoid.lean#L91)). |
| $`M=N[u]`$ | Force over $`N`$ with the infinite subsets of $`\omega`$ ordered by almost inclusion. | The generic $`u`$ is selective. There is no free idempotent. |
| $`T=M[h]`$ | Force over $`M`$ with countable sequences of reals ordered by end extension. | Free idempotents exist. Every one of them is new over $`M`$. |

Neither of the last two steps adds reals. Both $`N`$ and $`M`$ satisfy $`\mathsf{ZF}+\mathsf{DC}`$. In $`M`$ the reals cannot be well-ordered, whereas $`T`$ satisfies $`\mathsf{ZFC}+\mathsf{CH}`$. The models can have the same subsets of $`\omega`$ and different **families** of subsets of $`\omega`$.

**Why is there no free idempotent in $`M`$?** Identify a positive integer with the finite set of positions of its nonzero binary digits. A free idempotent in $`M`$ would give an ideal in the ground model $`N`$ controlling the least and greatest positions of these sets ([`Collapse.criterion`](Idempotent_Ultrafilters/CollapseCriterion.lean#L19)). From such an ideal, [`EndpointIdeal.arrays`](Idempotent_Ultrafilters/InternalIdealArrays.lean#L68) constructs a family of solutions to countable systems of tests. The family is total: every permitted system has a solution. It is coherent: opposite decisions on the same test can have only finitely many support points in common.

The [exclusion proof](Idempotent_Ultrafilters/ArrayExclusion.lean#L27) obtains incompatible bounds for **the same probability measure**. Compact approximation and reflection give two closed sets of samples, one for each decision, whose union has measure strictly greater than $`1/2`$. The [upper bound](Idempotent_Ultrafilters/MassTagUpper.lean) is $`1/2`$. Thus no such family exists. A [second proof](Idempotent_Ultrafilters/StrongSeparation.lean#L20) rules out the ideal directly.

## Definitions with set quantifiers

Fix a free ultrafilter $`U`$. Consider the two-sorted structure

```math
\mathcal A_U=(\omega,\mathcal P(\omega);0,1,+,\times,{<},\in,U).
```

The last symbol is a predicate on the set sort: $`U(X)`$ means $`X\in U`$. A formula may quantify over numbers and sets of numbers and use finitely many parameters of either sort. It cannot quantify over ultrafilters. Write $`Q(U)`$ for the assertion that **no free idempotent is definable in $`\mathcal A_U`$**.

Under the [ground-model hypothesis](#main-results-on-existence), the sentence

```math
\exists U\,\bigl(U\text{ is a free ultrafilter on }\omega\ \land\ Q(U)\bigr)
```

is **independent of $`\mathsf{ZFC}`$** ([`StrongLimit.independence`](Idempotent_Ultrafilters/UniverseIndependence.lean#L53)). The outer quantifier over $`U`$ belongs to set theory, not to the language of $`\mathcal A_U`$.

| Statement | Lean declaration in `Idempotent_Ultrafilters.Universe` |
| --- | --- |
| For every free $`U\in M`$, the same family is a free ultrafilter in $`T`$, and $`Q(U)`$ holds in both models. | [`AvoidancePair.old`](Idempotent_Ultrafilters/UniverseAvoidance.lean#L67) |
| For every free idempotent $`q`$ in $`T`$, $`Q(q)`$ fails. No such $`q`$ is definable from any predicate on the set sort belonging to $`M`$. | [`AvoidancePair.new`](Idempotent_Ultrafilters/UniverseAvoidance.lean#L73) |
| In a transitive model of $`\mathsf{ZFC}+V=L`$ there is a parameter-free definition of a free idempotent in second-order arithmetic, without the predicate $`U`$. Hence $`Q(U)`$ fails for every free $`U`$. | [`Fragment.of_constructible`](Idempotent_Ultrafilters/FragmentConstructible.lean#L57) |
| For the negative side of independence, a transitive model of $`\mathsf{ZF}`$ already suffices to obtain a constructible countermodel. | [`constructible_countermodel`](Idempotent_Ultrafilters/SeparationTriple.lean#L18), [`not_provable_avoidance`](Idempotent_Ultrafilters/UniverseIndependence.lean#L20) |

**Why can a new idempotent not be defined from an old ultrafilter?** If $`U\in M`$, every parameter allowed in a definition over $`\mathcal A_U`$ in $`T`$ already belongs to $`M`$. The number and set quantifiers have exactly the same ranges in the two models. The [transfer theorem](Idempotent_Ultrafilters/UniverseTransfer.lean) therefore puts the defined family in $`M`$. Freeness and idempotence are absolute between the two models, and $`M`$ has no free idempotent.

In $`M`$, $`Q(U)`$ holds because there are no candidates. In $`T`$ there are candidates, and the choice of $`U`$ matters. For instance, the single atom $`X\in q`$ defines $`q`$ from itself.

## Main results on arithmetic definability

Here we work with the full power set of $`\omega`$. All Lean declarations in this section are in `Idempotent_Ultrafilters` or its indicated subnamespaces.

Identify subsets of a countable set $`I`$ with points of $`2^I`$. A family $`\mathcal D\subseteq 2^I`$ is **arithmetically reducible to $`U`$** if there are a finite string $`Q_1,\ldots,Q_k`$ of number quantifiers and continuous maps $`F_{\vec n}:2^I\to 2^\omega`$, one for each $`\vec n\in\omega^k`$, such that

```math
X\in\mathcal D
\quad\Longleftrightarrow\quad
Q_1 n_1\cdots Q_k n_k\;[F_{\vec n}(X)\in U].
```

The prefix is fixed before $`X`$ is chosen and may be empty. Each output bit of $`F_{\vec n}`$ depends on only finitely many input bits. The finite set of bits may depend on the output coordinate and on $`\vec n`$. No computability restriction is imposed on the table of continuous maps.

For ultrafilters $`V,W`$ on $`\omega`$, their **ordered product** is the ultrafilter on $`\omega^2`$ given by

```math
R\in V\otimes W
\quad\Longleftrightarrow\quad
\{i:\{j:(i,j)\in R\}\in W\}\in V.
```

The first factor decides which sets of rows are large. We can use $`I=\omega^2`$ directly or code pairs by a fixed bijection with $`\omega`$ ([`Primary.reindex_iff`](Idempotent_Ultrafilters/PrimaryExtra.lean#L80)).

| Statement | Lean declaration |
| --- | --- |
| There is a free $`U`$ such that no $`V\otimes W`$ with $`V,W`$ free and no free idempotent $`q`$ is arithmetically reducible to $`U`$. Every P-point is such a $`U`$. | [`simultaneous_avoidance`](Idempotent_Ultrafilters/Avoidance.lean#L43) |
| In particular, no free idempotent has a definition of the form $`\forall i\,\exists j\,[F_{i,j}(X)\in U]`$ for such a $`U`$. | [`AvoidsIdempotents.not_pi_two`](Idempotent_Ultrafilters/Prefix.lean#L206) |
| If $`q`$ is a free idempotent, a finite-to-one image of $`q`$ is an ordered product of two free ultrafilters. | [`Binary.split_product`](Idempotent_Ultrafilters/Binary.lean#L109), [`Binary.code_finite`](Idempotent_Ultrafilters/Binary.lean#L123), [`Binary.code_mem`](Idempotent_Ultrafilters/Binary.lean#L130) |
| For a selective $`p`$, if $`v`$ is free and $`X\in v\iff\exists Y\in p\;\Gamma(X,Y)`$ for an analytic relation $`\Gamma`$, then $`v`$ is generated from principal ultrafilters by taking $`p`$-limits and is not idempotent. | [`Selective.analytic_limit`](Idempotent_Ultrafilters/AnalyticLimit.lean#L42) |

**Why products?** For $`m>0`$ let $`a(m)`$ and $`b(m)`$ be the least and greatest positions occupied in the binary expansion of $`m`$. Set $`a(0)=b(0)=0`$. If $`q`$ is a free idempotent, then

```math
(a,b)_*q=a_*q\otimes b_*q.
```

Indeed, for fixed $`m>0`$, almost every $`t`$ with respect to $`q`$ is positive and divisible by $`2^{b(m)+1}`$ ([`Idempotent.multiples`](Idempotent_Ultrafilters/Binary.lean#L25)). Thus $`a(m+t)=a(m)`$ and $`b(m+t)=b(t)`$. Applying $`q+q=q`$ gives the displayed identity in precisely this order. Pulling a relation back along $`(a,b)`$ is a continuous substitution. A reduction of $`q`$ would therefore give a reduction of the product with the **same** quantifier prefix ([`ArithReducible.reindex`](Idempotent_Ultrafilters/Prefix.lean#L105)).

**Where does the oracle come from?** A free ultrafilter $`U`$ is a **P-point** if for every sequence $`A_n\in U`$ there is a single $`B\in U`$ with $`B\setminus A_n`$ finite for all $`n`$. If there is a P-point, [`PPoint.avoidsProducts`](Idempotent_Ultrafilters/PPoint.lean#L79) applies. If there is none, the proof chooses a minimal coded product for a [well-founded relation](Idempotent_Ultrafilters/Descent.lean) and takes an image of its inner factor. Any product reducible to this image would lie strictly below the chosen product ([`avoidance_of_no_ppoint`](Idempotent_Ultrafilters/Descent.lean#L117)).

### A formula for a family

For $`I=\omega`$ the continuous-map definition is equivalent to a syntactic one. A **primary formula** may quantify over numbers, use number and function parameters and ask whether

```math
\{m:t(m,X,B,\vec n)=0\}\in U,
```

where $`t`$ is primitive recursive relative to the input and parameter streams $`X,B`$. The query term itself cannot consult $`U`$. A formula may contain many such atoms.

| Statement | Lean declaration |
| --- | --- |
| A finite tuple of function parameters can be replaced by a single stream without changing the quantifier prefix. | [`Primary.Grammar.Statement.compress`](Idempotent_Ultrafilters/PrimaryGrammar.lean#L105) |
| A quantifier-free formula reduces to a single query. For any prescribed prefix, including the empty one, the formula and continuous-map definitions agree. | [`Primary.Formula.one_query`](Idempotent_Ultrafilters/NormalForm.lean#L213), [`Primary.atPrefix_iff`](Idempotent_Ultrafilters/NormalForm.lean#L289) |
| A family of subsets of $`\omega`$ is arithmetically reducible to $`U`$ if and only if it has a primary definition from $`U`$. | [`Primary.arith_iff_primary`](Idempotent_Ultrafilters/Primary.lean#L213) |
| Without oracle queries the arithmetic families are exactly those obtained from cylinders by a bounded finite number of successive countable unions and intersections. | [`Cantor.arithmetic_iff_cylinders`](Idempotent_Ultrafilters/CategoryHierarchy.lean#L157), [`Mixed.arithmetic_iff_ordinary`](Idempotent_Ultrafilters/PrimaryGraphClass.lean#L111) |

### Lean proofs of known results

In $`\mathsf{ZFC}`$ there are free idempotents ([`Blocks.exists_free_idempotent`](Idempotent_Ultrafilters/BlockTower.lean#L137)). The arithmetic theorem excludes definitions from particular oracles, not the ultrafilters themselves. The [internal existence proof](Idempotent_Ultrafilters/UniverseEllis.lean#L58) constructs a free idempotent on the real domain of any transitive model of $`\mathsf{ZF}`$ with choice.

A free ultrafilter, regarded as a subset of Cantor space, does not have the Baire property ([`Cantor.not_baire`](Idempotent_Ultrafilters/Category.lean#L102)). Every arithmetic family without an oracle is Borel. Consequently no free ultrafilter has such a definition, even with arbitrary real parameters ([`Cantor.not_arithmetic`](Idempotent_Ultrafilters/CategoryHierarchy.lean#L195)).

For a proposed definition $`X\in U\iff\forall i\,\exists j\,(\sigma_{i,j}\sqsubseteq X)`$ by finite binary strings, there is also a [direct diagonal argument](Idempotent_Ultrafilters/CategoryDiagonal.lean). The [effective version](Idempotent_Ultrafilters/DiagonalEffective.lean) finds a counterexample computable relative to the table of strings.

## Higher-order arithmetic

A category proof over the full power set produces a real at which the proposed definition fails. In a weaker system we must also prove that such a real exists **in the system**. Here a type $`1`$ function $`X`$ represents its zero set. The convention for a free ultrafilter functional $`U`$ of type $`2`$ is that $`U(X)=0`$ means the zero set belongs to the ultrafilter.

For a predicate $`P`$, **disagreement** means

```math
\exists X\in 2^\omega\;\neg\bigl(U(X)=0\ \longleftrightarrow\ P(X)\bigr).
```

The three columns below refer to the following presentations in `Idempotent_Ultrafilters.Higher`.

- [`Lambda.Strict.comparison`](Idempotent_Ultrafilters/LambdaStrictResults.lean#L51) uses three sorts: numbers, functions from numbers to numbers and functionals from such functions to numbers. It allows abstraction of numerical terms.
- [`Lambda.SK.comparison`](Idempotent_Ultrafilters/LambdaSKResults.lean#L46) uses all finite types with zero, successor, numerical recursion and the combinators $`S,K`$.
- [`Fc.Calibration.comparison`](Idempotent_Ultrafilters/FcCalibration.lean#L101) restricts the types of the combinators themselves to degree at most two. The six conclusions use one finite library of defining equations.

Each row asks whether the stated consequence follows from the freeness of $`U`$. No row asserts that $`U`$ exists. Write $`\mathsf{Truth}`$ for the assertion that every oracle has a compositional satisfaction set for arithmetic.

| Consequence | Three sorts | All finite types | Degree at most two |
| --- | :---: | :---: | :---: |
| 1. A search functional $`\mu`$ with $`(\exists n\,f(n)=0)\Rightarrow f(\mu(f))=0`$ for every $`f`$. | Yes | Yes | Yes |
| 2. Disagreement with each fixed arithmetic formula, allowing number and function parameters. | Yes | Yes | No |
| 3. Disagreement with every coded tree of each fixed finite height. | Yes | Yes | No |
| 4. $`\mathsf{Truth}`$. | No | No | No |
| 5. Disagreement with coded trees uniformly in the height, **assuming** $`\mathsf{Truth}`$. | Yes | Yes | Yes |
| 6. Disagreement with every valid coded satisfaction query, **without assuming** $`\mathsf{Truth}`$. | Yes | Yes | Yes |

The search in row 1 need not return the least zero. For the result in $`\mathsf{RCA}_0^\omega`$ see [Kre12, Theorem 3][search].

**Fixed versus variable height.** An internal node of a tree instructs us to take a countable union or intersection. A leaf makes a finite test of the input. In row 3 there is a separate assertion for each externally fixed $`k\in\omega`$. In row 5 a single sentence quantifies over the height, which may be nonstandard in a model. The [compiler](Idempotent_Ultrafilters/ArithmeticFullCompile.lean) turns each fixed arithmetic formula into a tree of fixed height. Its label function is primitive recursive relative to the parameters and does not depend on the input being tested.

A “No” in rows 2 and 3 means that **some instance** is not derivable. In the [degree-two countermodel](Idempotent_Ultrafilters/FcCalibration.lean#L81) the numbers are standard and the type $`1`$ objects are exactly the total recursive functions. On its binary inputs the same free ultrafilter functional is defined by a [parameter-free arithmetic formula](Idempotent_Ultrafilters/FcArithmetic.lean#L84) and by a [fixed-height tree with a primitive recursive label function](Idempotent_Ultrafilters/FcFullTreeCodes.lean#L83).

**Truth versus a query about truth.** The [predicate in row 6](Idempotent_Ultrafilters/SatReading.lean#L16) asks whether *some* satisfaction set for $`B\oplus X`$ answers the given formula and assignment positively. If there is no such satisfaction set, the predicate is false. Proving disagreement for this predicate does not require proving that satisfaction sets always exist. The [two-sorted calibration](Idempotent_Ultrafilters/SecondRecursionClosed.lean#L16) proves the equivalence of $`\mathsf{Truth}`$ and the existence of the $`\omega`$-jump for every oracle.

## Examples

**One bit or a transformed query?** Let $`U`$ be free. Suppose the only oracle atom allowed is $`X\in U`$, where $`X`$ is the input itself. A *positive* definition uses this atom only positively; a *signed* definition may also negate it. The other tests are arithmetic and contain no oracle. Then

```math
\text{positive direct definitions}
\ \subsetneq\ \text{signed direct definitions}
\ \subsetneq\ \text{primary definitions}.
```

The complement of $`U`$ as a family of sets witnesses the first strict inclusion. For the second take the image $`V`$ of $`U`$ under successor:

```math
X\in V\quad\Longleftrightarrow\quad\{n:n+1\in X\}\in U.
```

This uses one continuous query and no number quantifiers. The even numbers belong to exactly one of $`U,V`$. But the only free ultrafilter definable by a signed direct test is $`U`$ itself. See [`Primary.hierarchy`](Idempotent_Ultrafilters/PrimaryExtraSections.lean#L122), [`Primary.signed_iff_eq`](Idempotent_Ultrafilters/PrimaryExtraSections.lean#L98) and [`Cantor.shift_witness`](Idempotent_Ultrafilters/CategoryNarrow.lean#L179).

**Why exclude nested queries?** For $`U`$ as in the arithmetic theorem, $`U\otimes U`$ is not arithmetically reducible to $`U`$. Allowing just one query inside another gives the definition

```math
R\in U\otimes U
\quad\Longleftrightarrow\quad
\{i:\{j:(i,j)\in R\}\in U\}\in U.
```

Here the set submitted to the outer query is formed using the answers to the inner queries. A primary query term cannot do this.

**Why restrict the combinators, not just the variables?** Given a type $`2`$ functional $`F`$, write $`c_n`$ for the constant function with value $`n`$. The expression $`F(c_n)`$ is numerical. In the full finite-type calculus one can form the function $`n\mapsto F(c_n)`$. In the [degree-two model](Idempotent_Ultrafilters/FcDegreeWitness.lean#L55) there is a binary-valued $`F`$ for which no type $`1`$ term with parameter $`F`$ represents this function.

## Notation and definitions

**Images and limits.** If $`f:\omega\to I`$, then $`A\in f_*p`$ if and only if $`f^{-1}[A]\in p`$. The $`p`$-limit of a sequence $`(q_n)_{n\in\omega}`$ of ultrafilters is the ultrafilter $`v`$ given by $`A\in v\iff\{n:A\in q_n\}\in p`$. A free ultrafilter $`p`$ is **selective** if every $`f:\omega\to\omega`$ is constant or one-to-one on some member of $`p`$. The [analytic projection theorem](Idempotent_Ultrafilters/AnalyticLimit.lean#L42) uses the equivalent two-color formulation: every coloring of pairs admits a homogeneous member of $`p`$.

**Coding.** In the topological statements a bit is true for membership. In a numerical query the value $`0`$ represents membership. A cylinder $`[s]`$ consists of the binary streams extending a finite string $`s`$. A height bound on a construction from cylinders is common to all branches, not just finite on each branch separately.

In the table, names are relative to `Idempotent_Ultrafilters`. In the last four rows $`S`$ is the collection of reals of the model in question.

| Notation | Lean expression |
| --- | --- |
| $`U`$ is free, idempotent, or a P-point | `Free U`, `Idempotent U`, `PPoint U` |
| $`R\in V\otimes W`$ | `Product V W R` |
| $`f_*U`$ | `U.map f` |
| $`\mathcal D`$ is arithmetically reducible to $`U`$ | `ArithReducible U D` |
| $`U`$ avoids all ordered free products and all free idempotents arithmetically | `Simultaneous U` |
| $`v`$ belongs to the closure of the principal ultrafilters under $`p`$-limits | `Selective.Generated p v` |
| $`S=\mathcal P(\omega)^M`$ | `Universe.reals M` |
| $`\mathcal D`$ is definable in $`\mathcal A_U`$ with parameters | `Mixed.DefinableOn S U D` |
| $`Q(U)`$ on the real domain $`S`$ | `Mixed.AvoidsOn S U` |
| In $`M`$ some free $`U`$ satisfies $`Q(U)`$ | `Universe.HasWitness M` |

## Build and verify

With Git and elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Verify.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

The [toolchain](lean-toolchain) and [mathlib revision](lakefile.toml) are pinned. [Verify.lean](Verify.lean) audits the axiom dependencies of the imported library theorems and prints individual reports for selected declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) replays the compiled declarations in Lean’s kernel, starting from the external dependencies. Compiler-generated implementation helpers are excluded; no theorem may be excluded.

Use `import Idempotent_Ultrafilters` and `open Idempotent_Ultrafilters`. See [Results and hypotheses](RESULTS.md) for the individual constructions and their dependencies.

## References

- **DT18.** Mauro Di Nasso and Eleftherios Tachtsis. *Idempotent ultrafilters without Zorn’s Lemma*. Proceedings of the American Mathematical Society **146** (2018), 397–411. [Preprint](https://arxiv.org/abs/1701.03301). The question above is [(6) on p. 13 of the preprint][question], numbered (5) on p. 410 in the published version.
- **FNS25.** David Fernández-Bretón, Jareb Navarro-Castillo and Jesús A. Soria-Rojas. *Q-points, selective ultrafilters, and idempotents, with an application to choiceless set theory*. Journal of the London Mathematical Society **112**(2) (2025), e70249. [DOI](https://doi.org/10.1112/jlms.70249) · [Preprint](https://arxiv.org/abs/2412.13499). Theorem numbers here follow the preprint.
- **Kre12.** Alexander P. Kreuzer. *Non-principal ultrafilters, program extraction and higher order reverse mathematics*. Journal of Mathematical Logic **12**(1) (2012), 1250002. [DOI](https://doi.org/10.1142/S021906131250002X) · [Preprint](https://arxiv.org/abs/1109.4277).

[question]: https://arxiv.org/pdf/1701.03301#page=13
[conditional]: https://arxiv.org/pdf/2412.13499#page=23
[search]: https://arxiv.org/pdf/1109.4277#page=4
