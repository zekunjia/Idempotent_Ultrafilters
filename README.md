# Definability and existence of idempotent ultrafilters

There is a free ultrafilter $U$ on the natural numbers such that **neither an ordered product of two free ultrafilters nor a free additive idempotent is arithmetically reducible to $U$**. The same assertion holds for every P-point. The existence assertion does not assume there are any P-points.

The Lean 4 proof is [`simultaneous_avoidance`](Idempotent_Ultrafilters/Avoidance.lean). Its quantifier order is important: a single $U$ works for all the products, idempotents, quantifier prefixes and continuous maps.

## Guide to the main theorems

| Question | Lean entry points |
|---|---|
| Arithmetic definitions and a single oracle | [`simultaneous_avoidance`](Idempotent_Ultrafilters/Avoidance.lean), [`Primary.Grammar.Statement.compress`](Idempotent_Ultrafilters/PrimaryGrammar.lean) |
| Can a free ultrafilter exist without any free additive idempotent? | [`Universe.StrongLimit.separation_pair`](Idempotent_Ultrafilters/StrongSeparation.lean), [`Universe.Strict.strictness_of_ground`](Idempotent_Ultrafilters/UniverseStrict.lean) |
| What if definitions also quantify over sets of numbers? | [`Universe.independence_of_ground`](Idempotent_Ultrafilters/UniverseGround.lean), [`Universe.Fragment.of_constructible`](Idempotent_Ultrafilters/FragmentConstructible.lean) |
| What do weaker typed systems prove? | [`Strict.comparison`](Idempotent_Ultrafilters/LambdaStrictResults.lean), [`SK.comparison`](Idempotent_Ultrafilters/LambdaSKResults.lean), [`Fc.Calibration.comparison`](Idempotent_Ultrafilters/FcCalibration.lean), [`Second.closed_recursion_truth_iff_omega`](Idempotent_Ultrafilters/SecondRecursionClosed.lean) |

The arithmetic avoidance result is unconditional. The **nonprovability** directions for the set theories use a countable transitive model of ZFC with a strongly inaccessible cardinal. The forward implication from a free idempotent to a free ultrafilter is a [logical derivation](Idempotent_Ultrafilters/UniverseStrict.lean) without that hypothesis. In the typed systems the claims concern derivations and countermodels for specified calculi, not just truth over the standard natural numbers.

## What counts as a reduction?

Identify a set with its characteristic function. A family $D$ is arithmetically reducible to $U$ if there is a finite string of number quantifiers and a continuous map $F_a$ for each tuple $a$ such that

$$
X \in D \quad\longleftrightarrow\quad Q_1 a_1\cdots Q_k a_k\; [F_a(X)\in U].
$$

The maps may depend on the tuple, but the prefix is fixed for all inputs. Queries do not occur inside other queries. [`Primary.arith_iff_primary`](Idempotent_Ultrafilters/Primary.lean) gives an equivalent formula-based definition for subsets of the natural numbers.

[A complementary theorem](Idempotent_Ultrafilters/Constructible.lean) concerns the language with arbitrary set quantifiers. If all reals are constructible, then a **parameter-free definition** in this language picks out a free additive idempotent. Thus under this hypothesis, no free ultrafilter can exclude all idempotents definable using it. This is consistent with the arithmetic avoidance theorem: the two notions of definability allow different quantifiers.

Other parts develop selective limits, coherent families of finite sets, invariant probability laws on uncountable Boolean cubes, well-ordered finite-sums bases, forcing names, transitive models of set theory and higher-type arithmetic. For instance, [`Universe.InternalChoice.idempotent`](Idempotent_Ultrafilters/UniverseEllis.lean) proves that a transitive model of ZF with choice contains a free idempotent on its own real domain. [StrongLimit.independence](Idempotent_Ultrafilters/UniverseIndependence.lean) turns the model constructions into nonprovability over ZF with dependent choice and independence of mixed avoidance over ZFC, assuming a countable transitive ZFC model with a strongly inaccessible cardinal.

[`Universe.Collapse.build_models`](Idempotent_Ultrafilters/CollapseModels.lean) starts with a countable transitive ZF model with choice and an inaccessible cut. [StrongLimit.collapse](Idempotent_Ultrafilters/StrongCollapse.lean) uses an equivalent internal regular strong-limit hypothesis. It constructs a collapse extension and an inner model of ZF with dependent choice with the same reals and ordinals. [The inner model has no free ultrafilter](Idempotent_Ultrafilters/CollapseAvoid.lean).

[`Universe.selective_extension`](Idempotent_Ultrafilters/RawAdjoin.lean) constructs a countable transitive ZF extension with dependent choice, unchanged reals and ordinals, and a new selective ultrafilter. [`Universe.two_step`](Idempotent_Ultrafilters/TwoStep.lean) connects this to a second extension with choice and a short well-order of the reals. Under Ramsey regularity and local uniformization, [`Universe.ramsey_criterion`](Idempotent_Ultrafilters/RamseyCriterion.lean) characterizes existence of an idempotent in the selective extension by the existence of an internal endpoint ideal in its ground model. The collapse construction supplies [complete Ramsey regularity](Idempotent_Ultrafilters/CollapseCones.lean) and [local uniformization](Idempotent_Ultrafilters/CollapseUniform.lean), yielding the [criterion for every generic over this inner model](Idempotent_Ultrafilters/CollapseCriterion.lean). The paired-site argument below excludes the ideal.

[Internal analytic decisions](Idempotent_Ultrafilters/RelAnalyticObstruction.lean) cannot be dense and sound for an endpoint ideal in a countable transitive model with choice. The [collapse probability bound](Idempotent_Ultrafilters/CollapseProfiles.lean) constructs one external law under which the indicated signed closed sets of profiles have combined mass at most one half. A [charged presentation](Idempotent_Ultrafilters/SamplePresentation.lean) would instead give mass strictly above one half. The [obstruction](Idempotent_Ultrafilters/SampleObstruction.lean) allows different measures and generic families at different stages. The alternative [paired-site criterion](Idempotent_Ultrafilters/CollapseTwins.lean) reduces separation to generic pairs for ground-model masks only. The [paired-site construction](Idempotent_Ultrafilters/CollapsePairedSupply.lean) now supplies those pairs by using internal charges and finite windows of simultaneous returns.

[StrongLimit.separation_pair](Idempotent_Ultrafilters/StrongSeparation.lean) starts from a countable transitive model of ZF with internal choice and an uncountable regular strong limit. It constructs a countable transitive model of ZF with dependent choice containing a free ultrafilter but no free additive idempotent. A second countable transitive model with the same reals and ordinals satisfies choice and CH, contains free additive idempotents and has a witness to mixed nondefinability. This is a semantic model construction under the stated ground-model hypothesis.

[Typed arithmetic](Idempotent_Ultrafilters/LambdaArRows.lean) includes closed disagreement schemes for arithmetic predicates and fixed-height trees. [The uniform results](Idempotent_Ultrafilters/SatSentences.lean) allow nonstandard heights, formulas and assignments in the deciding models. Only the tree statement assumes [compositional truth](Idempotent_Ultrafilters/SatSyntax.lean), which [does not follow from existence of a free ultrafilter](Idempotent_Ultrafilters/SatNegative.lean). The six comparisons are also available with [three sorts and restricted term formation](Idempotent_Ultrafilters/LambdaStrictResults.lean), [all finite types and combinators](Idempotent_Ultrafilters/LambdaSKResults.lean), and [degree-two combinators](Idempotent_Ultrafilters/FcCalibration.lean). These proofs do not require arbitrary indexed numerical identities. The [two-sorted calibration](Idempotent_Ultrafilters/SecondRecursionClosed.lean) derives the equivalence of compositional truth and the omega jump from a finite library of defining equations.

Another way to see why an endpoint ideal is impossible is the [array exclusion](Idempotent_Ultrafilters/ArrayExclusion.lean). For one and the same probability law, [compact approximation and reflection](Idempotent_Ultrafilters/LawReflectBundle.lean) give mass strictly above one half, while [simultaneous returns and analytic obstruction](Idempotent_Ultrafilters/MassTagUpper.lean) bound it by one half. [The full-measure region](Idempotent_Ultrafilters/LawBorelBundle.lean) distinguishes arbitrary external samples from points coded in the model.

See [Results and hypotheses](RESULTS.md) for the proof structure, related theorems and the limits of the formalization.

## Build and verify

The package uses Lean 4.36.0 and the mathlib revision in [lakefile.toml](lakefile.toml). With Lean installed via elan, run these commands in this directory:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Verify.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

The first command downloads precompiled mathlib dependencies and can be omitted for a source build. The library uses `autoImplicit = false` and treats warnings as errors. [Verify.lean](Verify.lean) checks the axiom dependencies of exported theorems and prints individual reports for selected results. [Replay.lean](Replay.lean) rechecks the compiled declarations using Lean’s kernel, starting with only the external dependencies. It excludes compiler-generated implementation helpers and fails if any theorem is excluded. This is a second check by Lean, not an independent proof assistant.

To use the library:

```lean
import Idempotent_Ultrafilters

open Idempotent_Ultrafilters

#check simultaneous_avoidance
#check Cantor.strict_hierarchy
#check Words.Passing.coherent_family
#check Blocks.of_enumeration
#check Selective.analytic_limit
#check Law.table_law
#check Law.simultaneous_exclusion
#check Bases.Short.definable_idempotent
#check Constructible.plain
#check Constructible.RealsInL.idempotent
#check Constructible.VEqualsL.no_witness
#check ForcingName.ClosedNames.extension
#check Universe.InternalChoice.idempotent
#check Universe.separation_transfer
#check Universe.RealNames.exists_over
#check Universe.Site.generic_extension
#check Universe.Site.preserves_dc
#check Universe.selective_extension
#check Universe.ch_extension
#check Universe.two_step
#check Universe.generic_invariance
#check Universe.ramsey_recovery
#check Universe.ramsey_criterion
#check Universe.realInner.zf
#check Universe.strongLimit_iff
#check Universe.StrongLimit.collapse
#check Universe.Collapse.build_models
#check Universe.Collapse.family_captured
#check Universe.Wire.absorb
#check Universe.Collapse.completely_ramsey
#check Universe.Collapse.uniform
#check Universe.Collapse.criterion
#check Universe.Collapse.comparison
#check Universe.Rel.Computed.generated
#check Universe.Rel.no_analytic_witness
#check Universe.Rel.Profile.generic_half
#check Universe.Collapse.profile_bound
#check Universe.Collapse.charge_obstruction
#check Universe.Mass.Space.supremum
#check Universe.Mass.Space.Atlas.covers
#check Universe.Collapse.paired_of_atlas
#check Universe.Collapse.separation_of_paired_sites
#check Universe.Mass.full_law
#check Universe.Collapse.paired_supply
#check Universe.Collapse.no_idempotent
#check Universe.Collapse.no_coherent_arrays
#check Universe.Collapse.over_reals_first
#check Higher.Lambda.RecOnly.represent
#check Universe.StrongLimit.separation_pair
#check Universe.StrongLimit.independence
#check Universe.Pure.reflect_trace
#check Universe.Collapse.reflecting_stage
#check Universe.Collapse.separation_of_no_ideal
#check Universe.fragment
#check Universe.Cover.boundaries
#check Higher.Fc.free_implies_search
#check Higher.Fc.arithmetic_failure
#check Higher.Fc.no_satisfaction
#check Higher.Fc.sat_iff_omega
#check Higher.Fc.Henkin.trees_from_satisfaction
#check Higher.Fc.Henkin.coded_queries
#check Higher.Lambda.Henkin.Arithmetic.closed
#check Higher.Lambda.Henkin.finite_trees
#check Higher.Lambda.Henkin.no_satisfaction
#check Higher.Lambda.Henkin.trees_from_satisfaction
#check Higher.Lambda.Henkin.coded_queries
#check Higher.Lambda.Low.conservative
#check Higher.Lambda.Low.search
#check Higher.Lambda.Low.arithmetic
#check Higher.Lambda.Low.trees
#check Higher.Lambda.Low.coded
#check Higher.Lambda.Low.bounded
#check Higher.Lambda.Low.no_satisfaction
#check Higher.Lambda.CoreSearch.free_implies_search
#check Higher.Lambda.CoreSearch.free_comprehension
#check Higher.Lambda.Low.bare_comprehension
#check Higher.Fc.Degree.no_scalar_bracket
#check Higher.Fc.SmallSearch.free_implies_search
#check Higher.Lambda.CoreSearch.sigma_induction
#check Universe.SequenceSite.absolute
#check Universe.Collapse.over_reals_class_maps
#check Higher.Lambda.Henkin.Arithmetic.bare_closed
#check Higher.Lambda.Henkin.bare_trees
#check Higher.Lambda.Low.bare_arithmetic
#check Higher.Lambda.Low.bare_trees
#check Higher.Lambda.Low.bare_binary
#check Higher.Fc.SmallSearch.elementary_comprehension
#check Higher.Fc.SmallSearch.elementary_induction
#check Universe.ground_ctm_iff
#check Universe.independence_of_ground
#check Higher.Fc.IntoLambda.proof
#check Higher.Fc.Henkin.Chain.ElementaryBase.represent
#check Universe.Collapse.inner_regular
#check Universe.Collapse.over_reals_regular
#check Higher.Lambda.Henkin.trees_from_finite_tests
#check Higher.Lambda.Henkin.coded_from_finite_tests
#check Higher.Lambda.Low.trees_from_finite_tests
#check Higher.Lambda.Low.coded_from_finite_tests
#check Higher.Fc.Henkin.trees_from_finite_tests
#check Higher.Fc.Henkin.coded_queries_from_finite_tests
#check Universe.Strict.strictness_of_ground
#check Universe.Mass.FiniteSearch.System.stationary
#check Universe.Mass.FiniteSearch.System.Bundle.borel_reading
#check Universe.Mass.FiniteSearch.System.Bundle.half
#check Universe.EndpointIdeal.ordered_words
#check Primary.Grammar.Statement.compress
#check Higher.Lambda.Henkin.Arithmetic.compile_presented_full
#check Higher.Lambda.Strict.comparison
#check Higher.Lambda.SK.comparison
#check Higher.Fc.Henkin.BaireScheme.joint
#check Higher.Second.closed_recursion_truth_iff_omega
```
