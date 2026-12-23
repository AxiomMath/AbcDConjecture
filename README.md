# The abc…d-conjecture in Lean

A Lean 4 formalization of *The abc…d-conjecture* by Andrew Granville with Claude.

**Assembled by AxiomProver.**

The library proves every numbered theorem, proposition, lemma and corollary of the paper, Theorem V,
Inputs A–E, the function-field inequalities of Sections 1 and 3, the abc-conjecture (Conjecture 1), the
proved levels of Conjecture 2, the four-term case of the extended abc-conjecture (Theorem 2) and its
five-term analogue (Theorem 7.1) together with Proposition 6.1, and the claims of the remarks, including the
theorems of Green and of Corvaja–Zannier quoted in Remark 8.2.

Theorem 3 is proved via Input B, Theorem 4.1 via Input C, and Theorem 6.1 and Corollary 6.1 via Input D.
Remark 8.4 is proved as an implication whose hypothesis is Alpöge's announced bound.
The genus-one estimate in Remark 6.2 is proved in the form log rad(x) ≤ (r/m + o(1)) log H(x).
The main results depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Lean declaration |
| --- | --- |
| Introduction: Mason–Stothers theorem | [`AbcDConjecture.LogDet.mason_stothers`](AbcDConjecture/Geometry/LogDet/MasonStothers.lean#L47) |
| Conjecture 1 (abc) | [`AbcDConjecture.integer_abc`](AbcDConjecture/Arithmetic/Abc.lean#L33) |
| Introduction: Brownawell–Masser bound for a supplied set S | [`AbcDConjecture.LogDet.sUnit_height_le_choose_mul_max`](AbcDConjecture/Geometry/LogDet/SUnit.lean#L32) |
| Conjecture 2 (definition; proved levels 2 and 3) | [`AbcDConjecture.BrowkinBrzezinskiLevel`](AbcDConjecture/Arithmetic/BrowkinLevel.lean#L27)<br>[`AbcDConjecture.browkinBrzezinskiLevel_two_and_three`](AbcDConjecture/Arithmetic/BrowkinCases.lean#L23) |
| Theorem 1 | [`AbcDConjecture.global_integer_radical_bound`](AbcDConjecture/Arithmetic/Global.lean#L29) |
| Conjecture 3 (definitions: weights, weighted radical, level) | [`AbcDConjecture.Extended.weight`](AbcDConjecture/Extended/Weights.lean#L26)<br>[`AbcDConjecture.Extended.primeWeight`](AbcDConjecture/Extended/Weights.lean#L32)<br>[`AbcDConjecture.Extended.weightedRadical`](AbcDConjecture/Extended/Weights.lean#L37)<br>[`AbcDConjecture.Extended.Level`](AbcDConjecture/Extended/Weights.lean#L42)<br>[`AbcDConjecture.Extended.weight_bounds`](AbcDConjecture/Extended/Local/Cap.lean#L24) |
| Conjecture 3: comparison with Theorem 1 | [`AbcDConjecture.Extended.compare_levels`](AbcDConjecture/Extended/Local/Levels.lean#L101) |
| Theorem 2, the four-term table, and the bounded-gcd consequence | [`AbcDConjecture.Extended.four`](AbcDConjecture/Extended/Four/Theorem.lean#L54)<br>[`AbcDConjecture.Extended.primeWeight_four_table`](AbcDConjecture/Extended/Local/Table.lean#L52)<br>[`AbcDConjecture.Extended.four_of_bounded_gcd`](AbcDConjecture/Extended/Local/BoundedGcd.lean#L83) |
| Theorem 3 | [`AbcDConjecture.radical_bound_off_exceptionalHypersurface`](AbcDConjecture/Arithmetic/Nterms.lean#L30) |
| Corollary 1 | [`AbcDConjecture.finite_equalSums_integerPowers`](AbcDConjecture/Catalan/LikePowers.lean#L27)<br>[`AbcDConjecture.finite_signedPowers_of_large_exponent`](AbcDConjecture/Arithmetic/Rs.lean#L28) |
| Theorem 4 | [`AbcDConjecture.finite_fermatCatalan_powerValues`](AbcDConjecture/Catalan/PowerValues.lean#L58) |
| Theorem 5 (sparse forms and lattice width) | [`AbcDConjecture.Sparse.finite_affine_sparse_zeros`](AbcDConjecture/Sparse/Affine.lean#L27)<br>[`AbcDConjecture.Sparse.polyWidth_pos`](AbcDConjecture/Sparse/WidthGeometry/PolyPositive.lean#L23)<br>[`AbcDConjecture.Sparse.corners_le_terms`](AbcDConjecture/Sparse/WidthGeometry/CornersLeTerms.lean#L19) |
| Remark 1 | [`AbcDConjecture.Sparse.exists_rescaling_of_newtonDim_lt`](AbcDConjecture/Sparse/WidthGeometry/Rescale.lean#L69)<br>[`AbcDConjecture.Sparse.affine_hyperbola_ninth`](AbcDConjecture/Sparse/Hyperbola.lean#L204)<br>[`AbcDConjecture.Sparse.affine_width_one_example`](AbcDConjecture/Sparse/WidthOne.lean#L53) |
| Remark 2 | [`AbcDConjecture.Sparse.affine_pure_powers_width`](AbcDConjecture/Sparse/Simplex.lean#L49)<br>[`AbcDConjecture.Sparse.affine_like_powers_width`](AbcDConjecture/Sparse/LikePowers.lean#L38)<br>[`AbcDConjecture.Sparse.affine_cyclic_width`](AbcDConjecture/Sparse/Cyclic.lean#L46) |
| Remark 3 | [`AbcDConjecture.Sparse.finite_rationalPowerPoints`](AbcDConjecture/Sparse/WidthRational/Corollary.lean#L28)<br>[`AbcDConjecture.Sparse.finite_fermat_pairs`](AbcDConjecture/Sparse/WidthRational/Fermat.lean#L77)<br>[`AbcDConjecture.Sparse.affine_power_points_large_exponent_units`](AbcDConjecture/Sparse/Units.lean#L68)<br>[`AbcDConjecture.Sparse.affine_cubic_width_comparison`](AbcDConjecture/Sparse/Cubic.lean#L102) |
| Theorem V | [`AbcDConjecture.Normalization.vojta_relative`](AbcDConjecture/Normalization/TheoremV.lean#L36) |
| Proposition 2.1 | [`AbcDConjecture.Vojta.Geometry.Descent.rational_height_bound_of_big_resolutions`](AbcDConjecture/Descent/Noetherian.lean#L47) |
| Section 3: function-field inequality and the section-zero example | [`AbcDConjecture.functionFieldBounds`](AbcDConjecture/Geometry/FunctionFieldBounds.lean#L39)<br>[`AbcDConjecture.LogDet.three_section_zeros`](AbcDConjecture/Geometry/LogDet/SectionZeros.lean#L39) |
| Proposition 3.1 (with the curve case and the constant exception) | [`AbcDConjecture.logarithmic_determinant`](AbcDConjecture/Geometry/Determinant.lean#L57)<br>[`AbcDConjecture.LogDet.curve_logarithmic_bound`](AbcDConjecture/Geometry/LogDet/CurveLog.lean#L105)<br>[`AbcDConjecture.LogDet.constant_length_bound_failure`](AbcDConjecture/Geometry/LogDet/ConstantFailure.lean#L55) |
| Proposition 4.1 | [`AbcDConjecture.subsum_dvd_and_aeval_eq_zero_of_radical_bound`](AbcDConjecture/Arithmetic/Forced.lean#L42) |
| Remark 4.1 | [`AbcDConjecture.polynomialParametrization_reparametrization`](AbcDConjecture/Remarks/Reparametrization/PolynomialRelation.lean#L58) |
| Theorem 4.1 | [`AbcDConjecture.zeroSum_exceptionalLocus_threshold_and_radical_bound`](AbcDConjecture/Geometry/General.lean#L39)<br>[`AbcDConjecture.Threshold.zeroSum_threshold_and_all_radical_bounds`](AbcDConjecture/Geometry/Threshold/V2.lean#L74)<br>[`AbcDConjecture.Threshold.threshold_three`](AbcDConjecture/Geometry/Threshold/Three.lean#L24) |
| Definition 5.1 | [`AbcDConjecture.Identities.IsImprimitive`](AbcDConjecture/Identities/Definitions.lean#L45)<br>[`AbcDConjecture.Identities.IsPrimitive`](AbcDConjecture/Identities/Definitions.lean#L50) |
| Remark 5.1 | [`AbcDConjecture.Identities.exists_primitive_image`](AbcDConjecture/Identities/PrimitiveImage.lean#L92) |
| Lemma 5.1 | [`AbcDConjecture.Identities.primitive_degree`](AbcDConjecture/Identities/PrimitiveDegree.lean#L29)<br>[`AbcDConjecture.Identities.primitive_component`](AbcDConjecture/Identities/PrimitiveComponent.lean#L28) |
| Theorem 6.1 | [`AbcDConjecture.fourTerm_radical_exponent_sharp`](AbcDConjecture/Arithmetic/Abcd.lean#L62) |
| Lemma 6.1 | [`AbcDConjecture.fourTermPlane_logDegree_bounds_and_sharpness`](AbcDConjecture/Geometry/FourTermPlane.lean#L32)<br>[`AbcDConjecture.Plane.existsUnique_chartCurve_of_height_one`](AbcDConjecture/Geometry/Plane/ChartCurveEquation.lean#L32) |
| Remark 6.1 | [`AbcDConjecture.Examples.rational_plane_slope`](AbcDConjecture/Examples/PlaneSlope.lean#L27)<br>[`AbcDConjecture.Examples.exact_images`](AbcDConjecture/Examples/Images.lean#L162)<br>[`AbcDConjecture.Examples.parameter_data`](AbcDConjecture/Examples/ParameterData.lean#L102)<br>[`AbcDConjecture.Examples.conic_invariants`](AbcDConjecture/Examples/ConicInvariants.lean#L187)<br>[`AbcDConjecture.Examples.cubic_comparison`](AbcDConjecture/Examples/CubicComparison.lean#L40)<br>[`AbcDConjecture.Examples.examples_exponents`](AbcDConjecture/Examples/Sharpness.lean#L34) |
| Corollary 6.1 | [`AbcDConjecture.finiteIntegralImages`](AbcDConjecture/Images/Integral.lean#L21)<br>[`AbcDConjecture.finiteImages`](AbcDConjecture/Geometry/FiniteImages.lean#L32) |
| Remark 6.2 | [`AbcDConjecture.imageBox`](AbcDConjecture/Images/Box.lean#L43)<br>[`AbcDConjecture.Images.rational_suffices`](AbcDConjecture/Images/RationalSuffices.lean#L34)<br>[`AbcDConjecture.Images.rational_zero`](AbcDConjecture/Images/RationalZero.lean#L29)<br>[`AbcDConjecture.Images.rational_one`](AbcDConjecture/Images/RationalOne.lean#L32) |
| Remark 6.3 | [`AbcDConjecture.eighthPowerIdentitiesAndFiniteness`](AbcDConjecture/Images/Eighth.lean#L23)<br>[`AbcDConjecture.eighthPowerIdentities`](AbcDConjecture/Remarks/Identities/EighthPowers.lean#L26) |
| Lemma 6.2 | [`AbcDConjecture.Extended.weight_properties`](AbcDConjecture/Extended/Local/Properties.lean#L34) |
| Proposition 6.1 | [`AbcDConjecture.Extended.fullSpan_weight_bound`](AbcDConjecture/Extended/Granville/FullSpan.lean#L49)<br>[`AbcDConjecture.Extended.four_nonlinear`](AbcDConjecture/Extended/Four/Nonlinear.lean#L34) |
| Theorem 7.1 | [`AbcDConjecture.Extended.five`](AbcDConjecture/Extended/Five/Theorem.lean#L201)<br>[`AbcDConjecture.Extended.five_weights`](AbcDConjecture/Extended/Local/FiveWeights.lean#L79) |
| Lemma 8.1 | [`AbcDConjecture.unitFractionSums_chain_and_max`](AbcDConjecture/Catalan/Fractions.lean#L31) |
| Remark 8.1 | [`AbcDConjecture.Sparse.excluded_iff_vanishing_partition`](AbcDConjecture/Sparse/Partition.lean#L26)<br>[`AbcDConjecture.Sparse.affine_partial_power_family`](AbcDConjecture/Sparse/PartialFamily.lean#L49)<br>[`AbcDConjecture.Sparse.affine_common_factor_single_zero`](AbcDConjecture/Sparse/CommonFactor.lean#L32) |
| Lemma 8.2 | [`AbcDConjecture.Remarks.Fermat.diagonal_or_genus_degree_bound`](AbcDConjecture/Remarks/Fermat/Curves/Slope.lean#L39)<br>[`AbcDConjecture.finrank_eq_two_and_exists_cancel_of_genus_le_one`](AbcDConjecture/Geometry/FermatLines.lean#L45) |
| Remark 8.2 (Green; Corvaja–Zannier) | [`AbcDConjecture.Green.entire_curve_on_fermat`](AbcDConjecture/Green/Entire.lean#L41)<br>[`AbcDConjecture.EntireImages.exists_entire_low_genus`](AbcDConjecture/EntireImages/LowGenus.lean#L24)<br>[`AbcDConjecture.Remarks.Fermat.low_genus_curve_eq_diagonal`](AbcDConjecture/Remarks/Fermat/Curves/LowGenusLines.lean#L30)<br>[`AbcDConjecture.Corvaja.mixed_surface`](AbcDConjecture/Corvaja/MixedSurface.lean#L113) |
| Proposition 8.1 | [`AbcDConjecture.finite_nondiagonal_signedFermatPoints`](AbcDConjecture/Geometry/FixedExponent.lean#L87) |
| Theorem 8.1 | [`AbcDConjecture.finite_fourTerm_signedPowers`](AbcDConjecture/Arithmetic/Powers.lean#L30) |
| Remark 8.3 | [`AbcDConjecture.Remarks.fourPowers_in_exponent_ranges`](AbcDConjecture/Remarks/SmallExponents.lean#L42)<br>[`AbcDConjecture.Remarks.fourPowers_in_exponent_ranges_unconditional`](AbcDConjecture/Remarks/SmallExponents/Finiteness.lean#L64) |
| Remark 8.4 (Alpöge's announced bound) | [`AbcDConjecture.Remarks.AlpogeHeightBound`](AbcDConjecture/Remarks/Alpoge.lean#L34)<br>[`AbcDConjecture.Remarks.AlpogeFourTermHeightBound`](AbcDConjecture/Remarks/Alpoge.lean#L43)<br>[`AbcDConjecture.Remarks.finite_nondiagonal_signedFermatPoints_of_alpoge`](AbcDConjecture/Remarks/Alpoge.lean#L101)<br>[`AbcDConjecture.Remarks.fourTerm_signedPowers_bounds_of_alpoge`](AbcDConjecture/Remarks/Alpoge.lean#L132)<br>[`AbcDConjecture.Remarks.finite_fourTerm_signedPowers_of_alpoge`](AbcDConjecture/Remarks/Alpoge.lean#L274) |
| Section 9: the Wooley–Granville conjecture (definition; five-term case) | [`AbcDConjecture.Extended.WooleyGranvilleLevel`](AbcDConjecture/Extended/Local/WooleyGranville.lean#L24)<br>[`AbcDConjecture.Extended.WooleyGranvilleConjecture`](AbcDConjecture/Extended/Local/WooleyGranville.lean#L31)<br>[`AbcDConjecture.Extended.wooleyGranvilleLevel_four`](AbcDConjecture/Extended/Local/WooleyGranville.lean#L35) |
| Section 9: prime weights in the Wooley refinement | [`AbcDConjecture.Extended.wooleyExponent_properties`](AbcDConjecture/Extended/Local/Beta.lean#L22) |
| Input A | [`AbcDConjecture.Vojta.Unbounded.LinearForms.uniformFormsBound`](AbcDConjecture/Vojta/Unbounded/LinearForms/Bounds.lean#L24) |
| Input B | [`AbcDConjecture.Vojta.Unbounded.sharp_higher_abc`](AbcDConjecture/Vojta/Unbounded/SharpHigherAbc.lean#L24) |
| Input C | [`AbcDConjecture.Vojta.height_bound_on_open`](AbcDConjecture/Vojta/HeightBoundOnOpen.lean#L20) |
| Input D | [`AbcDConjecture.Vojta.Unbounded.minimal_four_term_exception`](AbcDConjecture/Vojta/Unbounded/Four/MinimalException.lean#L33)<br>[`AbcDConjecture.Vojta.Unbounded.primrec_four_term_degree_bound`](AbcDConjecture/Vojta/Unbounded/Four/MinimalException.lean#L25) |
| Input E | [`AbcDConjecture.Vojta.strong_bombieri_lang`](AbcDConjecture/Vojta/StrongBombieriLang.lean#L36)<br>[`AbcDConjecture.Plane.geometric_exception_closed_ne_univ`](AbcDConjecture/Geometry/Plane/GeometricException.lean#L32) |
| Remark 10.1 | [`AbcDConjecture.Vojta.Unbounded.LinearForms.jointRadicalBound`](AbcDConjecture/Arithmetic/JointRadical.lean#L23) |

## Building

The project depends on Mathlib, pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The bibliography is in [references.bib](references.bib).

## License

Apache License 2.0; see [LICENSE](LICENSE). Parts of the library are adapted from
[openai/math](https://github.com/openai/math) and from [ProjectVD](https://github.com/kebekus/ProjectVD);
[NOTICE](NOTICE) and [SOURCE-MAP.tsv](SOURCE-MAP.tsv) identify the adapted files.
