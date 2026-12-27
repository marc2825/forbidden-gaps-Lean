# Manuscript correspondence for 0.19.0

I denotes *Connectivity of words with forbidden gaps under adjacent transpositions*. II denotes *Distances between words with forbidden gaps under adjacent transpositions*. The numbering follows the submission manuscripts. See [all declarations](DECLARATIONS.md) for source locations and [AXIOMS.txt](AXIOMS.txt) for transitive dependencies.

See [Paper I](PAPER_I.md) for the current statement map of both editions, including extended Proposition 1.5, the real supremum, and the limit statements. This map takes precedence over the earlier construction notes below.

See the [Section 6 table](#equal-end-letters-in-paper-i-section-6) for Paper I, results 6.2–6.6 and full Proposition 6.7, including Theorem 6.4 and Lemma 6.5.

For the end of Section 6, see the [two variants](#two-filler-letters-and-two-ordered-rules-in-paper-i) with separate submission and full numbering.

See [Paper II](PAPER_II.md) for the statement-by-statement map in 0.18.0. It supplements the construction details below. In particular, the new results cover the literal hypotheses and conclusions, the low induced graph, the marked itinerary, and the equal-content convention of Lemma C.2.

## Coverage

| Paper | Result | Principal declarations | Scope |
|---|---|---|---|
| I, §1.1 and §2.1 | Paths, fixed content, gap reconstruction, admissibility | `Words.Reach.equivalence`, `Words.Reach.perm`, `Gaps.decode_coords`, `Gaps.coords_decode`, `Gaps.admissible_iff_bonds`, `Species.good_iff` | Three-letter model and the pair-dependent slot criterion |
| I, Theorem 1.1 | Components, uniqueness, standard word | `Classification.classification`, `name_unique`, `component`, `standard_main` in the same namespace | Complete in skeleton and gap coordinates on actual words |
| I, Corollary 1.2 | Component count and singleton specialization | `Counting.count_absent`, `count_components`, `count_singleton`, `keys_size`, `beta_correct` | Fixed-content formulas via finite convolution |
| I, Corollary 1.2 | Power series for fixed content and all lengths | `ComponentSeries.fixed_coefficients`, `generating_function`, `generating_function_f`, `corollary_1_2` | Complete, with the exact quotient by X and actual component counts |
| I, Corollary 1.3(a) | Linear bound, cubic total, boundedness and maximum | `Counting.count_no_iso`, `beta_le`, `total_correct`, `total_cubic`, `total_bigO`, `bounded_iff`, `band_maximum` | All assertions, explicit inequalities for growth |
| I, Corollary 1.3(b) | Central-binomial lower bound and formal denominator | `Counting.count_lower`, `ComponentSeries.f_support`, `jam_recurrence` | General lower bound and binary support |
| I, Corollary 1.3(b) | Unique positive root and uniqueness on the closed disk | `ComponentSeries.positive_root`, `dominant_root`, `reciprocal_interval` | Real and complex convergence, both uniqueness claims, and the numerical illustration |
| I, Corollary 1.3(b) | Component asymptotic and error | `ComponentAnalysis.corollary_1_3b`, `asymptotic`, `exponential_error`, `graph_asymptotic` | Complete, including the explicit leading constant and all larger-disk estimates used in the proof |
| I, Corollary 1.3(c) | Finite forbidden sets and exponential growth of the maximum | `ContentGrowth.corollary_1_3c`, `neighbor_test`, `exponential`, `peak_correct` | Both directions, with exponential bounds for every length |
| I, Corollary 1.3(d) | Positive multiples of three | `ContentGrowth.corollary_1_3d`, `thirds_beta`, `thirds_peak` | Unbounded example, exact count and maximum |
| I, Corollary 1.3 | Universal lower bound and comparison with the peak | `ContentGrowth.total_lower`, `total_le_contents_peak`, `peak_le_total`, `total_upper` | Every length including zero |
| I, Theorem 1.4 | Connectivity with a neutral letter when zero is allowed and disconnection under the stated positive counts when zero is forbidden | `Neutral.connected`, `Neutral.disconnected` | Both assertions |
| I, Theorem 5.1 | Neutral-letter criterion, every positive marker count and the exact obstruction component | `NeutralWalk.theorem_5_1`, `criterion_at`, `component_size`, `cube_edges`, `reach_criterion` | Both directions and the explicit family of counterexamples, including repeated vertices |
| I, Theorem 1.5 (full 1.6) | Main-component mass and sharpness | `Counting.main_mass`, `mass_sharp`, `mass_convergence`, `vertex_size`, `exceptional_injection`, `Mass.aggregate`, `MassCount.card_bound` | Both claims in cross-multiplied form on actual words, with rational cuts and an explicit convergence estimate |
| I, Lemma 2.1 | Integer intervals on a path | `Loads.distance`, `Loads.progress` | Complete in cumulative coordinates |
| I (4) and II (2) | Unrestricted fixed-skeleton distance | `PrefixDistance.prefix_formula`, `Species.formula`, `Species.lower` | Explicit three-letter formula, general lower bound and sum |
| I, Proposition 2.2 | Arbitrary species, slide classes and isometry | `Species.slide_iff`, `Species.isometry` | Complete |
| I, Corollary 2.3 | Transport between free slots in one compartment | `Transport.species_transport` | Complete |
| I, Lemma 2.4(a,b) and II, Lemma 2.3 | Legality of the two flip orientations | `Flip.flip_RL_LR`, `Flip.flip_LR_RL_iff`, `Flip.paper2_lemma_2_3` | Complete, including exterior cuts |
| I, §2.3 and II, §2.2 | Inversions, symmetry, walls and jams | `Gaps.inv_eq_pairCount`, `Flip.inv_slide`, `Flip.inv_flip`, `Symmetry.reach_sigma`, `Classification.wall_sigma`, `Classification.jam_sigma` | Includes the transformation of parameters |
| I, Lemma 3.1 | Exceptional classes | `Classification.closed`, `wall_match`, `jam_match`, `Counting.wall_nonempty_iff`, `wall_size_finite`, `wall_size_infinite`, `jam_nonempty_iff`, `jam_size` | Complete, including feasibility and word counts |
| I, Lemmas 3.2 and 3.3 | Terminal reduction and shape | `Reduction.reduce`, `Reduction.final_iff`, `Reduction.shape`, `Terminal.terminalShape` | Complete with the word-to-Boolean correspondence |
| I, Lemma 3.4 | Residual terminal words reach the standard word or a word with fewer inversions | `Classification.main_iff`, `Packing.from_contact` | Stronger first alternative by a different construction |
| I, Corollary 4.1 | Two-sided density bound and convergence equivalence | `Counting.population_exists`, `density_bounds`, `mass_criterion` | Both inequalities and both implications in integer form, for arbitrary sequences of positive particle counts |
| I, Proposition 6.1 | Components and isometry when zero is forbidden | `Zero.reach_iff_slideReach`, `SlideClasses.zero_components` | Complete |
| I, Figures 2 and 3 | Individual configurations | `Examples` | Nine finite checks. The count of 91 words is separate |
| II, Theorem 1.1 | Four orders, existence and exhaustiveness | `ExcessTable.theorem_1_1`, `ExcessTable.exhaustive`, `Metrics.excess_exists`, `Metrics.excess_order` | Complete with finite inequalities on the signed maxima for every rule allowing zero |
| II, Theorem 1.1, row 1 | Empty forbidden set | `Metrics.empty_excess` | Both zero entries |
| II, Theorem 1.1, row 2 | Finite initial interval containing 1 | `Batch.interval_pair`, `initial_orders` | Complete. E = 0 at every length and n ≤ Δ ≤ 12n from n ≥ 2(s+3) |
| II, Theorem 1.1, row 3 | Multiple bands with a consecutive pair | `Metrics.multiple_lower`, `Batch.multiple_orders`, `Bank.high_orders`, `Bank.multiple_orders` | Complete. For p,p+1 allowed, m allowed outside the zero band and n ≥ 6m+4, n/2 ≤ E ≤ Δ ≤ 1352000(p+1)²n. For gap one allowed the earlier sharper constants remain available |
| II, Theorem 1.1, row 4 | No consecutive allowed gaps | `Metrics.quadratic_lower`, `quadratic_orders` | Both quadratic orders with absolute constants for n ≥ 3 |
| II, §§1 and 4 | Stable inversions and marked coordinates | `Passage.stable_distance`, `exact_inversions`, `split_distance`, `mark_at`, `height_at`, `skeleton_distance`, `marked_distance` | All same-content pairs, including empty species |
| II, Theorem 2.1 | The classification restated from Paper I | `Classification.classification`, `Classification.component`, `Classification.standard_main` | Complete in the shared three-letter graph |
| II, Proposition 2.2 | Slide classes and isometry | `SlideClasses.slide_iff`, `SlideClasses.isometry` | Complete in the shared three-letter graph |
| II, §2 | Isometry of walls and jams | `Classification.blocked_isometry`, `Classification.blocked_iff` | Complete |
| II, §2.3 | Binary contents | `Metrics.binary_isometry` | Both metrics agree for abc = 0 and zero allowed |
| II, Lemma 3.1 | Contact in at most 2b slides and one flip | `Classification.short_contact`, `ShortTransfer.packet_cost` | Complete |
| II, Theorem 3.2 | Packing, distance to the standard word, diameter and maximum over contents | `Sweep.quadratic_path`, `Sweep.cost`, `Metrics.standard_bound`, `diameter_bounds`, `maximum_diameter` | Complete, including separate move budgets and explicit uniform quadratic bounds |
| II, Lemma 4.1 | Unrestricted factorization | `Passage.unrestricted_factorization`, `factor_routes`, `Factor.skeleton_sum` | Complete, by a three-phase stable sort |
| II, Proposition 4.2 | Gap one allowed | `Batch.proposition_4_2`, `Metrics.single_band` | Complete, including the manuscript constants 20b and 44n and the exact single-band diameter |
| II, Lemma 4.3 | Protected path with either or both ends guarded | `Collar.Trace.variation`, `Collar.Trace.frame_steps`, `Collar.protected_ends`, `Collar.lemma_4_3` | Complete. The insertion bound uses 4b in place of 4N. Only p and p+1 need to be allowed |
| II, Lemma 4.4 | Access to F and F′ | `Convoy.lemma_4_4`, `Convoy.middle`, `Convoy.access_exact`, `Convoy.access_iff`, `Convoy.access_polynomial` | Complete. Both ends can be installed with precisely their own inventory. Under the original thresholds two of each species remain |
| II, Lemma 4.5 | Aligned cells | `Partitioning.plan`, `Partitioning.target`, `Partitioning.sweep`, `Partitioning.lemma_4_5`, `Partitioning.polynomial` | Complete for X=o,R. The upper alternatives improve to h ≤ 3 or q < 2p. Each endpoint uses its own length |
| II, Lemma 4.6 | Fixed-projection transport | `Partitioning.vacancy_leg`, `Bank.passage`, `Bank.restore`, `Bank.large`, `Bank.route`, `Bank.lemma_4_6`, `Bank.transport` | Complete for R, o and L. Bank.transport has a disjunctive projection premise and an explicit coefficient |
| II, Theorem 4.7 | Pairwise additive error | `Bank.uniform`, `Bank.theorem_4_7`, `Bank.expand`, `Bank.quadratic_coefficient` | Complete. One coefficient for all contents, endpoints and allowed sets at fixed p ≥ 2 |
| II, Lemma A.1 | Exact cost of repeating a labeled L, including the stopped prefix | `Copies.lemma_A_1_lift`, `Copies.lemma_A_1_stop` | Complete for arbitrary K |
| II, Theorem A.2, first part | Pair excess at bounded minority | `Park.parking`, `Park.minority_path`, `Park.theorem_A_2` | Complete for p ≥ 1. Absolute constant 51 in the stated normalization |
| II, Theorem A.2, second part | Pair and diameter maxima over 1 ≤ r ≤ m | `Park.maxima`, `Park.compare`, `Park.first_pair`, `Park.lower`, `Park.minority_orders` | Complete. If 1 is forbidden, m ≥ 1 and n ≥ p+4 then n ≤ E ≤ Δ ≤ (24p+380)mn for the restricted maxima |
| II, Lemma A.3 | Access to the initial block LLRR | `Park.carry_in_context`, `Park.Seed.long_runs`, `Park.Seed.merge`, `Park.Seed.repeat_left`, `Park.Seed.lemma_A_3` | Complete. At most (864p+13752)n moves if a,c ≥ 2 |
| II, Corollary A.4 | Linear dependence on minority | `Park.corollary_A_4` | Complete by direct parking, with excess at most (24p+380)rn even for p=0 |
| II, Proposition A.5 | Packed LR bonds and a uniform reduction | `Corners.proposition_A_5`, `Corners.transfer_three`, `Corners.uniform_three` | Complete, including p=0 |
| II, Lemma A.6 | Translate a vacancy pile across any packed segment with free exterior cuts | `Pile.mixed`, `Pile.route`, `Pile.exact_slides`, `Pile.lemma_A_6` | Complete, in both directions with the same exact move counts |
| II, Theorem A.7 | Diameter excess | `Corners.theorem_A_7`, `Corners.linear_order`, `Corners.through_corner` | Complete, including the order for 1 forbidden |
| II, Corollary A.8 | Signed vacancy correction and bounded-b consequence | `Corners.corollary_A_8`, `Corners.at_content`, `Corners.refined_excess`, `Few.bounded_vacancies` | Complete. The last conclusion only needs 0 allowed |
| II, Proposition 5.1(a) and Remark 5.2(a) | Exact distances and endpoint membership | `OneRight.one_right_distances`, `OneRight.to_steps`, `OneRight.of_steps`, `OneRight.endpoints` | Complete for part (a) |
| II, Proposition 5.1(b) and Remark 5.2(b) | Three-particle distances and main membership | `TwoRight.two_right_distances`, `main_endpoints`, `initial_connected` | Exact legal and ambient distances for s ≥ 1 and N ≥ 0 |
| II, Proposition 5.1(c) | Two L particles and a high bond | `TwoLeft.high_pair_distances`, `Metrics.excess_high_band`, `high_excess` | Both exact distances, main membership and E ≥ q−2s |
| II, Proposition 6.1 | Bounded ambient distance | `Ratio.bounded_ambient`, `separated`, `unbounded` | Exact distances with the original band hypotheses and an unbounded ratio at fixed positive ambient distance |
| II, Proposition 6.2 | Four-particle example and the following inequality | `Four.four_distances`, `Four.gap_two` | Exact distances and Δ ≥ 4n−22 for K = {2}, n ≥ 8 |
| II, §6 | Diameter excess at K = {2} | `Metrics.two_diameter` | n−7 ≤ E ≤ 12n for n ≥ 6. Eventual equality is open |
| II, Proposition C.1 | Low graph, access and diameter | `Scan.packed_access`, `Metrics.low_access`, `low_diameter`, `low_upper`, `single_band`, `diameter_gap_one`, `excess_gap_one` | Complete for arbitrary K allowing zero and one |
| II, Lemma C.2 | Batch and reflection | `Batch.right`, `route_R`, `route_L`, `batch_counts`, `right_batch` | Complete for the canonical cleanings. D+4b suffices in place of D+8b, with precisely f flips |
| II, Theorem C.3 | Reduction of excess | `Metrics.reduce_to_packed`, `excess_reduction` | Unconditional reduction to A* when zero and one are allowed |
| II, Theorem C.3 | Counts and final bound | `Batch.low_counts`, `star_counts`, `main_cost`, `pair_bound`, `low_twenty` | Complete. Low endpoints require exactly f flips on the constructed path and at most D−f+12b slides. All main pairs satisfy d ≤ D+36n |

## Reading the formal statements

### Vertices and paths

`Words.Word` is a list of L, o and R. `Words.Swap` exchanges distinct adjacent letters. `Words.Edge P` requires both vertices to satisfy P. Reachability is the reflexive transitive closure, so vertices are assumed admissible when interpreting graphs. Every edge permutes the word. `u.Perm v` means the same content, equivalently the same counts by `List.perm_iff_count`. This gives the fixed-content interpretation even though the underlying relations range over all words.

`Compartments.Steps E u v n` counts exactly n edges. A zero-length path is reflexive. Metric assertions exhibit a path and give a lower bound for every competing length. Unrestricted competitors can use flips and visit other skeletons. No total distance convention on disconnected pairs is needed.

### Slide classes

The one-based particle xᵢ has list index i−1. The gaps z₀ through zₘ use their paper indices. `Slides.pre w i` sums the first i gaps and `PrefixDistance.profile` casts this to the integers. A slide changes one prefix by one. A flip leaves all gaps fixed. The distance sum uses prefixes 1 through m. `SameBand` requires every integer between two gaps to be allowed. `Block T m p r` describes the half-open interval [p,r) between consecutive singleton slots, with the appropriate endpoint convention. An empty interval between adjacent singleton slots contributes only 0 = 0.

`Compartments.at_boundary` derives prefix equality at each boundary from the actual compartment totals. The path construction temporarily enlarges each singleton interval to all nonnegative integers. `fixed_after` and `shortest_aux` keep its two incident prefixes fixed because the load algorithm moves only prefixes strictly different from their targets. `legal_render` checks the original restrictions. The theorem requires no additional hypothesis fixing those prefixes.

For I 2.2 the alphabet is `Option P`, with `none` the vacancy. Set F p q to the complement of the allowed set on constrained pairs and to the empty set elsewhere. This representation also permits arbitrary P. `Species.sk` retains the full ordered species list, and `Species.shadow` retains particle positions. Together they determine the word. A projected slide lifts in exactly one step. A particle swap becomes stationary under projection. `Species.contract` therefore covers all paths for the lower bound. Matching bands and compartment sums already imply equal vacancy totals. Free slots include unconstrained pairs and the two exterior slots. The implementation of I 2.3 also permits a designated pair for which every gap is allowed.

### Classification and alternative proofs

`Classification.HasClass` is independent of reachability. A wall has no RL descent and a nontight LR gap in a band excluding zero. `wall_coordinates` identifies the sorted skeleton and bond index a. `wall_room` proves that its band has two distinct elements.

For a jam, `Frame K w f l` specifies the first and last tight bonds, the constant outer particle runs, and the alternating positive gaps. The tuple `JamKey` has four fields. The block count h satisfies l−f = 2(h−1). The middle entries at offsets 2k and 2k+1 are respectively ℓₖ₊₁ and tₖ₊₁, padded by zero beyond the last block. They are stored as a single function. The fields r and s are the exterior vacancy sums. `Frame.counts`, `Frame.isolated`, `Frame.separators` and `Frame.exterior` prove these readings, including f = a−h+1. The case h = 1 has no separator. `Gaps.decode_coords` recovers the original word. The classification uses these coordinates directly and does not introduce a second syntax for the printed concatenation of factors.

`Blocked` means terminal, with at least one bond and no bond in the band of zero. Bracketed descents retain their positive gaps on each slide path. No flip can occur in such a class. The terminal shape proves that the blocked classes are exactly the walls and jams. The proof of the converse first produces an LR contact in mixed content. An ascending packed block grows by one particle at a time, using a descending block to cross vacancies when both cuts are free. The exterior length strictly decreases. The contact construction uses local obstructions before proving the classification, so it does not assume the classification. `classification` proves uniqueness of the name, membership of the standard word and the full component equivalence for every pair of admissible words of the same content.

The proof of I 1.4 uses a different path from the manuscript. A marker separates legality of the two subwords. Bring one marker to the front, then sweep the marker block through the remaining word. The processed prefix has the order o, R, L. Each incoming vacancy crosses L's and R's separately. The representative has all markers at the end. Both endpoints reach this representative, which suffices for connectivity.

### Word and component counts

`Counting.Sized P n` exhibits a finite set of size n whose membership is equivalent to P on the entire ambient type. `Sized.unique` makes the count unambiguous. `IsComponent` refers directly to the sets reached from admissible words of the prescribed content. `count_sets` transfers the enumeration of distinct, inhabited classification names bijectively to these sets. `LengthComponent` drops the three content restrictions and fixes length instead. `total_correct` proves the disjoint sum over contents.

`band_interval` identifies bands with nonempty maximal intervals in the complement of K. `iso_band` identifies the positive singleton bands. `beta_correct` counts the nonsingleton bands whose minima lie in [1,b]. For walls, `tailCount m b t` is zero if t exceeds b and otherwise equals the binomial with upper entry b−t+m and lower entry m. A finite band subtracts the tail at one past its maximum, and `WallBand.max_exists` supplies that maximum. For an infinite band only the first tail occurs.

For jams of h=n+1 blocks, `ValidKey` checks positivity, isolation at even offsets and zero padding. `weight_split` recovers the two ordinary sums of the entries and the exterior loads. `jam_size` decodes the two independent exterior compositions to actual words. To count keys themselves, `blocks` stores the n+1 ordered isolated values, and `freeVector` stores the n separator loads minus one followed by r and s. The inverse maps are proved in [KeyCode](ForbiddenGaps/KeyCode.lean). If L is the indicator series of positive isolated gaps, `ellCoeff` uses the finite Cauchy rule for L to the power h, with the unit series in degree zero. `jamCoeff` convolves this with the coefficients of yⁿ/(1−y)ⁿ⁺². No finiteness assumption on K is needed. The singleton formula uses (b+1−hℓ).choose h so that infeasible budgets give zero even with natural-number subtraction.

`count_components` proves the fixed-content coefficient formula in this finite form. There is no formal power series identity here for the sum over all lengths. `total_cubic` gives cₙ ≤ (n+1)³, and `total_bigO` gives cₙ ≤ 8n³ for n ≥ 1. `band_maximum` proves attainment. `count_lower` makes no uniqueness assumption on the chosen isolated gap.

### Main-component mass

`Vertex` and `Outside` refer to the actual graph and its main class. `shapes_size` counts skeletons with j LR pairs by two first-letter recurrences. `fiber_size` transports the j constraints by an index permutation. `W` enumerates the resulting gap tuples at fixed total and `vertex_size` proves the exact weighted sum. `exceptional_skeleton` and `exceptional_le` bound the exceptional layer by one fiber. For j ≥ 2, `exceptional_slot` rules out walls and proves that each of the j distinguished entries is allowed with a forbidden predecessor. `exceptional_injection` applies the original injection to actual gap tuples. The released vacancies go to the free exterior slot 0. The test for recovering selected positions concerns only the specified LR coordinates. The d=1 argument does not assume isolation.

`main_mass` gives positive counts in the denominators and the equivalent natural-number comparison max(a+c,ac) E ≤ V. For K={1}, a=1 and c=m−1, `mass_sharp` proves pV < qE whenever mp < q and b ≥ 2mq+2. `mass_convergence` gives k(V−mE) < V eventually for every positive k. These estimates prove sharpness and convergence via rational comparisons, with explicit thresholds. The development uses no real-valued limit or supremum API.

### Exceptional fractions

For I 4.1, let r be the number of allowed values through b outside the band of zero. A `Population` records positivity of a,c and the two exact cardinalities V and E. Its existence follows from the finite enumerations. The first LR gap is high in every exceptional layer. On the sorted skeleton with one bond, a high gap suffices. For a designated gap, the smallest total weight of r possible values is attained by the r largest ones. [SlotBounds](ForbiddenGaps/SlotBounds.lean) proves the corresponding inequalities by finite sums. With m = a+c, d = min(a,c), the resulting inequalities are

    r^m V ≤ choose(m,a) (b+1)^m E
    (b+1) E ≤ d m r V.

`Vanishes x y` requires positive denominators and, at every natural scale k, eventually k xᵢ ≤ yᵢ. This is the reciprocal-integer formulation of convergence to zero for nonnegative fractions. In [DensityLimit](ForbiddenGaps/DensityLimit.lean), the forward implication uses the scale 2ᵏ kᵏ+1 and the reverse uses k⁴. Neither direction requires a growth condition on m. A separate equivalence with a real-valued filter limit is outside the library.

### Packing and excesses

`Metrics.distance` is the least path length whenever a path exists. Its default value zero on unreachable pairs is never used to bound a main pair. `Pair` records the content of the first word, main membership of both and a permutation certificate. `PairExcess` is the maximum of the signed differences between legal and ambient distances. `DiameterExcess` is the maximum of the signed differences between the main diameter and B = ab+bc+ca. Maxima include witnesses. The E in this section is a diameter excess, distinct from the outside count in I.

The separate budgets in [Budgets](ForbiddenGaps/Budgets.lean) start from legal slides and flips. Reversal and reflection preserve them. After contact, an initial sort costs at most ac flips. During a left sweep, bringing the front L across q particles and restoring order after absorbing h positive new L particles costs (h+2)q ≤ 3hc flips. Each evacuated vacancy passes through the descending block at most once per sweep. The final step of each sweep also evacuates the remaining exterior vacancies. After reflection and a second sweep, they are already at the front. The two sweeps together cost at most 3bm slides and 6ac flips. Packing the initial runs and the final sort, together with the contact route, give the stated total. A separate ambient path handles missing particle species.

[Balanced](ForbiddenGaps/Balanced.lean) proves that the maximum main diameter over all contents of length n lies between floor(n²/3) and 9n². For no consecutive allowed values, n² ≤ 16 E ≤ 16 Δ and Δ ≤ 9n² for n ≥ 3. The quadratic upper bound is uniform in K. In the low graph, two complementary inversion counts give paths to opposite corners whose lengths sum to B. This proves the induced diameter when 0 and 1 are allowed.

### Unrestricted transport and low words

For II 4.1, [StableLabels](ForbiddenGaps/StableLabels.lean) assigns each occurrence the position of its counterpart in the target word. The order of labels on equal letters is preserved. [LabelCost](ForbiddenGaps/LabelCost.lean) bounds the inversion count by the length of any path to the target. Each inverted adjacent exchange removes one inversion. First exhaust those involving R, then those involving a vacancy, then those involving L.

The issue is whether another inversion could remain after the third phase. At the end of the first phase, for each R, either all later vacancies or all later Ls have larger labels. The first following non-R and the order within each letter give this alternative. [PhaseGuard](ForbiddenGaps/PhaseGuard.lean) shows that the next phase preserves it. The reversed comparison handles earlier occurrences. [PassiveOrder](ForbiddenGaps/PassiveOrder.lean) proves that after the second phase the projection without L is sorted. It stays sorted in the third phase. Thus the resulting path has minimum length and each leg is shortest. This proves the conclusion without constructing the manuscript's median path.

[PairProjection](ForbiddenGaps/PairProjection.lean) partitions inverted pairs by the letter that is absent from each pair. Write f for the distance after erasing vacancies, represented by `Passage.binary o u v`. The other two terms are the total horizontal and vertical mark displacements. [MarkedDistance](ForbiddenGaps/MarkedDistance.lean) reads each coordinate as a count in the literal word prefix. Marks and east steps are indexed from zero. The two outer skeleton distances add to f. The middle term has a common skeleton.

For II C.1, [TwoScans](ForbiddenGaps/TwoScans.lean) starts from the contact construction of Lemma 3.1. An R mark passes every L to its right, keeping a last contact for the reflected scan. When the moving R has an adjacent L predecessor, the two slides for one vacancy temporarily create a gap of one. The reflected scan preserves the packed condition on the part already cleared. Including access to the initial contact costs at most 6b slides and a+c+1 flips. Every LR bond of the resulting word has gap zero. Together with the exact low diameter B, this gives the claimed B+2η bound with η = 6b+a+c+1. Binary isometry covers missing species.

[CleanFactor](ForbiddenGaps/CleanFactor.lean) supplies two packed checkpoints with unchanged passive projections, a common skeleton and ambient total at most D+4b. Its middle path uses legal slides and has the ambient length when zero and one are allowed. This alone gives no legal path of comparable length on the outer legs. [PackedReduction](ForbiddenGaps/PackedReduction.lean) independently gives Δ(K,n) ≤ Δ(K*,n)+24n for K* = {k | k > 1}. It applies the two scans at the endpoints and charges the two access paths in both metrics.

### A single pass over the common subsequence

[CanonicalClean](ForbiddenGaps/CanonicalClean.lean) implements the paper's C_R. At a bond, `clean_bond` places the vacancies just beyond the following R. Elsewhere `clean_free` leaves the current letter fixed. The reflected function `leftClean` is C_L. The proof obtains paths between these particular words even if the original endpoints are illegal in the auxiliary graph. As in the paper, u and v have the same content in addition to equality of their projections.

[BatchSchedule](ForbiddenGaps/BatchSchedule.lean) compares the two initial R runs after a common prefix. Keep the shorter run and move the excess on the longer side past the next non-R letter. Extend the prefix by this letter. If the move was on the target side, reverse that part of the path. Each remaining letter is processed once. [BatchPrice](ForbiddenGaps/BatchPrice.lean) identifies the size of the run with the corresponding absolute R-coordinate displacement. The sum for the Ls is f and the sum for the vacancies is D−f.

After right cleaning, a [vacancy exchange](ForbiddenGaps/BatchVacancy.lean) costs at most one slide. For a [particle batch](ForbiddenGaps/BatchFlip.lean) write the change as P Rᵏ L Q to P L Rᵏ Q. If the last particle of P is L, translate its contact with the first R across the exposed s vacancies. After the k flips, return these vacancies across a single L. This costs at most 3s slides. If Q starts with t vacancies followed by R, restore those vacancies in t slides after the flips. The preceding particle is then R. Zero runs need no movement.

For a processed prefix P and the common list S of remaining non-R letters, [BatchCharge](ForbiddenGaps/BatchCharge.lean) uses the nonnegative allowance 3 trail(P) + 4 count_o(S) − lead(S). Extending the prefix by Rs cannot increase it. The allowance does not increase at a vacancy and drops by at least 3s+t at an L. Its initial value is at most 4b. [ExactCounts](ForbiddenGaps/ExactCounts.lean) proves that projecting the route to the skeleton forces the entire f-flip budget to be used.

The abstract proposition `Cleaning.RightBatch` from version 0.6.0 is discharged by [Batch.right_batch](ForbiddenGaps/BatchTheorem.lean). The earlier implications in `Cleaning` remain available. The new statements in `Batch` have no batch assumption. [BatchLegs](ForbiddenGaps/BatchLegs.lean) charges 5b on each outer leg, including one endpoint cleaning. The middle leg adds 2b. This gives a total overhead of 12b for low pairs. The two scans and the ambient triangle inequality add at most 4η for mixed main pairs. [GapOneBound](ForbiddenGaps/GapOneBound.lean) gives 4η+12b ≤ 36n in this application. In an initial band every endpoint is already low. These upper bounds make no claim of optimality.

### Exact distances

For II 3.1, `ShortContact` requires a slide path of length at most 2b, followed by either no move or one admissible flip. The initial word has both species and reaches the standard word. A packet of t vacancies moves through a distance of at most two slots at cost at most 2t. The general packet formula in `ShortTransfer.packet_cost` applies to the two resulting profiles. Legality of the realizing path is supplied separately by `packet_of_bands`.

For II 5.1(a), the left half in the older `OneRight` encoding is reversed. `read` restores the word. `legal_iff`, `read_step`, `full_step`, `to_steps` and `of_steps` compare both graphs with exact lengths. The public theorem uses the paper's a,b ≥ 1, zero allowed, and no two consecutive allowed values through b. It gives the constrained distance 2a(b+1), ambient distance 2b and both main memberships.

For II 5.1(b), let U be R oᴺ L oˢ R and V be L R oᴺ⁺ˢ R. `inside` counts the vacancies between the two R particles. Put q = min(N, max(inside−s, 0)). The potential equals the zero-based position of L plus N+q when an R precedes L and plus N−q otherwise. A flip across this boundary requires q = 0. Every legal edge decreases the potential by at most one. The difference at the endpoints is 3N+1. The matching path stores one vacancy beyond the final R, moves L left, solves the shorter instance and then restores the vacancy. The total distance is proved, as is the ambient distance N+1. The proof includes N=0 as a boundary case.

For II 5.1(c), [FirstLow](ForbiddenGaps/FirstLow.lean) detects a mandatory crossing. The first L cannot acquire a low LR bond by sliding across the forbidden gap s+1. At the change, the second L immediately precedes R and lies within s vacancies of the first L. Word statistics bound both legs of the detour. [HighDistance](ForbiddenGaps/HighDistance.lean) constructs a matching path of length (v+3)q+2(v−s), and gives ambient distance (v+1)q. The proof includes s=0. For II 6.1 reflection turns the last bond into the first one. A forbidden successor of the lower allowed gap suffices, giving D=v−s and d=2q+v−s. The manuscript takes q=N and s=v′.

For II 6.2 take the union of the regions before that crossing, one from each end. On exiting the union the source has skeleton LLRR and the flip creates two gaps at most s. The score counts vacancies between the two Ls and between the two Rs, plus RL inversions. A single swap changes it by at most one. At the crossing the score is at most 2s, so the two legs give d ≥ 4t+3v−5s+4. [FourTrail](ForbiddenGaps/FourTrail.lean) constructs the matching legal path and the ambient path of length v−s. The specialization for K = {2} is a lower bound. It makes no assertion about the proposed eventual equalities.

### Protected paths, vacancy piles and the reduction in 0.8.0

[FrontCost](ForbiddenGaps/FrontCost.lean) removes the first L and first R displacements in the vacancy coordinate from D. The remaining coordinate sum is subadditive. A change to the leading gap costs one of the removed terms. Thus the total variation of that gap is at most 2b + e. [EndTrace](ForbiddenGaps/EndTrace.lean) gives the same estimate at the other end. Guard insertion preserves variation at the opposite end, so both extra costs use the original path. The right guard is the reflection of the left one. The theorem with the manuscript's length bound states the original two-particle hypothesis.

[PilePath](ForbiddenGaps/PilePath.lean) splits a packed word into ascending blocks. [PileCharge](ForbiddenGaps/PileCharge.lean) gives a lower bound on slides from the particle-before-vacancy count. It upgrades the upper budgets to exact slide counts. For the new sweep, [PileGather](ForbiddenGaps/PileGather.lean) leaves a vacancy at the cut after a rotation, [PileSweep](ForbiddenGaps/PileSweep.lean) moves that vacancy through the core and [PileAccess](ForbiddenGaps/PileAccess.lean) repeats the sweep in the other orientation. The cost bound d ≤ f + 42bn is most useful for small b.

The four inputs to [StockReduction](ForbiddenGaps/StockReduction.lean) are `Minority K p A`, `Access K p E`, `Leg K p C R` and `Leg K p C o`. The proof takes the same constants for all rules allowing 0, p and p+1 for a given p ≥ 2. The resulting constant is A + 42(6p+4) + 4E + 4 + 3C. Version 0.9.0 supplies the first input unconditionally under these gap assumptions. The earlier reduction `Park.reduce_4_7` exposes the other three inputs. Version 0.11.0 proves all of them.

### Parking and access in 0.9.0

[ParkingIteration](ForbiddenGaps/ParkingIteration.lean) brings c right particles to the front of any main word in at most (6p+95)cn moves. [ParkingCross](ForbiddenGaps/ParkingCross.lean) scans with two L's separated by up to p vacancies. [ParkingSecond](ForbiddenGaps/ParkingSecond.lean) borrows one parked R and charges the next group only to newly parked R's. This avoids any assumption of main membership for the unparked suffix. [MinorityBound](ForbiddenGaps/MinorityBound.lean) joins the binary remainders and reflects the argument when necessary. The proof of A.4 precedes A.3 and uses neither A.3 nor the copying construction of A.1. The copying lemma is proved separately. The intermediate cost table of A.2 is omitted in favor of a direct proof.

[MinorityMax](ForbiddenGaps/MinorityMax.lean) defines the restricted pair maximum on actual words. The diameter maximum uses the full main-component diameter of each eligible content and subtracts ab+bc+ca before maximizing. The signed maxima exist for m ≥ 1 and n ≥ 2. [MinorityOrders](ForbiddenGaps/MinorityOrders.lean) uses the first consecutive pair to choose a witness for Proposition 5.1(a) when 1 is forbidden.

[EndSweep](ForbiddenGaps/EndSweep.lean) moves a block Q=LLRR across its entire prefix at a free right cut. [SeedSelect](ForbiddenGaps/SeedSelect.lean) bounds ambient displacements for prescribed front and back letters. [SeedPacked](ForbiddenGaps/SeedPacked.lean) and [SeedEdge](ForbiddenGaps/SeedEdge.lean) handle long runs and short prefixes. [SeedRight](ForbiddenGaps/SeedRight.lean) joins a second R at the left edge. [SeedMerge](ForbiddenGaps/SeedMerge.lean) and [SeedRepeat](ForbiddenGaps/SeedRepeat.lean) control merges toward the left. [SeedAccess](ForbiddenGaps/SeedAccess.lean) uses Lemma 3.1 to obtain the initial contact. Here `Park.Q` is LLRR. The longer factor `Stocks.Q p` is the paper's Q₀ in §4.

### Access to both ends and vacancy transport in 0.10.0

[StockChain](ForbiddenGaps/StockChain.lean) sets aside h consecutive contacts with h−1 calls to Lemma A.3 when h ≥ 2. The last call supplies two contacts. [StockSelection](ForbiddenGaps/StockSelection.lean) bounds the ambient cost of incorporating selected letters into a bounded factor. [StockMixed](ForbiddenGaps/StockMixed.lean) handles a mixed part by two changes. [StockScan](ForbiddenGaps/StockScan.lean) collects a prescribed number of vacancies while moving a packet to the left. [StockFixed](ForbiddenGaps/StockFixed.lean) places both ends at the front, then uses reflection to move the second end to the right with the first end fixed.

[StockAccess](ForbiddenGaps/StockAccess.lean) proves the exact access path under the original hypothesis. [StockThreshold](ForbiddenGaps/StockThreshold.lean) proves the equivalence for a main word when 0, p and p+1 are allowed. The sharp conditions are a,c ≥ 2p+23 and b ≥ 6p+4. They apply to access alone. With exactly those counts the final middle is empty. The manuscript's thresholds leave at least two of both species in the middle. A sufficient coefficient of n is 19683p²+237854p+810391. The short-window estimate uses Theorem 3.2. Larger windows use the bound from Corollary A.4.

The vacancy proof treats each aligned cell pair as a pair of words with equal skeletons, a contact in each, both exterior cuts free and one particle population at most M. [FlowCut](ForbiddenGaps/FlowCut.lean) splits the exact ambient distance at a cut through which d vacancies pass. [FlowDistance](ForbiddenGaps/FlowDistance.lean) separates staging, surplus transport and filling when the pile is large. [FlowLarge](ForbiddenGaps/FlowLarge.lean) controls one cell by a multiple of its two original lengths, independently of the size of incoming and outgoing piles. [FlowAligned](ForbiddenGaps/FlowAligned.lean) reverses a path when the first cell must receive vacancies from its right. It proves an excess of at most 2((24p+380)M+2)n for an arbitrary aligned sequence of total length n, without a meet construction.

[FlowReady](ForbiddenGaps/FlowReady.lean) gives the precise preparation hypothesis. A linear allowance A at each endpoint, common free exterior words and paired cells with the same skeleton suffice. For M=4p+1 the shape bound follows from Lemma 4.5 if p ≥ 2. [FlowReduction](ForbiddenGaps/FlowReduction.lean) lists the inputs still required in version 0.10.0. Version 0.11.0 proves them with M=2p−1 in the vacancy construction.

### Lemmas 4.5 and 4.6 and the complete distance table in 0.11.0

The two [packet inventories](ForbiddenGaps/CellPacket.lean) differ. When Y is R, the second counter r is the actual R count. When Y is the vacancy, r represents r+p−6 vacancies. Initially r=p+8, and the final r=8 leaves p+2 vacancies. The initial stock in both cases is exactly Q₀. [CellPlan](ForbiddenGaps/CellPlan.lean) moves the counter by the actual loan and repays it in the next piece. [CellCuts](ForbiddenGaps/CellCuts.lean) cuts at the physical L in both words.

The first sufficient group has h ≥ 2 and q ≥ p. It is split only when h ≥ 4 and q ≥ 2p. Its prefix before the last L has fewer than p copies of Y. That prefix gives up one L and receives just enough Y's to reach p. Its last column pays back these Y's and receives the L. The final deficient group receives two L's and p copies of Y, including when it is empty. The [canonical projection](ForbiddenGaps/CellPacked.lean) is L^h R^q for a moving vacancy and L^(h−1) o^(q−p) L o^p for a moving R. Right cleaning leaves these projections unchanged. Each cell starts with a physical L. The [preparation path](ForbiddenGaps/CellFactors.lean) costs at most (14238p²+114158p+226102)n at either endpoint.

[CellVacancy](ForbiddenGaps/CellVacancy.lean) uses these factors to discharge the vacancy preparation premise. [BankMetric](ForbiddenGaps/BankMetric.lean) interchanges the names of R and the vacancy only in the unrestricted graph. This yields the exact [cut and large-run distance identities](ForbiddenGaps/BankCut.lean). An incoming or outgoing R run may be longer than all the cells together. The recursion in [BankRoute](ForbiddenGaps/BankRoute.lean) chooses the orientation at each cut, emits the target run with its cell, and recurses behind the terminal guard. A short reset restores the moving packet. In particular the path does not require cumulative imbalances to have constant sign.

For long incoming runs the stage, [crossing](ForbiddenGaps/BankPassage.lean) and [refill](ForbiddenGaps/BankRefill.lean) account for exactly one ambient cost, plus bounded charges in the two cell lengths. [BankLarge](ForbiddenGaps/BankLarge.lean) supplies the single-cell premise of the earlier conditional reduction. [BankTransport](ForbiddenGaps/BankTransport.lean) uses reflection for L and gives the common coefficient 62136p²+538754p+904826. [BankUniform](ForbiddenGaps/BankUniform.lean) proves the uniform conclusion directly with coefficient 265188p²+2569266p+5965334. Neither an access nor a transport estimate remains as a hypothesis.

[BankOrders](ForbiddenGaps/BankOrders.lean) uses a witness p,p+1 for the consecutive pair and an independent allowed value m outside the zero band. The small witnesses p=0,1 use the existing gap-one result. [ExcessTable](ForbiddenGaps/ExcessTable.lean) proves exhaustiveness, existence of the two maxima and all four rows with explicit cutoffs. The signed maxima are over actual words and all contents at the specified length.

### Counting and growth in 0.12.0

[SeriesCoefficients](ForbiddenGaps/SeriesCoefficients.lean) defines L from the indicator of positive isolated gaps and W from the minima of nonsingleton bands missing zero. The coefficients of W are indexed by the local predicate `Counting.Start`. The earlier wall-band bijection and `Counting.beta_correct` identify these minima with the bands of the paper. The coefficient of G at every index is one. All three formal series have rational coefficients.

[SeriesContents](ForbiddenGaps/SeriesContents.lean) passes from fixed content to all lengths. The term with j+1 blocks requires both particle populations to be at least j+1. [SeriesBlocks](ForbiddenGaps/SeriesBlocks.lean) proves that its series is the j-th term of a geometric progression with first term X²LG⁴ and ratio q = X³LG. At degree n all terms with j ≥ n vanish. Truncating at n therefore proves the identity for that coefficient, with no analytic argument.

[ComponentGF](ForbiddenGaps/ComponentGF.lean) proves the displayed formula in Corollary 1.2. The last term uses `dropX`, which shifts coefficients down by one. The proof of `exact_division` shows that multiplication by X recovers the numerator uniquely. The denominators 1−X, 1−q and 1−f have constant term one. The equivalent expression for the jam contribution is X²LG³/(1−f), with f = X+X³L. The algebraic identities are written for the formula defining `Counting.total`. The result `ComponentSeries.corollary_1_2` uses 0 ∉ K to identify every coefficient with the number of actual length components. [SeriesRecurrence](ForbiddenGaps/SeriesRecurrence.lean) verifies the binary support of f, the shift by one of S* from the paper and a recurrence for the jam contribution.

[LengthMaximum](ForbiddenGaps/LengthMaximum.lean) proves that the maximum M(n) is attained and counts components of actual words when 0 ∉ K. It proves binomial(n+2,2) ≤ cₙ and M(n) ≤ cₙ ≤ binomial(n+2,2) M(n). [ExponentialBounds](ForbiddenGaps/ExponentialBounds.lean) gives 2^⌊(n+1)/(ℓ+4)⌋ ≤ M(n) ≤ cₙ ≤ 3ⁿ for every positive isolated allowed gap ℓ. The lower bound pads only the left population. The upper bound maps unrestricted words to their reachable sets. The argument uses no estimate of the dominant root.

[FiniteDichotomy](ForbiddenGaps/FiniteDichotomy.lean) proves Corollary 1.3(c) including the equivalent forbidden-neighbor condition. [PeriodicGaps](ForbiddenGaps/PeriodicGaps.lean) proves part (d) and gives M(n) = max(1, ⌊n/3⌋) for the positive multiples of three. Natural subtraction in the formula β(b) = ⌊(b−1)/3⌋ treats the case b=0 as zero.

[RealGapSeries](ForbiddenGaps/RealGapSeries.lean) evaluates L with the very same indicator `Counting.atom`. The evaluation uses a real sum, separate from the formal algebra above. The series converges and is continuous on each [0,r] with r < 1. It is nondecreasing, hence x+x³L(x) is strictly increasing. [PositiveRoot](ForbiddenGaps/PositiveRoot.lean) uses a single isolated value to obtain a compact bracket for a unique root ρ in (0,1). [DiskRoot](ForbiddenGaps/DiskRoot.lean) proves absolute convergence in the open unit disk and uniqueness of this root on the closed disk of radius ρ. The argument bounds |1−z| by 1−ρ and uses the real part of z. [RootExample](ForbiddenGaps/RootExample.lean) proves the polynomial identity for K = {2,4} and rational bounds on the reciprocal root.

### Coefficient asymptotics in 0.13.0

The statements below use the namespace `ComponentAnalysis`. The only hypotheses of `corollary_1_3b` are 0 ∉ K and `Counting.Iso K l`. The length counts in the asymptotic are certified by `Counting.Sized (Counting.LengthComponent K n)`. The root equation, leading constant and uniqueness appear explicitly in `asymptotic`. The result `graph_asymptotic` applies to any enumeration proved to count these same component sets.

| Step | File | Result |
|---|---|---|
| Evaluate series with rational coefficients | [ScalarEvaluation](ForbiddenGaps/ScalarEvaluation.lean) | `Evaluates.mul` uses the absolutely convergent Cauchy product |
| Analyticity on the unit disk | [WeightFunctions](ForbiddenGaps/WeightFunctions.lean) | `radius_one`, `diff_value`, `diff_F` cover arbitrary binary weights and f |
| Identify the function near zero | [LengthEvaluation](ForbiddenGaps/LengthEvaluation.lean) | `eval_counts` and `cleared_identity` use cₙ ≤ 3ⁿ |
| Prove simplicity | [SimpleRoot](ForbiddenGaps/SimpleRoot.lean) | `derivative_cast`, `derivative_lower`, `simple_zero` give f′(ρ) ≥ 1 and a nonzero denominator derivative |
| Continue beyond ρ | [RootNeighborhood](ForbiddenGaps/RootNeighborhood.lean) | `larger_disk` finds R in (ρ,1) on which the divided difference of f never vanishes |
| Compute the principal part | [PoleCoefficient](ForbiddenGaps/PoleCoefficient.lean) | `quotient_at_root` gives ρC, and `leading_pos` proves strict positivity |
| Remove the pole | [PoleRemainder](ForbiddenGaps/PoleRemainder.lean) | `remainder_diff` and `local_subtraction` identify a holomorphic continuation of the difference |
| Identify its Taylor series | [CoefficientTransfer](ForbiddenGaps/CoefficientTransfer.lean) | `extend_expansion` uses the Cauchy expansion on a closed disk and uniqueness at zero |
| Control every coefficient | [LengthError](ForbiddenGaps/LengthError.lean) | `error_radius`, `exponential_error` give a common R and a separate constant for each smaller interior radius |
| Recover the manuscript statement | [LengthAsymptotic](ForbiddenGaps/LengthAsymptotic.lean) | `normalized_limit`, `ratio_limit`, `equivalent`, `asymptotic`, `graph_asymptotic`, `corollary_1_3b` |

The error bound holds for every n and every ρ < s < R with a positive constant M depending on s and the fixed rule. The proof also gives summability of the absolute error weighted by sⁿ for each 0 < s < R. It makes no claim about uniform constants over different forbidden sets.

## Theorem 5.1 of Paper I

The namespace for the new files is `NeutralWalk`. A predicate `C p q` records a constrained ordered pair and `A p q k` means that k belongs to its allowed set. Values of A outside C never affect legality. The species type can be arbitrary because each proof uses only a finite word. In particular the statements apply to the finite P of the paper. They require neither decidable arc membership nor finite allowed sets.

| Mathematical step | Lean declarations | File |
|---|---|---|
| Factors, legal vertices, induced edges and paths | `Legal`, `exchange_iff`, `Path.perm`, `reorder` | [WalkGraph](ForbiddenGaps/WalkGraph.lean) |
| Bond condition at the first particle, separation by x | `entry`, `legal_cons`, `cut`, `prefix_free`, `suffix_free` | [WalkFactors](ForbiddenGaps/WalkFactors.lean) |
| Move one chosen marker to the left end | `free_side`, `bypass`, `expose`, `bring_aux`, `bring` | [WalkFront](ForbiddenGaps/WalkFront.lean) |
| No three-arc walk implies universal connectivity | `sink`, `arrange`, `shift`, `sweep`, `normalize`, `connected` | [WalkSweep](ForbiddenGaps/WalkSweep.lean) |
| Repeated obstruction with exactly e markers | `barrier_zero`, `train_count`, `train_legal`, `train_unique` | [WalkBlocks](ForbiddenGaps/WalkBlocks.lean) |
| Exchanges inside and between blocks | `block_step`, `separator_step`, `train_step`, `enclosed` | [WalkObstruction](ForbiddenGaps/WalkObstruction.lean) |
| Exact reachable set, adjacency and cardinality | `component`, `cube_edges`, `component_size` | [WalkComponent](ForbiddenGaps/WalkComponent.lean) |
| Fixed content, converse, fixed e and the original equivalence | `content_iff`, `nonempty_content`, `obstruction`, `criterion_at`, `theorem_5_1` | [WalkTheorem](ForbiddenGaps/WalkTheorem.lean) |

### Reading the proof

The assumption `¬ Three C` excludes walks with repeated vertices too. At any arc p → q, either p has no incoming arc or q has no outgoing arc. Before moving a chosen marker past p, transfer a potentially forbidden gap to the unconstrained side. The proof inducts on a prefix separated from any extra trailing vacancies. It therefore covers transfers that increase the total number of letters to the left of the marker.

Next sweep that marker to the right. When a vacancy must cross a packed prefix, select successive sinks among its letters until no arc points forward in the reordered prefix. The vacancy can now move through it. Other markers can join the packed part. The final packed parts may have different orders, but all their permutations are legal when zero is allowed. The proof uses no global choice of a canonical order on P.

Conversely, take a walk p → q → r → s. Forbid gaps 1 and 3 on every arc. Each block has the form p oo q (x o or o x) r oo s. Insert two vacancies between consecutive blocks. All legal exchanges of an encoded word change a single orientation. Each such change is possible. This gives an exact identification of the component with the e-dimensional hypercube, even when some vertices coincide or C contains additional arcs. The packed word with the vacancies first and markers last lies in another component.

### What the statements assert

- `theorem_5_1` proves the full equivalence and constructs the obstruction for every e ≥ 1. `Universal` quantifies over families with zero allowed on C and pairs of legal words of the same content containing x. `nonempty_content` separately guarantees existence of a legal word.
- `criterion_at` proves the equivalence for each prescribed positive marker count. `component_size` gives an injective indexing by `Fin (2 ^ l.length)` whose range is exactly the component. The length of l is the marker count by `train_count`. These refinements are additional results of the formalization. No claim of priority is made.
- The disconnection witness uses a particular choice of A and a particular content for each e. The theorem does not assert disconnection for every choice when a three-arc walk exists.

### Agreement with the common word graph

[WalkCompatibility](ForbiddenGaps/WalkCompatibility.lean) proves `swap_iff`, `Path.reach`, `path_iff`, `reach_criterion`, `reach_obstruction` and `reach_component`. The earlier relation `Words.Reach` includes the empty path at any word. Here `Path` records legality even at length zero. The two coincide on legal initial words. None of the statements about connectivity quantifies over an illegal initial vertex.

## Equal end letters in Paper I, Section 6

The numbering agrees through Proposition 6.6. Full Proposition 6.7 on the shortest disconnected contents appears only in the longer manuscript. Proposition 6.7 in the submission treats a different problem. New declarations are in `EqualEnds`. The [declaration index](DECLARATIONS.md) links to individual source lines and lists the transitive axioms.

| Result | Key declarations | Formal scope |
|---|---|---|
| Word graph | [EqWords](ForbiddenGaps/EqWords.lean) `legal_iff`, `legal_code`, `counts_iff` | Actual infixes, all three counts, outer flags, and the empty word |
| Projection and lifting | [EqLift](ForbiddenGaps/EqLift.lean) `travel_code`, `reach_code`, `trap_code` | Equivalence of paths on words and rows, separately for slides and unrestricted exchanges of legal words |
| Proposition 6.2 | [EqBinary](ForbiddenGaps/EqBinary.lean) `binary_iff`, `binary_isometry` | Arbitrary forbidden sets, including zero. The same shortest length holds in the induced and ambient graphs |
| Proposition 6.2, count | [EqCount](ForbiddenGaps/EqCount.lean) `label_exists`, `label_realize`, `binary_count`, `binary_full` | Exact partial binomial sum for one forbidden load r ≥ 2 and the saturated count 2^(m−1) |
| Proposition 6.3(a,b) and converse | [EqExact](ForbiddenGaps/EqExact.lean) `universal`, `five_letters` | All positive marker counts and the specified two words when 1 is forbidden |
| Proposition 6.3(c) | [EqFamily](ForbiddenGaps/EqFamily.lean) `family_injective`, [EqPocket](ForbiddenGaps/EqPocket.lean) `family_vertex`, `pocket_component`, `outside_vertex`, `pocket_outside` | Exact component of ℓ distinct words for every positive isolated load ℓ, with the comparison word |
| Theorem 6.4 | [EqExact](ForbiddenGaps/EqExact.lean) `exact_connectivity`, [EqCriterion](ForbiddenGaps/EqCriterion.lean) `thresholds_iff` | Both directions of the content criterion, including empty threshold sets |
| Examples after Theorem 6.4 | [EqCompartments](ForbiddenGaps/EqCompartments.lean) `example_two_four`, `example_one` | General thresholds for K = {2,4} and the three exceptional vacancy counts for K = {1} at (p,e) = (3,1) |
| Slide classes before Lemma 6.5 | [EqShortest](ForbiddenGaps/EqShortest.lean) `word_slide_classes`, [EqAttain](ForbiddenGaps/EqAttain.lean) `attainable`, `interval_test`, [EqCompartments](ForbiddenGaps/EqCompartments.lean) `word_checks` | Preserved markers, bands and compartment sums. Exact attainable interval and the trapping test for the whole word |
| Lemma 6.5 | [EqExact](ForbiddenGaps/EqExact.lean) `trapped_classes`, `WordTrap.closed` | Existence of a trapped class iff condition (i) holds. Full paths cannot escape a trapped slide class |
| Proposition 6.6 | [EqExact](ForbiddenGaps/EqExact.lean) `mobile_words`, `four_words`, `deleted`, [EqCut](ForbiddenGaps/EqCut.lean) `home_ok` | Nontrapped component, projection to the integer path, lifts of the surviving edges, and the exact deletion rule |
| Full Proposition 6.7(a) | [EqPacked](ForbiddenGaps/EqPacked.lean) `at_most_two`, `no_vacancies` | All stated small contents, including no vacancies with no markers |
| Full Proposition 6.7(b) | [EqWitness](ForbiddenGaps/EqWitness.lean) `flanked_word`, [EqPacked](ForbiddenGaps/EqPacked.lean) `packed_ok` | Failure to reach the exact reference word implies two isolated inner gaps flanking a forbidden occupied gap in the source word |
| Full Proposition 6.7(c) | [EqFamily](ForbiddenGaps/EqFamily.lean) `framed_injective`, [EqPocket](ForbiddenGaps/EqPocket.lean) `framed_vertex`, `framed_component` | Exactly k+1 words, with distinct wall loads permitted and arbitrary forbidden middle load k |
| Full Proposition 6.7, conclusion and examples | [EqMinimum](ForbiddenGaps/EqMinimum.lean) `shortest_five`, `shortest_positive`, `shortest_exists`, `minimum_two_four`, `minimum_two_three_five` | Least disconnected length over positive marker counts, attainment, and the examples of lengths 13 and 15 |

### Reading the formal statements

The letters `dot`, `o` and `x` are a, b and c in the paper. The predicate `A` means allowed. Its complement is K. `Counts p q e` records ordinary letter counts. `Reach` uses the induced path relation on admissible words, including at length zero. `Travel A false` permits exactly the swaps involving b. Setting e = 0 gives binary words with a playing the role of 1 and b the role of 0. `Length (fun _ => True)` allows any gap.

The signed argument of `Agree` is the incoming difference of vacancy totals. Matching the bands forces equal loads at rigid positions. Requiring the difference to vanish at every such position and at the end therefore means equality of every compartment sum. The sum of the absolute prefix discrepancies is a lower bound on the number of transfers. A local descent exists at one end of any nontrivial matching pair. For binary words each transfer lifts to exactly one swap. With markers a lift may require within-bin shuffles, so the bin path length is not asserted to be a word distance in that setting.

For the count, `n = m − 1` and `q = b`. The list `choices n k` has no repeated labels. Every vertex has a listed label, each label has a vertex, and vertices are connected exactly when their labels agree. `choose` is defined by Pascal's recursion. `binary_count` sums over a range with the upper limit included. The parameter `k` of this last theorem is the single forbidden value r.

For the criterion, `Thresholds` uses finite minima. An absent minimum for a threshold that must be reached makes that alternative false. An absent h makes the upper comparison true for every positive q. `Budget` eliminates the finite minima by witnesses, with equivalence proved in `thresholds_iff`. `Gate A q i` represents the edge with **smaller** endpoint i, so the paper's j equals i + 1. For the trapping test, `Window` sums the endpoints of the other bands after intersecting each with [0,S], where S is the compartment total. No nonnegative load in a feasible distribution can exceed S. This handles the infinite endpoints exactly and natural subtraction clips the lower bound at zero.

The proof of the content criterion uses explicit transfers and separating rigid bins. The interval test is proved separately via the shortest-path construction. All of these are general proofs. No bounded search is used as an assumption.

## Two filler letters and two ordered rules in Paper I

The numbering follows the two manuscript versions. All declarations below are in the namespace `TwoRules`. Both propositions are proved for words of arbitrary finite length. No bound is placed on the forbidden sets.

| Manuscript | Main declarations and source | Scope |
|---|---|---|
| Full Proposition 6.8, absent from the submission | [PairDividers](ForbiddenGaps/PairDividers.lean) `two_fillers_pattern`, [PairFillers](ForbiddenGaps/PairFillers.lean) `two_fillers_forbidden`, `two_fillers` | Both directions with the original four-letter avoidance test, content equality, base reachability and chamber counts. Only LR is constrained, and zero is allowed. |
| Jam expression used in that proposition | [PairPattern](ForbiddenGaps/PairPattern.lean) `pattern_iff`, [PairDividers](ForbiddenGaps/PairDividers.lean) `divider_count`, `mem_dividers`, `Jam.dividers_eq` | The global block expression and the local test agree on legal complete rows. The h bonds of a jam have 2h delimiters. |
| Adjacent filler exchanges | [PairMeeting](ForbiddenGaps/PairMeeting.lean) `meet_iff`, [PairAdjacent](ForbiddenGaps/PairAdjacent.lean) `adjacent_iff` | Fillers of ranks k and k+1 can meet exactly when no jam delimiter separates them, for 0 < k < b. |
| Lifting and color permutations | [PairLift](ForbiddenGaps/PairLift.lean) `Walk.lift`, `Walk.down`, [PairChambers](ForbiddenGaps/PairChambers.lean) `Chambers.reorder`, [PairDye](ForbiddenGaps/PairDye.lean) `Reorder.realize` | Preserve the projection while realizing every permutation allowed by the chambers. |
| Full Proposition 6.9, submission Proposition 6.7 | [PairTheorem](ForbiddenGaps/PairTheorem.lean) `two_sided`, `classify` | LR and RL may have different allowed sets. Both must contain zero, and neither can have an isolated element. The component criterion includes cases (i) and (ii). |
| Case (i) | [PairLow](ForbiddenGaps/PairLow.lean) `Path.frozen`, [PairBands](ForbiddenGaps/PairBands.lean) `slides_of_match` | A high row admits only slide paths. Matching endpoint and band data suffice at equal total load under flexibility. |
| Case (ii) | [PairSpread](ForbiddenGaps/PairSpread.lean) `Optimal.packed`, [PairPacking](ForbiddenGaps/PairPacking.lean) `mobile_reach` | A low boundary or no boundary allows a packed representative, followed by any particle permutation. |
| Full Remark 6.10, submission Remark 6.8 | [PairRemark](ForbiddenGaps/PairRemark.lean) `first_vertices`, `first_example`, `second_example`, [PairDuo](ForbiddenGaps/PairDuo.lean) `duo_component` | For identical forbidden sets {1}, the four words of content (1,1,1) form two components. For {2,4}, the two listed words with the same high band are isolated. The proof covers arbitrary exterior loads at an isolated gap of a symmetric rule with one L and one R. |

### How the definitions correspond to the manuscripts

`Word` is a list over `Option Bool`. The values `some false`, `some true` and `none` denote L, R and a vacancy. `Painted` is a list over the four values of `Tile`, with `Tile.fill true` denoting the second filler. `erase` identifies the fillers and `colors` reads them in order. `Avoid` quantifies over every binary filler sequence between L and R. [PairPaint](ForbiddenGaps/PairPaint.lean) proves `avoid_iff` by lifting literal infixes, and `recover` proves uniqueness from the projection and the colors.

`Walk` requires legal vertices even for a path with no edges. Its generators swap distinct adjacent symbols, and `Walk.perm` proves content invariance throughout. `List.Perm` expresses equality of content. [PairWalk](ForbiddenGaps/PairWalk.lean) proves `reach_iff` between word reachability and gap paths. [PairWords](ForbiddenGaps/PairWords.lean) proves the inverse identities and the literal forbidden-factor criterion. The first and last gaps have a missing endpoint. This convention also represents the empty word and words with no particles.

For the one-sided rule, `Pattern` starts with an L wing, then `Blocks` alternates positive isolated LR slots and positive RL separators, finishing with an R wing. In the row encoding the L wing emits the first block's L. Its next slot consumes the isolated filler run and emits the block's R. A separator consumes its run and emits the next L. In `dividers 0` the two entries for each block count the fillers before and after that block's interior. `Chambers` compares the number of true colors between consecutive distinct stops, adding 0 and the total filler count as exterior stops. An exterior chamber with no filler has count zero on both sides. `Path.barrier` ensures that a single list of stops applies to both words.

For the two-sided rule, `F.lr` and `F.rl` test allowed lengths. A band match requires equal endpoints and allowance of every integer between the two loads, including both. Exterior and same-species slots have unrestricted loads. `Fixed F u v` expresses case (i) by matching the rows, with a nonempty set of boundaries in u and no low one. `Mobile` is case (ii). Isolated zero is excluded by the hypotheses of `two_sided`, while it is allowed in the one-sided filler result.

### Proof choices

The filler proof derives its own representative theorem. At a minimum inversion count, every RL descent is positive and flanked by positive rigid LR slots. [PairBypass](ForbiddenGaps/PairBypass.lean) handles an isolated zero by temporarily exchanging particles and restoring their order. The alternatives in [PairRegular](ForbiddenGaps/PairRegular.lean) give either a jam or a reachable row with at most one bond and all gaps flexible. This makes the meeting criterion independent of the earlier three-letter classification.

For case (ii) of the two-sided proposition, the formal argument maximizes the leading load. Every remaining gap then has its minimum load in its band. A contact forces all other noninitial loads to vanish by propagation in both directions. The two proofs establish the manuscript conclusions by these alternative arguments. They make no claim about the general open classification in the presence of isolated lengths on both sides.

## Paper II, Appendix A

The numbering follows the revised distance manuscript. Here K is the forbidden set and A its complement. Unless otherwise indicated the hypotheses are 0, p, p+1 ∈ A. Write n = a+b+c and m = a+c. An entry marked complete refers to the stated mathematical conclusions. A proof in Lean may use a different construction.

| Result | Main declarations | Coverage |
|---|---|---|
| A.1 | [Copies.lemma_A_1_lift](ForbiddenGaps/CopyTrail.lean), [Copies.lemma_A_1_stop](ForbiddenGaps/CopyStop.lean), [Copies.height_exact](ForbiddenGaps/CopyShortest.lean) | Complete for arbitrary K. Exact cost and stopped bound |
| A.2 | [Park.theorem_A_2](ForbiddenGaps/MinorityBound.lean), [Park.minority_orders](ForbiddenGaps/MinorityOrders.lean) | Complete. The second part assumes 1 ∈ K and a positive fixed minority cap |
| A.3 | [Park.Seed.lemma_A_3](ForbiddenGaps/SeedAccess.lean) | Complete for a,c ≥ 2. Cost at most (864p+13752)n |
| A.4 | [Park.corollary_A_4](ForbiddenGaps/MinorityBound.lean) | Complete by direct parking. Pair excess at most (24p+380)min(a,c)n |
| A.5 | [Corners.proposition_A_5, transfer_three, uniform_three](ForbiddenGaps/ThreeReduction.lean) | Complete. All LR bonds packed and the estimate transfers uniformly |
| A.6 | [Pile.lemma_A_6](ForbiddenGaps/PilePath.lean) | Complete with free exterior cuts and an exact count of st slides |
| A.7 | [Corners.theorem_A_7, linear_order](ForbiddenGaps/CornerDiameter.lean), [Corners.to_corners, through_corner](ForbiddenGaps/CornerTargets.lean) | Complete for every content. The order conclusion assumes 1 ∈ K and an allowed consecutive pair |
| A.8 | [Corners.corollary_A_8, at_content, refined_excess](ForbiddenGaps/CornerExcess.lean), [Few.bounded_vacancies](ForbiddenGaps/FewVacancies.lean) | Complete including the signed bm−ν term |

### Marked paths

A cut before one specific L locates the particle even in a run of identical letters. [Tracking](ForbiddenGaps/CopyMark.lean) handles every transposition. [Passing a letter](ForbiddenGaps/CopyPass.lean) through ρ+1 copies preserves legality by using data from both endpoints. The four counters in `Copies.Trail` are length, slides and flips involving the marked L, and total flips. `Copies.follow` lifts an unmarked path to these counters. [The height](ForbiddenGaps/CopyHeight.lean) is the preceding vacancy count, read from the slide profile.

A stopped path consists of slide segments separated by single flips. Each segment has a certificate that it extends to a shortest slide path. The suffix can be empty. The last segment can end inside a longer path. The bound only needs endpoint heights ≤ p on each segment. [Copies.between](ForbiddenGaps/CopyShortest.lean) shows that every intermediate height then lies in the same interval. For F an upper bound on the number of flips, the additional length is at most ρ((F+1)p+F).

### Uniform access and packing

[ThreePieces](ForbiddenGaps/ThreePieces.lean) and [ThreeAccess](ForbiddenGaps/ThreeAccess.lean) preserve packed LR bonds in the processed suffix of a sweep. For the restricted rule the allowed set is exactly {0,p,p+1}. The access cost is at most (1200p+19100)n. A coefficient C for that rule gives C+4(1200p+19100) for every larger allowed set. The constant is independent of all additional allowed lengths.

[CornerWork](ForbiddenGaps/CornerWork.lean) counts the vacancy–particle pairs I(w) with the vacancy first. The [packing sweep](ForbiddenGaps/CornerSweep.lean) uses a guarded LR pair and charges each piece once. [Right packing](ForbiddenGaps/CornerAccess.lean) costs at most I(w)+(1872p+29807)n. The [ambient computation](ForbiddenGaps/CornerAmbient.lean) also accounts for the cost of choosing the final skeleton. The proof uses the direct parking result of A.2, so it does not require the internal case table of the manuscript proof.

[Both directions](ForbiddenGaps/CornerDirections.lean) give a choice with charge H = min(I(u)+I(v), 2bm−I(u)−I(v)). For equal-content main words the mandatory vacancy count ν is the unrestricted distance D minus the unrestricted skeleton distance f. The proof gives ν ≤ H ≤ bm and

    d_K(u,v) − D(u,v) ≤ H − ν + (3744p+59614)n.

The difference is in the integers. Taking H ≤ bm recovers A.8. The diameter lies between B = ab+bc+ac and B+(3744p+59614)n. The two corners also give a second proof using the sum of their ambient distances. With 1 forbidden, n ≥ 6p+4 suffices for n ≤ 2E_K(n). These constants are upper bounds with no claim of optimality.

See [DECLARATIONS.md](DECLARATIONS.md) for exact source locations and axiom dependencies, including the supporting lemmas.

## Remaining obligations

- In Paper I the open cases after the two-sided remark remain open. The counterexamples do not give a classification with arbitrary isolated gaps. The equal-end result concerns words on one particle species, vacancies and one neutral letter.
- The formal proofs of some results of Paper II use alternative constructions. Every numbered result and Remark 5.2 have formal counterparts. This claim concerns statements only. It excludes intermediate arguments of the manuscript, open problems, and numerical experiments.
