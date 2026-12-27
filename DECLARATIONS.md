# Audited declarations

The 405 modules are listed in import order. Each link opens its source declaration. The [theorem map](THEOREMS.md) describes the mathematical scope. The axiom column uses P for `propext`, C for `Classical.choice` and Q for `Quot.sound`. A dash denotes an empty dependency list.

## Loads

| Declaration | Axioms |
|---|---|
| [`Loads.toward`](ForbiddenGaps/Loads.lean#L43) | PQ |
| [`Loads.blocked`](ForbiddenGaps/Loads.lean#L51) | PCQ |
| [`Loads.transfer`](ForbiddenGaps/Loads.lean#L72) | PCQ |
| [`Loads.propagate`](ForbiddenGaps/Loads.lean#L91) | PCQ |
| [`Loads.firstDiff`](ForbiddenGaps/Loads.lean#L114) | PCQ |
| [`Loads.progress`](ForbiddenGaps/Loads.lean#L124) | PCQ |
| [`Loads.earlier`](ForbiddenGaps/Loads.lean#L142) | PQ |
| [`Loads.oneTerm`](ForbiddenGaps/Loads.lean#L151) | PQ |
| [`Loads.lower`](ForbiddenGaps/Loads.lean#L165) | PQ |
| [`Loads.distance`](ForbiddenGaps/Loads.lean#L178) | PCQ |

## Mass

| Declaration | Axioms |
|---|---|
| [`Mass.recover`](ForbiddenGaps/Mass.lean#L15) | P |
| [`Mass.injection`](ForbiddenGaps/Mass.lean#L24) | PQ |
| [`Mass.interior`](ForbiddenGaps/Mass.lean#L47) | PQ |
| [`Mass.square`](ForbiddenGaps/Mass.lean#L62) | PCQ |
| [`Mass.deficit`](ForbiddenGaps/Mass.lean#L74) | PCQ |
| [`Mass.middle`](ForbiddenGaps/Mass.lean#L93) | PQ |
| [`Mass.aggregate`](ForbiddenGaps/Mass.lean#L107) | PCQ |

## OneRight

| Declaration | Axioms |
|---|---|
| [`OneRight.swapCounts`](ForbiddenGaps/OneRight.lean#L65) | PCQ |
| [`OneRight.stepCounts`](ForbiddenGaps/OneRight.lean#L73) | PCQ |
| [`OneRight.walkCounts`](ForbiddenGaps/OneRight.lean#L85) | PCQ |
| [`OneRight.noLeft`](ForbiddenGaps/OneRight.lean#L95) | PCQ |
| [`OneRight.noRight`](ForbiddenGaps/OneRight.lean#L101) | PCQ |
| [`OneRight.gapBound`](ForbiddenGaps/OneRight.lean#L107) | PCQ |
| [`OneRight.forced`](ForbiddenGaps/OneRight.lean#L116) | PCQ |
| [`OneRight.barrier`](ForbiddenGaps/OneRight.lean#L132) | PCQ |
| [`OneRight.Batch.cons`](ForbiddenGaps/OneRight.lean#L166) | – |
| [`OneRight.pass`](ForbiddenGaps/OneRight.lean#L173) | – |
| [`OneRight.rect`](ForbiddenGaps/OneRight.lean#L179) | P |
| [`OneRight.liftLeft`](ForbiddenGaps/OneRight.lean#L187) | – |
| [`OneRight.protect`](ForbiddenGaps/OneRight.lean#L195) | – |
| [`OneRight.liftRight`](ForbiddenGaps/OneRight.lean#L203) | – |
| [`OneRight.vacant`](ForbiddenGaps/OneRight.lean#L210) | – |
| [`OneRight.flips`](ForbiddenGaps/OneRight.lean#L216) | P |
| [`OneRight.slides`](ForbiddenGaps/OneRight.lean#L232) | P |
| [`OneRight.runCounts`](ForbiddenGaps/OneRight.lean#L244) | P |
| [`OneRight.pref`](ForbiddenGaps/OneRight.lean#L249) | P |
| [`OneRight.routes`](ForbiddenGaps/OneRight.lean#L263) | P |
| [`OneRight.distances`](ForbiddenGaps/OneRight.lean#L277) | PCQ |

## Terminal

| Declaration | Axioms |
|---|---|
| [`Terminal.bracket`](ForbiddenGaps/Terminal.lean#L26) | PCQ |
| [`Terminal.intervenes`](ForbiddenGaps/Terminal.lean#L76) | PCQ |
| [`Terminal.ends`](ForbiddenGaps/Terminal.lean#L90) | PCQ |
| [`Terminal.next`](ForbiddenGaps/Terminal.lean#L122) | PCQ |
| [`Terminal.shape`](ForbiddenGaps/Terminal.lean#L155) | PCQ |
| [`Terminal.terminalShape`](ForbiddenGaps/Terminal.lean#L204) | PCQ |

## Words

| Declaration | Axioms |
|---|---|
| [`Words.Swap.symm`](ForbiddenGaps/Words.lean#L48) | – |
| [`Words.Swap.perm`](ForbiddenGaps/Words.lean#L53) | – |
| [`Words.Swap.count_eq`](ForbiddenGaps/Words.lean#L58) | PQ |
| [`Words.Swap.length_eq`](ForbiddenGaps/Words.lean#L62) | P |
| [`Words.Edge.symm`](ForbiddenGaps/Words.lean#L66) | – |
| [`Words.Reach.symm`](ForbiddenGaps/Words.lean#L70) | – |
| [`Words.Reach.trans`](ForbiddenGaps/Words.lean#L74) | – |
| [`Words.Reach.equivalence`](ForbiddenGaps/Words.lean#L80) | – |
| [`Words.Reach.prop`](ForbiddenGaps/Words.lean#L84) | – |
| [`Words.Reach.eq_of_not`](ForbiddenGaps/Words.lean#L90) | – |
| [`Words.Reach.perm`](ForbiddenGaps/Words.lean#L96) | – |
| [`Words.Reach.count_eq`](ForbiddenGaps/Words.lean#L102) | PQ |
| [`Words.Reach.single`](ForbiddenGaps/Words.lean#L106) | – |
| [`Words.lead_nil`](ForbiddenGaps/Words.lean#L157) | – |
| [`Words.lead_L`](ForbiddenGaps/Words.lean#L159) | – |
| [`Words.lead_o`](ForbiddenGaps/Words.lean#L161) | – |
| [`Words.lead_R`](ForbiddenGaps/Words.lean#L163) | – |
| [`Words.first_nil`](ForbiddenGaps/Words.lean#L165) | – |
| [`Words.first_L`](ForbiddenGaps/Words.lean#L167) | – |
| [`Words.first_o`](ForbiddenGaps/Words.lean#L169) | – |
| [`Words.first_R`](ForbiddenGaps/Words.lean#L171) | – |
| [`Words.first_eq_none_iff`](ForbiddenGaps/Words.lean#L174) | PQ |
| [`Words.first_ne_o`](ForbiddenGaps/Words.lean#L180) | P |
| [`Words.lead_eq_length`](ForbiddenGaps/Words.lean#L186) | P |
| [`Words.lead_le_count`](ForbiddenGaps/Words.lean#L192) | P |
| [`Words.first_append`](ForbiddenGaps/Words.lean#L200) | P |
| [`Words.lead_append`](ForbiddenGaps/Words.lean#L206) | PQ |
| [`Words.last_eq_none_iff`](ForbiddenGaps/Words.lean#L216) | PQ |
| [`Words.last_nil`](ForbiddenGaps/Words.lean#L220) | – |
| [`Words.last_cons`](ForbiddenGaps/Words.lean#L223) | P |
| [`Words.trail_cons`](ForbiddenGaps/Words.lean#L227) | PQ |
| [`Words.last_append`](ForbiddenGaps/Words.lean#L232) | P |
| [`Words.trail_append`](ForbiddenGaps/Words.lean#L236) | PQ |
| [`Words.trail_eq_length`](ForbiddenGaps/Words.lean#L241) | PQ |
| [`Words.prefix_iff`](ForbiddenGaps/Words.lean#L249) | PCQ |
| [`Words.factor_prefix_iff`](ForbiddenGaps/Words.lean#L263) | PCQ |
| [`Words.admissible_nil`](ForbiddenGaps/Words.lean#L271) | PCQ |
| [`Words.admissible_cons`](ForbiddenGaps/Words.lean#L278) | PCQ |
| [`Words.admissible_of_first_eq_none`](ForbiddenGaps/Words.lean#L291) | PCQ |
| [`Words.admissible_append`](ForbiddenGaps/Words.lean#L300) | PCQ |
| [`Words.admissible_of_L_not_mem`](ForbiddenGaps/Words.lean#L323) | P |
| [`Words.admissible_of_R_not_mem`](ForbiddenGaps/Words.lean#L328) | P |
| [`Words.admissible_of_o_not_mem`](ForbiddenGaps/Words.lean#L333) | P |
| [`Words.swap_iff`](ForbiddenGaps/Words.lean#L359) | P |
| [`Words.Slide.symm`](ForbiddenGaps/Words.lean#L376) | – |
| [`Words.Flip.symm`](ForbiddenGaps/Words.lean#L382) | – |
| [`Words.Reach.content_eq`](ForbiddenGaps/Words.lean#L388) | PQ |

## Gaps

| Declaration | Axioms |
|---|---|
| [`Gaps.skeleton_nil`](ForbiddenGaps/Gaps.lean#L69) | – |
| [`Gaps.skeleton_L`](ForbiddenGaps/Gaps.lean#L71) | – |
| [`Gaps.skeleton_o`](ForbiddenGaps/Gaps.lean#L73) | – |
| [`Gaps.skeleton_R`](ForbiddenGaps/Gaps.lean#L75) | – |
| [`Gaps.gaps_nil`](ForbiddenGaps/Gaps.lean#L77) | – |
| [`Gaps.gaps_L`](ForbiddenGaps/Gaps.lean#L79) | – |
| [`Gaps.gaps_o`](ForbiddenGaps/Gaps.lean#L81) | – |
| [`Gaps.gaps_R`](ForbiddenGaps/Gaps.lean#L83) | – |
| [`Gaps.inv_nil`](ForbiddenGaps/Gaps.lean#L85) | – |
| [`Gaps.inv_L`](ForbiddenGaps/Gaps.lean#L87) | – |
| [`Gaps.inv_o`](ForbiddenGaps/Gaps.lean#L89) | – |
| [`Gaps.inv_R`](ForbiddenGaps/Gaps.lean#L91) | – |
| [`Gaps.skeleton_append`](ForbiddenGaps/Gaps.lean#L96) | P |
| [`Gaps.o_not_mem_skeleton`](ForbiddenGaps/Gaps.lean#L102) | P |
| [`Gaps.count_skeleton`](ForbiddenGaps/Gaps.lean#L108) | P |
| [`Gaps.length_bump`](ForbiddenGaps/Gaps.lean#L115) | – |
| [`Gaps.sum_bump`](ForbiddenGaps/Gaps.lean#L119) | PQ |
| [`Gaps.length_gaps`](ForbiddenGaps/Gaps.lean#L125) | P |
| [`Gaps.gaps_ne_nil`](ForbiddenGaps/Gaps.lean#L131) | PCQ |
| [`Gaps.sum_gaps`](ForbiddenGaps/Gaps.lean#L138) | PCQ |
| [`Gaps.length_skeleton`](ForbiddenGaps/Gaps.lean#L144) | PQ |
| [`Gaps.valid_coords`](ForbiddenGaps/Gaps.lean#L150) | P |
| [`Gaps.decode_bump`](ForbiddenGaps/Gaps.lean#L156) | P |
| [`Gaps.decode_coords`](ForbiddenGaps/Gaps.lean#L163) | PCQ |
| [`Gaps.skeleton_replicate_append`](ForbiddenGaps/Gaps.lean#L173) | P |
| [`Gaps.gaps_replicate_append`](ForbiddenGaps/Gaps.lean#L180) | P |
| [`Gaps.gaps_replicate`](ForbiddenGaps/Gaps.lean#L187) | P |
| [`Gaps.coords_decode`](ForbiddenGaps/Gaps.lean#L194) | P |
| [`Gaps.decode_injective`](ForbiddenGaps/Gaps.lean#L214) | P |
| [`Gaps.eq_decode_iff`](ForbiddenGaps/Gaps.lean#L223) | PCQ |
| [`Gaps.decode_append`](ForbiddenGaps/Gaps.lean#L232) | P |
| [`Gaps.bump_append`](ForbiddenGaps/Gaps.lean#L247) | – |
| [`Gaps.gaps_append_particle`](ForbiddenGaps/Gaps.lean#L254) | PCQ |
| [`Gaps.first_eq`](ForbiddenGaps/Gaps.lean#L267) | P |
| [`Gaps.lead_eq`](ForbiddenGaps/Gaps.lean#L273) | PCQ |
| [`Gaps.last_eq`](ForbiddenGaps/Gaps.lean#L285) | P |
| [`Gaps.trail_eq`](ForbiddenGaps/Gaps.lean#L293) | PCQ |
| [`Gaps.first_replicate_append`](ForbiddenGaps/Gaps.lean#L317) | P |
| [`Gaps.first_decode`](ForbiddenGaps/Gaps.lean#L324) | P |
| [`Gaps.lead_decode`](ForbiddenGaps/Gaps.lean#L328) | PCQ |
| [`Gaps.last_decode`](ForbiddenGaps/Gaps.lean#L332) | P |
| [`Gaps.trail_decode`](ForbiddenGaps/Gaps.lean#L336) | PCQ |
| [`Gaps.getElem?_bump_succ`](ForbiddenGaps/Gaps.lean#L342) | – |
| [`Gaps.admissible_iff_bonds`](ForbiddenGaps/Gaps.lean#L348) | PCQ |
| [`Gaps.inv_append`](ForbiddenGaps/Gaps.lean#L385) | P |
| [`Gaps.count_eq_sum`](ForbiddenGaps/Gaps.lean#L399) | PCQ |
| [`Gaps.inv_eq_pairCount`](ForbiddenGaps/Gaps.lean#L409) | PCQ |
| [`Gaps.inv_skeleton`](ForbiddenGaps/Gaps.lean#L427) | P |

## Flip

| Declaration | Axioms |
|---|---|
| [`Flip.admissible_RL`](ForbiddenGaps/Flip.lean#L35) | PCQ |
| [`Flip.admissible_LR`](ForbiddenGaps/Flip.lean#L45) | PCQ |
| [`Flip.flip_RL_LR`](ForbiddenGaps/Flip.lean#L54) | PCQ |
| [`Flip.flip_LR_RL_iff`](ForbiddenGaps/Flip.lean#L65) | PCQ |
| [`Flip.flip_LR_RL_of_free`](ForbiddenGaps/Flip.lean#L75) | PCQ |
| [`Flip.edge_RL_LR`](ForbiddenGaps/Flip.lean#L81) | PCQ |
| [`Flip.paper2_lemma_2_3`](ForbiddenGaps/Flip.lean#L88) | PCQ |
| [`Flip.skeleton_flip`](ForbiddenGaps/Flip.lean#L95) | P |
| [`Flip.gaps_flip`](ForbiddenGaps/Flip.lean#L104) | PCQ |
| [`Flip.decode_flip`](ForbiddenGaps/Flip.lean#L111) | P |
| [`Flip.flip_coords`](ForbiddenGaps/Flip.lean#L121) | PCQ |
| [`Flip.flip_RL_LR_coords`](ForbiddenGaps/Flip.lean#L142) | PCQ |
| [`Flip.flip_LR_RL_coords`](ForbiddenGaps/Flip.lean#L157) | PCQ |
| [`Flip.inv_slide`](ForbiddenGaps/Flip.lean#L169) | P |
| [`Flip.inv_RL_LR`](ForbiddenGaps/Flip.lean#L175) | P |
| [`Flip.inv_LR_RL`](ForbiddenGaps/Flip.lean#L180) | P |
| [`Flip.inv_flip`](ForbiddenGaps/Flip.lean#L184) | P |

## Symmetry

| Declaration | Axioms |
|---|---|
| [`Symmetry.swapLR_L`](ForbiddenGaps/Symmetry.lean#L36) | – |
| [`Symmetry.swapLR_o`](ForbiddenGaps/Symmetry.lean#L38) | – |
| [`Symmetry.swapLR_R`](ForbiddenGaps/Symmetry.lean#L40) | – |
| [`Symmetry.swapLR_swapLR`](ForbiddenGaps/Symmetry.lean#L43) | – |
| [`Symmetry.swapLR_injective`](ForbiddenGaps/Symmetry.lean#L46) | – |
| [`Symmetry.sigma_nil`](ForbiddenGaps/Symmetry.lean#L50) | – |
| [`Symmetry.sigma_cons`](ForbiddenGaps/Symmetry.lean#L53) | P |
| [`Symmetry.sigma_append`](ForbiddenGaps/Symmetry.lean#L57) | P |
| [`Symmetry.sigma_sigma`](ForbiddenGaps/Symmetry.lean#L61) | PQ |
| [`Symmetry.sigma_injective`](ForbiddenGaps/Symmetry.lean#L65) | PQ |
| [`Symmetry.count_sigma_L`](ForbiddenGaps/Symmetry.lean#L69) | PCQ |
| [`Symmetry.count_sigma_o`](ForbiddenGaps/Symmetry.lean#L75) | PCQ |
| [`Symmetry.count_sigma_R`](ForbiddenGaps/Symmetry.lean#L81) | PCQ |
| [`Symmetry.content_sigma`](ForbiddenGaps/Symmetry.lean#L87) | PCQ |
| [`Symmetry.sigma_replicate_o`](ForbiddenGaps/Symmetry.lean#L92) | P |
| [`Symmetry.sigma_factor`](ForbiddenGaps/Symmetry.lean#L96) | P |
| [`Symmetry.IsInfix.sigma`](ForbiddenGaps/Symmetry.lean#L100) | P |
| [`Symmetry.admissible_sigma`](ForbiddenGaps/Symmetry.lean#L104) | PQ |
| [`Symmetry.inv_sigma`](ForbiddenGaps/Symmetry.lean#L111) | PCQ |
| [`Symmetry.swap_sigma`](ForbiddenGaps/Symmetry.lean#L119) | P |
| [`Symmetry.slide_sigma`](ForbiddenGaps/Symmetry.lean#L127) | P |
| [`Symmetry.flip_sigma`](ForbiddenGaps/Symmetry.lean#L135) | P |
| [`Symmetry.edge_sigma`](ForbiddenGaps/Symmetry.lean#L144) | PQ |
| [`Symmetry.reach_sigma`](ForbiddenGaps/Symmetry.lean#L151) | PQ |
| [`Symmetry.sigma_decode`](ForbiddenGaps/Symmetry.lean#L161) | P |
| [`Symmetry.skeleton_sigma`](ForbiddenGaps/Symmetry.lean#L180) | PCQ |
| [`Symmetry.gaps_sigma`](ForbiddenGaps/Symmetry.lean#L192) | PCQ |

## Zero

| Declaration | Axioms |
|---|---|
| [`Zero.SlideEdge.symm`](ForbiddenGaps/Zero.lean#L33) | – |
| [`Zero.SlideReach.symm`](ForbiddenGaps/Zero.lean#L37) | – |
| [`Zero.SlideReach.admissible`](ForbiddenGaps/Zero.lean#L41) | – |
| [`Zero.skeleton_slide`](ForbiddenGaps/Zero.lean#L48) | P |
| [`Zero.slideReach_skeleton`](ForbiddenGaps/Zero.lean#L53) | P |
| [`Zero.no_LR`](ForbiddenGaps/Zero.lean#L59) | – |
| [`Zero.not_flip`](ForbiddenGaps/Zero.lean#L62) | PCQ |
| [`Zero.edge_slide`](ForbiddenGaps/Zero.lean#L68) | PCQ |
| [`Zero.reach_iff_slideReach`](ForbiddenGaps/Zero.lean#L74) | PCQ |
| [`Zero.reach_skeleton`](ForbiddenGaps/Zero.lean#L88) | PCQ |

## Slides

| Declaration | Axioms |
|---|---|
| [`Slides.getElem?_bump`](ForbiddenGaps/Slides.lean#L62) | PCQ |
| [`Slides.length_gaps_append_o`](ForbiddenGaps/Slides.lean#L69) | P |
| [`Slides.getElem?_gaps_append_o`](ForbiddenGaps/Slides.lean#L74) | PCQ |
| [`Slides.transfer_slide`](ForbiddenGaps/Slides.lean#L94) | PCQ |
| [`Slides.transfer_of_slide`](ForbiddenGaps/Slides.lean#L119) | PCQ |
| [`Slides.Transfer.close`](ForbiddenGaps/Slides.lean#L132) | PCQ |
| [`Slides.Transfer.eq_of_ne`](ForbiddenGaps/Slides.lean#L137) | P |
| [`Slides.Transfer.at_left`](ForbiddenGaps/Slides.lean#L144) | PCQ |
| [`Slides.Transfer.at_right`](ForbiddenGaps/Slides.lean#L149) | PCQ |
| [`Slides.Transfer.sum_range`](ForbiddenGaps/Slides.lean#L155) | PCQ |
| [`Slides.gz_not_mem`](ForbiddenGaps/Slides.lean#L168) | PCQ |
| [`Slides.SameBand.refl`](ForbiddenGaps/Slides.lean#L174) | PQ |
| [`Slides.SameBand.trans`](ForbiddenGaps/Slides.lean#L180) | PCQ |
| [`Slides.SameBand.of_close`](ForbiddenGaps/Slides.lean#L188) | PCQ |
| [`Slides.tight_fixed`](ForbiddenGaps/Slides.lean#L195) | PCQ |
| [`Slides.slide_step`](ForbiddenGaps/Slides.lean#L225) | PCQ |
| [`Slides.isBond_of_skeleton`](ForbiddenGaps/Slides.lean#L244) | – |
| [`Slides.isTight_of_eq`](ForbiddenGaps/Slides.lean#L250) | – |
| [`Slides.slideReach_invariants`](ForbiddenGaps/Slides.lean#L258) | PCQ |
| [`Slides.tight_iff_slideReach`](ForbiddenGaps/Slides.lean#L280) | PCQ |
| [`Slides.pre_length`](ForbiddenGaps/Slides.lean#L291) | PCQ |
| [`Slides.sum_Ico_slideReach`](ForbiddenGaps/Slides.lean#L308) | PCQ |
| [`Slides.zero_invariants`](ForbiddenGaps/Slides.lean#L335) | PCQ |
| [`Slides.zero_tight_iff`](ForbiddenGaps/Slides.lean#L344) | PCQ |

## Neutral

| Declaration | Axioms |
|---|---|
| [`Neutral.prefix4_iff`](ForbiddenGaps/Neutral.lean#L75) | PCQ |
| [`Neutral.admissible4_cons`](ForbiddenGaps/Neutral.lean#L89) | PCQ |
| [`Neutral.admissible4_nil`](ForbiddenGaps/Neutral.lean#L108) | PCQ |
| [`Neutral.admissible4_replicate`](ForbiddenGaps/Neutral.lean#L114) | PCQ |
| [`Neutral.admissible4_replicate_L`](ForbiddenGaps/Neutral.lean#L123) | PCQ |
| [`Neutral.particles_edge`](ForbiddenGaps/Neutral.lean#L135) | P |
| [`Neutral.particles_reach`](ForbiddenGaps/Neutral.lean#L143) | P |
| [`Neutral.disconnected`](ForbiddenGaps/Neutral.lean#L152) | PCQ |

## MassCount

| Declaration | Axioms |
|---|---|
| [`MassCount.pos_of_iso`](ForbiddenGaps/MassCount.lean#L49) | – |
| [`MassCount.sum_release`](ForbiddenGaps/MassCount.lean#L56) | PCQ |
| [`MassCount.release_injOn`](ForbiddenGaps/MassCount.lean#L89) | PCQ |
| [`MassCount.card_bound`](ForbiddenGaps/MassCount.lean#L138) | PCQ |
| [`MassCount.card_antidiagonalTuple`](ForbiddenGaps/MassCount.lean#L156) | PCQ |
| [`MassCount.aggregate_card`](ForbiddenGaps/MassCount.lean#L168) | PCQ |

## Examples

| Declaration | Axioms |
|---|---|
| [`Examples.fig2_content`](ForbiddenGaps/Examples.lean#L28) | – |
| [`Examples.fig2_skeleton`](ForbiddenGaps/Examples.lean#L31) | – |
| [`Examples.fig2_gaps`](ForbiddenGaps/Examples.lean#L34) | – |
| [`Examples.fig2_admissible`](ForbiddenGaps/Examples.lean#L37) | PCQ |
| [`Examples.fig2_tight`](ForbiddenGaps/Examples.lean#L41) | PCQ |
| [`Examples.fig2_loose`](ForbiddenGaps/Examples.lean#L45) | PCQ |
| [`Examples.fig3_inv`](ForbiddenGaps/Examples.lean#L59) | P |
| [`Examples.fig3_admissible`](ForbiddenGaps/Examples.lean#L62) | PCQ |
| [`Examples.fig3_first_flip`](ForbiddenGaps/Examples.lean#L67) | PCQ |

## PrefixDistance

| Declaration | Axioms |
|---|---|
| [`PrefixDistance.forget`](ForbiddenGaps/PrefixDistance.lean#L26) | P |
| [`PrefixDistance.transferred`](ForbiddenGaps/PrefixDistance.lean#L38) | PCQ |
| [`PrefixDistance.one_change`](ForbiddenGaps/PrefixDistance.lean#L50) | PCQ |
| [`PrefixDistance.flip_profile`](ForbiddenGaps/PrefixDistance.lean#L62) | PCQ |
| [`PrefixDistance.lower`](ForbiddenGaps/PrefixDistance.lean#L71) | PCQ |
| [`PrefixDistance.load_profile`](ForbiddenGaps/PrefixDistance.lean#L91) | PCQ |
| [`PrefixDistance.free_band`](ForbiddenGaps/PrefixDistance.lean#L98) | PCQ |
| [`PrefixDistance.valid`](ForbiddenGaps/PrefixDistance.lean#L102) | PCQ |
| [`PrefixDistance.render_decode`](ForbiddenGaps/PrefixDistance.lean#L126) | PCQ |
| [`PrefixDistance.render_profile`](ForbiddenGaps/PrefixDistance.lean#L143) | PCQ |
| [`PrefixDistance.render_tail`](ForbiddenGaps/PrefixDistance.lean#L149) | PQ |
| [`PrefixDistance.render_gain`](ForbiddenGaps/PrefixDistance.lean#L158) | PQ |
| [`PrefixDistance.slide_append`](ForbiddenGaps/PrefixDistance.lean#L166) | P |
| [`PrefixDistance.render_step`](ForbiddenGaps/PrefixDistance.lean#L172) | PCQ |
| [`PrefixDistance.head_valid`](ForbiddenGaps/PrefixDistance.lean#L198) | – |
| [`PrefixDistance.down`](ForbiddenGaps/PrefixDistance.lean#L204) | PCQ |
| [`PrefixDistance.lift_route`](ForbiddenGaps/PrefixDistance.lean#L214) | PCQ |
| [`PrefixDistance.distance`](ForbiddenGaps/PrefixDistance.lean#L232) | PCQ |
| [`PrefixDistance.cost_sum`](ForbiddenGaps/PrefixDistance.lean#L245) | PCQ |
| [`PrefixDistance.prefix_formula`](ForbiddenGaps/PrefixDistance.lean#L264) | PCQ |

## Compartments

| Declaration | Axioms |
|---|---|
| [`Compartments.Steps.mono`](ForbiddenGaps/Compartments.lean#L21) | – |
| [`Compartments.Steps.reach`](ForbiddenGaps/Compartments.lean#L28) | – |
| [`Compartments.steps_of_reach`](ForbiddenGaps/Compartments.lean#L35) | – |
| [`Compartments.pinned`](ForbiddenGaps/Compartments.lean#L77) | PCQ |
| [`Compartments.at_boundary`](ForbiddenGaps/Compartments.lean#L85) | PCQ |
| [`Compartments.vacancy_count`](ForbiddenGaps/Compartments.lean#L109) | PCQ |
| [`Compartments.totals_of_prefix`](ForbiddenGaps/Compartments.lean#L116) | PCQ |
| [`Compartments.edge_bands`](ForbiddenGaps/Compartments.lean#L135) | PCQ |
| [`Compartments.transfer_stationary`](ForbiddenGaps/Compartments.lean#L144) | PCQ |
| [`Compartments.conserved`](ForbiddenGaps/Compartments.lean#L153) | PCQ |
| [`Compartments.necessary`](ForbiddenGaps/Compartments.lean#L172) | PCQ |

## ShortestSlides

| Declaration | Axioms |
|---|---|
| [`Compartments.room`](ForbiddenGaps/ShortestSlides.lean#L27) | PCQ |
| [`Compartments.interval_band`](ForbiddenGaps/ShortestSlides.lean#L36) | PCQ |
| [`Compartments.gap_render`](ForbiddenGaps/ShortestSlides.lean#L57) | PCQ |
| [`Compartments.skeleton_render`](ForbiddenGaps/ShortestSlides.lean#L74) | P |
| [`Compartments.gap_tail`](ForbiddenGaps/ShortestSlides.lean#L84) | P |
| [`Compartments.forget_intervals`](ForbiddenGaps/ShortestSlides.lean#L88) | – |
| [`Compartments.legal_render`](ForbiddenGaps/ShortestSlides.lean#L94) | PCQ |
| [`Compartments.fixed_after`](ForbiddenGaps/ShortestSlides.lean#L111) | PQ |
| [`Compartments.slide_change`](ForbiddenGaps/ShortestSlides.lean#L123) | PCQ |
| [`Compartments.shortest_aux`](ForbiddenGaps/ShortestSlides.lean#L139) | PCQ |
| [`Compartments.shortest`](ForbiddenGaps/ShortestSlides.lean#L171) | PCQ |

## SlideClasses

| Declaration | Axioms |
|---|---|
| [`SlideClasses.rules_eq`](ForbiddenGaps/SlideClasses.lean#L25) | – |
| [`SlideClasses.legal_iff`](ForbiddenGaps/SlideClasses.lean#L30) | PCQ |
| [`SlideClasses.tight_eq`](ForbiddenGaps/SlideClasses.lean#L41) | PCQ |
| [`SlideClasses.bands_iff`](ForbiddenGaps/SlideClasses.lean#L48) | – |
| [`SlideClasses.lift`](ForbiddenGaps/SlideClasses.lean#L56) | PCQ |
| [`SlideClasses.realize`](ForbiddenGaps/SlideClasses.lean#L68) | PCQ |
| [`SlideClasses.slide_iff`](ForbiddenGaps/SlideClasses.lean#L78) | PCQ |
| [`SlideClasses.as_edges`](ForbiddenGaps/SlideClasses.lean#L93) | P |
| [`SlideClasses.as_walk`](ForbiddenGaps/SlideClasses.lean#L98) | – |
| [`SlideClasses.isometry`](ForbiddenGaps/SlideClasses.lean#L112) | PCQ |
| [`SlideClasses.zero_components`](ForbiddenGaps/SlideClasses.lean#L123) | PCQ |

## Species

| Declaration | Axioms |
|---|---|
| [`Species.good_iff`](ForbiddenGaps/Species.lean#L51) | – |
| [`Species.sk_shadow`](ForbiddenGaps/Species.lean#L63) | P |
| [`Species.recover`](ForbiddenGaps/Species.lean#L70) | P |
| [`Species.Move.swap`](ForbiddenGaps/Species.lean#L82) | P |
| [`Species.Move.sk_eq`](ForbiddenGaps/Species.lean#L88) | P |
| [`Species.Move.project`](ForbiddenGaps/Species.lean#L92) | P |
| [`Species.split_shadow`](ForbiddenGaps/Species.lean#L98) | PQ |
| [`Species.lift_move`](ForbiddenGaps/Species.lean#L107) | PQ |
| [`Species.lift_exists`](ForbiddenGaps/Species.lean#L118) | PQ |
| [`Species.lift`](ForbiddenGaps/Species.lean#L134) | PQ |
| [`Species.project`](ForbiddenGaps/Species.lean#L142) | P |
| [`Species.project_swap`](ForbiddenGaps/Species.lean#L154) | P |
| [`Species.contract`](ForbiddenGaps/Species.lean#L164) | PQ |
| [`Species.formula`](ForbiddenGaps/Species.lean#L185) | PCQ |
| [`Species.lower`](ForbiddenGaps/Species.lean#L193) | PCQ |
| [`Species.realize`](ForbiddenGaps/Species.lean#L198) | PCQ |
| [`Species.slide_iff`](ForbiddenGaps/Species.lean#L205) | PCQ |
| [`Species.isometry`](ForbiddenGaps/Species.lean#L216) | PCQ |

## Transport

| Declaration | Axioms |
|---|---|
| [`Transport.load_shift`](ForbiddenGaps/Transport.lean#L25) | PCQ |
| [`Transport.read_prefix`](ForbiddenGaps/Transport.lean#L36) | PCQ |
| [`Transport.gap_target`](ForbiddenGaps/Transport.lean#L52) | PCQ |
| [`Transport.pre_target`](ForbiddenGaps/Transport.lean#L63) | PCQ |
| [`Transport.packet_of_bands`](ForbiddenGaps/Transport.lean#L77) | PCQ |
| [`Transport.packet`](ForbiddenGaps/Transport.lean#L106) | PCQ |
| [`Transport.species_transport`](ForbiddenGaps/Transport.lean#L123) | PCQ |
| [`Transport.clear_gap`](ForbiddenGaps/Transport.lean#L147) | PCQ |

## Reduction

| Declaration | Axioms |
|---|---|
| [`Reduction.false_iff`](ForbiddenGaps/Reduction.lean#L31) | P |
| [`Reduction.true_iff`](ForbiddenGaps/Reduction.lean#L40) | PCQ |
| [`Reduction.bond_iff`](ForbiddenGaps/Reduction.lean#L44) | PCQ |
| [`Reduction.down_iff`](ForbiddenGaps/Reduction.lean#L55) | PCQ |
| [`Reduction.tight_eq`](ForbiddenGaps/Reduction.lean#L66) | PCQ |
| [`Reduction.final_iff`](ForbiddenGaps/Reduction.lean#L73) | PCQ |
| [`Reduction.shape`](ForbiddenGaps/Reduction.lean#L78) | PCQ |
| [`Reduction.Down.free`](ForbiddenGaps/Reduction.lean#L86) | PQ |
| [`Reduction.Down.congr`](ForbiddenGaps/Reduction.lean#L93) | – |
| [`Reduction.split_pair`](ForbiddenGaps/Reduction.lean#L98) | PCQ |
| [`Reduction.adjacent`](ForbiddenGaps/Reduction.lean#L106) | PCQ |
| [`Reduction.slide_facts`](ForbiddenGaps/Reduction.lean#L117) | P |
| [`Reduction.expose`](ForbiddenGaps/Reduction.lean#L124) | PCQ |
| [`Reduction.decrease`](ForbiddenGaps/Reduction.lean#L139) | PCQ |
| [`Reduction.reduce`](ForbiddenGaps/Reduction.lean#L149) | PCQ |

## PackingMoves

| Declaration | Axioms |
|---|---|
| [`Packing.reorder_general`](ForbiddenGaps/PackingMoves.lean#L21) | PCQ |
| [`Packing.reorder`](ForbiddenGaps/PackingMoves.lean#L40) | PCQ |
| [`Packing.first_mem`](ForbiddenGaps/PackingMoves.lean#L45) | P |
| [`Packing.right_only`](ForbiddenGaps/PackingMoves.lean#L53) | PCQ |
| [`Packing.left_only`](ForbiddenGaps/PackingMoves.lean#L70) | PCQ |
| [`Packing.packed`](ForbiddenGaps/PackingMoves.lean#L86) | PCQ |
| [`Packing.translate`](ForbiddenGaps/PackingMoves.lean#L99) | PCQ |
| [`Packing.bubble`](ForbiddenGaps/PackingMoves.lean#L117) | PCQ |
| [`Packing.sort`](ForbiddenGaps/PackingMoves.lean#L133) | PCQ |

## Grow

| Declaration | Axioms |
|---|---|
| [`Packing.first_split`](ForbiddenGaps/Grow.lean#L25) | P |
| [`Packing.last_split`](ForbiddenGaps/Grow.lean#L37) | P |
| [`Packing.last_pad`](ForbiddenGaps/Grow.lean#L42) | P |
| [`Packing.first_pad`](ForbiddenGaps/Grow.lean#L46) | P |
| [`Packing.take_L`](ForbiddenGaps/Grow.lean#L51) | PCQ |
| [`Packing.take_R`](ForbiddenGaps/Grow.lean#L69) | PCQ |
| [`Packing.last_sigma`](ForbiddenGaps/Grow.lean#L93) | P |
| [`Packing.first_sigma`](ForbiddenGaps/Grow.lean#L100) | PQ |
| [`Packing.sigma_block`](ForbiddenGaps/Grow.lean#L107) | P |
| [`Packing.grow_back`](ForbiddenGaps/Grow.lean#L112) | PQ |
| [`Packing.grow`](ForbiddenGaps/Grow.lean#L122) | PCQ |

## Contact

| Declaration | Axioms |
|---|---|
| [`Packing.normal_eq`](ForbiddenGaps/Contact.lean#L19) | PQ |
| [`Packing.normal_perm`](ForbiddenGaps/Contact.lean#L24) | PCQ |
| [`Packing.vacancies`](ForbiddenGaps/Contact.lean#L30) | P |
| [`Packing.normal_good`](ForbiddenGaps/Contact.lean#L34) | PCQ |
| [`Packing.binary`](ForbiddenGaps/Contact.lean#L45) | PCQ |
| [`Packing.finish`](ForbiddenGaps/Contact.lean#L56) | PCQ |
| [`Packing.pack`](ForbiddenGaps/Contact.lean#L77) | PCQ |
| [`Packing.from_contact`](ForbiddenGaps/Contact.lean#L97) | PCQ |
| [`Packing.via_contact`](ForbiddenGaps/Contact.lean#L105) | PCQ |

## Obstruction

| Declaration | Axioms |
|---|---|
| [`Classification.contact_gap`](ForbiddenGaps/Obstruction.lean#L24) | PCQ |
| [`Classification.descent_gap`](ForbiddenGaps/Obstruction.lean#L34) | PCQ |
| [`Classification.same_rev`](ForbiddenGaps/Obstruction.lean#L44) | PQ |
| [`Classification.sides`](ForbiddenGaps/Obstruction.lean#L50) | PCQ |
| [`Classification.descent_fixed`](ForbiddenGaps/Obstruction.lean#L56) | PCQ |
| [`Classification.final_slide`](ForbiddenGaps/Obstruction.lean#L65) | PCQ |
| [`Classification.blocked_slide`](ForbiddenGaps/Obstruction.lean#L78) | PCQ |
| [`Classification.no_flip`](ForbiddenGaps/Obstruction.lean#L89) | PCQ |
| [`Classification.closed`](ForbiddenGaps/Obstruction.lean#L99) | PCQ |
| [`Classification.blocked_isometry`](ForbiddenGaps/Obstruction.lean#L109) | PCQ |

## ShortTransfer

| Declaration | Axioms |
|---|---|
| [`ShortTransfer.shifted_cost`](ForbiddenGaps/ShortTransfer.lean#L18) | PCQ |
| [`ShortTransfer.packet_cost`](ForbiddenGaps/ShortTransfer.lean#L39) | PCQ |
| [`ShortTransfer.gap_bound`](ForbiddenGaps/ShortTransfer.lean#L55) | PCQ |
| [`ShortTransfer.empty`](ForbiddenGaps/ShortTransfer.lean#L62) | PCQ |
| [`ShortTransfer.before`](ForbiddenGaps/ShortTransfer.lean#L86) | PCQ |
| [`ShortTransfer.after`](ForbiddenGaps/ShortTransfer.lean#L95) | PCQ |
| [`ShortTransfer.low_gap`](ForbiddenGaps/ShortTransfer.lean#L103) | PCQ |
| [`ShortTransfer.nearby`](ForbiddenGaps/ShortTransfer.lean#L119) | PCQ |

## MainClass

| Declaration | Axioms |
|---|---|
| [`Classification.mixed_of_bond`](ForbiddenGaps/MainClass.lean#L26) | PQ |
| [`Classification.terminal_bond`](ForbiddenGaps/MainClass.lean#L35) | PCQ |
| [`Classification.bond_contact`](ForbiddenGaps/MainClass.lean#L59) | PCQ |
| [`Classification.flip_contact`](ForbiddenGaps/MainClass.lean#L70) | PCQ |
| [`Classification.short_of_unblocked`](ForbiddenGaps/MainClass.lean#L79) | PCQ |
| [`Classification.to_normal`](ForbiddenGaps/MainClass.lean#L101) | PCQ |
| [`Classification.normal_contact`](ForbiddenGaps/MainClass.lean#L112) | P |
| [`Classification.not_standard`](ForbiddenGaps/MainClass.lean#L121) | PCQ |
| [`Classification.standard_iff`](ForbiddenGaps/MainClass.lean#L134) | PCQ |
| [`Classification.short_contact`](ForbiddenGaps/MainClass.lean#L139) | PCQ |

## Forms

| Declaration | Axioms |
|---|---|
| [`Classification.Frame.span`](ForbiddenGaps/Forms.lean#L58) | PCQ |
| [`Classification.Frame.bounds`](ForbiddenGaps/Forms.lean#L66) | PCQ |
| [`Classification.Frame.bond`](ForbiddenGaps/Forms.lean#L77) | PCQ |
| [`Classification.Frame.separator`](ForbiddenGaps/Forms.lean#L85) | PCQ |
| [`Classification.Frame.terminal`](ForbiddenGaps/Forms.lean#L101) | PCQ |
| [`Classification.Frame.blocked`](ForbiddenGaps/Forms.lean#L116) | PCQ |
| [`Classification.sorted_bits`](ForbiddenGaps/Forms.lean#L123) | PCQ |
| [`Classification.unique_bond`](ForbiddenGaps/Forms.lean#L130) | PCQ |
| [`Classification.wall_room`](ForbiddenGaps/Forms.lean#L142) | PCQ |
| [`Classification.wall_blocked`](ForbiddenGaps/Forms.lean#L153) | PCQ |
| [`Classification.disjoint`](ForbiddenGaps/Forms.lean#L164) | PCQ |
| [`Classification.blocked_iff`](ForbiddenGaps/Forms.lean#L170) | PCQ |

## Parameters

| Declaration | Axioms |
|---|---|
| [`Classification.Frame.pattern`](ForbiddenGaps/Parameters.lean#L24) | PCQ |
| [`Classification.wall_pattern`](ForbiddenGaps/Parameters.lean#L36) | PCQ |
| [`Classification.pattern_prefix`](ForbiddenGaps/Parameters.lean#L56) | PCQ |
| [`Classification.pattern_count`](ForbiddenGaps/Parameters.lean#L72) | PCQ |
| [`Classification.same_skeleton`](ForbiddenGaps/Parameters.lean#L79) | PCQ |
| [`Classification.band_eq`](ForbiddenGaps/Parameters.lean#L98) | PCQ |
| [`Classification.wall_match`](ForbiddenGaps/Parameters.lean#L104) | PCQ |
| [`Classification.frame_indices`](ForbiddenGaps/Parameters.lean#L127) | PCQ |
| [`Classification.key_gap`](ForbiddenGaps/Parameters.lean#L139) | PCQ |
| [`Classification.key_prefix`](ForbiddenGaps/Parameters.lean#L145) | PCQ |
| [`Classification.jam_match`](ForbiddenGaps/Parameters.lean#L160) | PCQ |

## Components

| Declaration | Axioms |
|---|---|
| [`Classification.wall_unique`](ForbiddenGaps/Components.lean#L18) | PCQ |
| [`Classification.jam_unique`](ForbiddenGaps/Components.lean#L25) | PCQ |
| [`Classification.wall_preserved`](ForbiddenGaps/Components.lean#L36) | PCQ |
| [`Classification.Frame.stationary`](ForbiddenGaps/Components.lean#L46) | PCQ |
| [`Classification.Frame.preserved`](ForbiddenGaps/Components.lean#L53) | PCQ |
| [`Classification.Frame.key_eq`](ForbiddenGaps/Components.lean#L68) | PCQ |
| [`Classification.jam_preserved`](ForbiddenGaps/Components.lean#L87) | PCQ |
| [`Classification.main_iff`](ForbiddenGaps/Components.lean#L99) | PCQ |
| [`Classification.standard_main`](ForbiddenGaps/Components.lean#L105) | PCQ |
| [`Classification.name_unique`](ForbiddenGaps/Components.lean#L126) | PCQ |
| [`Classification.unique_class`](ForbiddenGaps/Components.lean#L139) | PCQ |
| [`Classification.component`](ForbiddenGaps/Components.lean#L150) | PCQ |
| [`Classification.classification`](ForbiddenGaps/Components.lean#L173) | PCQ |

## Coordinates

| Declaration | Axioms |
|---|---|
| [`Classification.wall_coordinates`](ForbiddenGaps/Coordinates.lean#L17) | PCQ |
| [`Classification.Frame.counts`](ForbiddenGaps/Coordinates.lean#L46) | PCQ |
| [`Classification.Frame.isolated`](ForbiddenGaps/Coordinates.lean#L61) | PCQ |
| [`Classification.Frame.separators`](ForbiddenGaps/Coordinates.lean#L72) | PCQ |
| [`Classification.Frame.exterior`](ForbiddenGaps/Coordinates.lean#L84) | PCQ |

## Reflection

| Declaration | Axioms |
|---|---|
| [`Classification.size_sigma`](ForbiddenGaps/Reflection.lean#L16) | PCQ |
| [`Classification.gap_sigma`](ForbiddenGaps/Reflection.lean#L20) | PCQ |
| [`Classification.bit_sigma`](ForbiddenGaps/Reflection.lean#L26) | PCQ |
| [`Classification.bond_sigma`](ForbiddenGaps/Reflection.lean#L45) | PCQ |
| [`Classification.down_sigma`](ForbiddenGaps/Reflection.lean#L55) | PCQ |
| [`Classification.tight_sigma`](ForbiddenGaps/Reflection.lean#L65) | PCQ |
| [`Classification.wall_sigma`](ForbiddenGaps/Reflection.lean#L71) | PCQ |
| [`Classification.pre_sigma`](ForbiddenGaps/Reflection.lean#L85) | PCQ |
| [`Classification.Frame.reflect`](ForbiddenGaps/Reflection.lean#L101) | PCQ |
| [`Classification.jam_sigma`](ForbiddenGaps/Reflection.lean#L140) | PCQ |

## Marker

| Declaration | Axioms |
|---|---|
| [`Neutral.lead_cut`](ForbiddenGaps/Marker.lean#L20) | P |
| [`Neutral.first_cut`](ForbiddenGaps/Marker.lean#L26) | P |
| [`Neutral.cut`](ForbiddenGaps/Marker.lean#L33) | PCQ |
| [`Neutral.swap_context`](ForbiddenGaps/Marker.lean#L42) | P |
| [`Neutral.right_lift`](ForbiddenGaps/Marker.lean#L47) | PCQ |
| [`Neutral.left_lift`](ForbiddenGaps/Marker.lean#L56) | PCQ |
| [`Neutral.prefix_safe`](ForbiddenGaps/Marker.lean#L65) | PCQ |
| [`Neutral.prefix_path`](ForbiddenGaps/Marker.lean#L73) | PCQ |
| [`Neutral.reorder_prefix`](ForbiddenGaps/Marker.lean#L81) | PCQ |
| [`Neutral.prepare`](ForbiddenGaps/Marker.lean#L89) | PCQ |
| [`Neutral.include_left`](ForbiddenGaps/Marker.lean#L104) | PCQ |
| [`Neutral.move_left`](ForbiddenGaps/Marker.lean#L114) | PCQ |
| [`Neutral.front_aux`](ForbiddenGaps/Marker.lean#L131) | PCQ |
| [`Neutral.front`](ForbiddenGaps/Marker.lean#L142) | PCQ |

## NeutralSort

| Declaration | Axioms |
|---|---|
| [`Neutral.no_right`](ForbiddenGaps/NeutralSort.lean#L17) | P |
| [`Neutral.no_gap`](ForbiddenGaps/NeutralSort.lean#L21) | P |
| [`Neutral.reorder_all`](ForbiddenGaps/NeutralSort.lean#L28) | PCQ |
| [`Neutral.sorted_ok`](ForbiddenGaps/NeutralSort.lean#L38) | PCQ |
| [`Neutral.insert_R`](ForbiddenGaps/NeutralSort.lean#L42) | PCQ |
| [`Neutral.insert_o`](ForbiddenGaps/NeutralSort.lean#L56) | PCQ |
| [`Neutral.insert_particle`](ForbiddenGaps/NeutralSort.lean#L75) | PCQ |
| [`Neutral.cross`](ForbiddenGaps/NeutralSort.lean#L90) | PCQ |
| [`Neutral.sweep`](ForbiddenGaps/NeutralSort.lean#L113) | PCQ |
| [`Neutral.normal_sorted`](ForbiddenGaps/NeutralSort.lean#L137) | PQ |
| [`Neutral.to_sorted`](ForbiddenGaps/NeutralSort.lean#L143) | PCQ |
| [`Neutral.connected`](ForbiddenGaps/NeutralSort.lean#L156) | PCQ |

## OneRightWords

| Declaration | Axioms |
|---|---|
| [`OneRight.no_R`](ForbiddenGaps/OneRightWords.lean#L28) | PQ |
| [`OneRight.expand_exists`](ForbiddenGaps/OneRightWords.lean#L34) | P |
| [`OneRight.count_R`](ForbiddenGaps/OneRightWords.lean#L46) | PQ |
| [`OneRight.expand_inj`](ForbiddenGaps/OneRightWords.lean#L50) | P |
| [`OneRight.cut_unique`](ForbiddenGaps/OneRightWords.lean#L59) | P |
| [`OneRight.read_inj`](ForbiddenGaps/OneRightWords.lean#L80) | PQ |
| [`OneRight.half_data`](ForbiddenGaps/OneRightWords.lean#L89) | PCQ |
| [`OneRight.legal_iff`](ForbiddenGaps/OneRightWords.lean#L96) | PCQ |
| [`OneRight.half_swap`](ForbiddenGaps/OneRightWords.lean#L107) | – |
| [`OneRight.half_context`](ForbiddenGaps/OneRightWords.lean#L115) | – |
| [`OneRight.read_step`](ForbiddenGaps/OneRightWords.lean#L121) | P |
| [`OneRight.Coded.symm`](ForbiddenGaps/OneRightWords.lean#L142) | – |
| [`OneRight.cross_R`](ForbiddenGaps/OneRightWords.lean#L147) | P |
| [`OneRight.binary_exchange`](ForbiddenGaps/OneRightWords.lean#L158) | PQ |
| [`OneRight.full_step`](ForbiddenGaps/OneRightWords.lean#L178) | PQ |

## OneRightGraph

| Declaration | Axioms |
|---|---|
| [`Compartments.Steps.join`](ForbiddenGaps/OneRightGraph.lean#L14) | P |
| [`Compartments.Steps.uncons`](ForbiddenGaps/OneRightGraph.lean#L22) | P |
| [`Compartments.Steps.reverse`](ForbiddenGaps/OneRightGraph.lean#L27) | P |
| [`OneRight.to_steps`](ForbiddenGaps/OneRightGraph.lean#L39) | PCQ |
| [`OneRight.of_steps`](ForbiddenGaps/OneRightGraph.lean#L50) | PCQ |
| [`OneRight.distance_steps`](ForbiddenGaps/OneRightGraph.lean#L79) | PCQ |
| [`OneRight.start_eq`](ForbiddenGaps/OneRightGraph.lean#L95) | P |
| [`OneRight.finish_eq`](ForbiddenGaps/OneRightGraph.lean#L99) | PCQ |
| [`OneRight.endpoints`](ForbiddenGaps/OneRightGraph.lean#L104) | PCQ |
| [`OneRight.one_right_distances`](ForbiddenGaps/OneRightGraph.lean#L119) | PCQ |

## Counting

| Declaration | Axioms |
|---|---|
| [`Counting.Sized.congr`](ForbiddenGaps/Counting.lean#L23) | PQ |
| [`Counting.Sized.unique`](ForbiddenGaps/Counting.lean#L28) | PQ |
| [`Counting.Sized.positive`](ForbiddenGaps/Counting.lean#L34) | PQ |
| [`Counting.Sized.prod`](ForbiddenGaps/Counting.lean#L40) | PCQ |
| [`Counting.Sized.via`](ForbiddenGaps/Counting.lean#L47) | PCQ |
| [`Counting.length_segment`](ForbiddenGaps/Counting.lean#L76) | P |
| [`Counting.segment_get`](ForbiddenGaps/Counting.lean#L80) | P |
| [`Counting.segment_append`](ForbiddenGaps/Counting.lean#L85) | PQ |
| [`Counting.segment_list`](ForbiddenGaps/Counting.lean#L100) | P |
| [`Counting.segment_sum`](ForbiddenGaps/Counting.lean#L111) | PCQ |
| [`Counting.prefix_sum`](ForbiddenGaps/Counting.lean#L120) | PCQ |
| [`Counting.all_gaps`](ForbiddenGaps/Counting.lean#L124) | P |
| [`Counting.segment_left`](ForbiddenGaps/Counting.lean#L128) | P |
| [`Counting.as_tuple`](ForbiddenGaps/Counting.lean#L143) | PQ |
| [`Counting.parts`](ForbiddenGaps/Counting.lean#L149) | PCQ |
| [`Counting.Content.perm`](ForbiddenGaps/Counting.lean#L161) | PCQ |
| [`Counting.Content.size`](ForbiddenGaps/Counting.lean#L171) | PQ |
| [`Counting.Content.parts`](ForbiddenGaps/Counting.lean#L175) | PCQ |
| [`Counting.legal`](ForbiddenGaps/Counting.lean#L179) | PCQ |

## Weave

| Declaration | Axioms |
|---|---|
| [`Counting.weave_clean`](ForbiddenGaps/Weave.lean#L29) | P |
| [`Counting.build_coords`](ForbiddenGaps/Weave.lean#L39) | PCQ |
| [`Counting.build_chain`](ForbiddenGaps/Weave.lean#L45) | PCQ |
| [`Counting.build_content`](ForbiddenGaps/Weave.lean#L60) | PCQ |
| [`Counting.build_recover`](ForbiddenGaps/Weave.lean#L72) | PCQ |
| [`Counting.pattern_bonds`](ForbiddenGaps/Weave.lean#L83) | PCQ |
| [`Counting.pattern_descents`](ForbiddenGaps/Weave.lean#L104) | PCQ |

## JamParts

| Declaration | Axioms |
|---|---|
| [`Counting.valid_key`](ForbiddenGaps/JamParts.lean#L44) | PCQ |
| [`Counting.center_eq`](ForbiddenGaps/JamParts.lean#L62) | PCQ |
| [`Counting.decompose`](ForbiddenGaps/JamParts.lean#L74) | PCQ |

## JamCount

| Declaration | Axioms |
|---|---|
| [`Counting.key_ext`](ForbiddenGaps/JamCount.lean#L17) | PQ |
| [`Counting.Exterior.parts`](ForbiddenGaps/JamCount.lean#L24) | PQ |
| [`Counting.Exterior.inject`](ForbiddenGaps/JamCount.lean#L33) | P |
| [`Counting.read_middle`](ForbiddenGaps/JamCount.lean#L42) | PQ |
| [`Counting.frame_of_middle`](ForbiddenGaps/JamCount.lean#L50) | PCQ |
| [`Counting.build_jam`](ForbiddenGaps/JamCount.lean#L77) | PCQ |
| [`Counting.jam_size`](ForbiddenGaps/JamCount.lean#L120) | PCQ |
| [`Counting.jam_nonempty_iff`](ForbiddenGaps/JamCount.lean#L136) | PCQ |

## Threshold

| Declaration | Axioms |
|---|---|
| [`Counting.Sized.diff`](ForbiddenGaps/Threshold.lean#L15) | PCQ |
| [`Counting.bump_total`](ForbiddenGaps/Threshold.lean#L37) | PCQ |
| [`Counting.bump_onto`](ForbiddenGaps/Threshold.lean#L41) | PQ |
| [`Counting.entry_tuple`](ForbiddenGaps/Threshold.lean#L50) | P |
| [`Counting.residual`](ForbiddenGaps/Threshold.lean#L54) | PCQ |
| [`Counting.above_size`](ForbiddenGaps/Threshold.lean#L64) | PCQ |
| [`Counting.above_nonempty`](ForbiddenGaps/Threshold.lean#L85) | PCQ |

## WallBands

| Declaration | Axioms |
|---|---|
| [`Counting.WallBand.first`](ForbiddenGaps/WallBands.lean#L28) | PQ |
| [`Counting.WallBand.second`](ForbiddenGaps/WallBands.lean#L32) | PCQ |
| [`Counting.WallBand.le`](ForbiddenGaps/WallBands.lean#L36) | PQ |
| [`Counting.WallBand.unique`](ForbiddenGaps/WallBands.lean#L44) | PQ |
| [`Counting.WallBand.at_gap`](ForbiddenGaps/WallBands.lean#L48) | PCQ |
| [`Counting.band_start`](ForbiddenGaps/WallBands.lean#L55) | PCQ |
| [`Counting.WallBand.interval`](ForbiddenGaps/WallBands.lean#L84) | PQ |
| [`Counting.WallBand.max_exists`](ForbiddenGaps/WallBands.lean#L92) | PCQ |
| [`Counting.WallBand.infinite`](ForbiddenGaps/WallBands.lean#L101) | PCQ |

## WallCount

| Declaration | Axioms |
|---|---|
| [`Counting.read_wall`](ForbiddenGaps/WallCount.lean#L19) | PCQ |
| [`Counting.build_wall`](ForbiddenGaps/WallCount.lean#L35) | PCQ |
| [`Counting.wall_via`](ForbiddenGaps/WallCount.lean#L63) | PCQ |
| [`Counting.wall_witness`](ForbiddenGaps/WallCount.lean#L76) | PCQ |
| [`Counting.wall_nonempty_iff`](ForbiddenGaps/WallCount.lean#L96) | PCQ |
| [`Counting.wall_size_infinite`](ForbiddenGaps/WallCount.lean#L107) | PCQ |
| [`Counting.wall_size_finite`](ForbiddenGaps/WallCount.lean#L115) | PCQ |

## Families

| Declaration | Axioms |
|---|---|
| [`Counting.Sized.mono`](ForbiddenGaps/Families.lean#L12) | PQ |
| [`Counting.Sized.empty`](ForbiddenGaps/Families.lean#L18) | PQ |
| [`Counting.Sized.one`](ForbiddenGaps/Families.lean#L22) | PQ |
| [`Counting.Sized.add`](ForbiddenGaps/Families.lean#L27) | PCQ |
| [`Counting.Sized.range`](ForbiddenGaps/Families.lean#L36) | PCQ |
| [`Counting.Sized.fibers`](ForbiddenGaps/Families.lean#L62) | PCQ |

## KeyCode

| Declaration | Axioms |
|---|---|
| [`Counting.entries_eq`](ForbiddenGaps/KeyCode.lean#L44) | PQ |
| [`Counting.entry_segment`](ForbiddenGaps/KeyCode.lean#L56) | P |
| [`Counting.interleave_even`](ForbiddenGaps/KeyCode.lean#L60) | PQ |
| [`Counting.interleave_odd`](ForbiddenGaps/KeyCode.lean#L66) | PQ |
| [`Counting.encode_blocks`](ForbiddenGaps/KeyCode.lean#L72) | PQ |
| [`Counting.encode_free`](ForbiddenGaps/KeyCode.lean#L82) | PCQ |
| [`Counting.blocks_iso`](ForbiddenGaps/KeyCode.lean#L94) | PQ |
| [`Counting.encode_valid`](ForbiddenGaps/KeyCode.lean#L103) | PQ |
| [`Counting.recover_key`](ForbiddenGaps/KeyCode.lean#L120) | PCQ |

## KeyWeight

| Declaration | Axioms |
|---|---|
| [`Counting.parity_sum`](ForbiddenGaps/KeyWeight.lean#L12) | PCQ |
| [`Counting.weight_split`](ForbiddenGaps/KeyWeight.lean#L25) | PCQ |
| [`Counting.weight_free`](ForbiddenGaps/KeyWeight.lean#L34) | PCQ |
| [`Counting.free_size`](ForbiddenGaps/KeyWeight.lean#L56) | PCQ |
| [`Counting.keys_fiber`](ForbiddenGaps/KeyWeight.lean#L69) | PCQ |

## Coefficients

| Declaration | Axioms |
|---|---|
| [`Counting.iso_cons`](ForbiddenGaps/Coefficients.lean#L31) | PQ |
| [`Counting.iso_size`](ForbiddenGaps/Coefficients.lean#L46) | PCQ |
| [`Counting.keys_size`](ForbiddenGaps/Coefficients.lean#L85) | PCQ |

## ComponentCount

| Declaration | Axioms |
|---|---|
| [`Counting.class_good`](ForbiddenGaps/ComponentCount.lean#L42) | PCQ |
| [`Counting.count_sets`](ForbiddenGaps/ComponentCount.lean#L46) | PCQ |
| [`Counting.main_exists`](ForbiddenGaps/ComponentCount.lean#L74) | PCQ |
| [`Counting.starts_size`](ForbiddenGaps/ComponentCount.lean#L84) | PCQ |
| [`Counting.wall_names`](ForbiddenGaps/ComponentCount.lean#L92) | PCQ |
| [`Counting.jam_names`](ForbiddenGaps/ComponentCount.lean#L110) | PCQ |

## CountFormula

| Declaration | Axioms |
|---|---|
| [`Counting.count_absent`](ForbiddenGaps/CountFormula.lean#L15) | PCQ |
| [`Counting.count_components`](ForbiddenGaps/CountFormula.lean#L38) | PCQ |

## SingletonCount

| Declaration | Axioms |
|---|---|
| [`Counting.repeat_iso`](ForbiddenGaps/SingletonCount.lean#L11) | P |
| [`Counting.constant_iso`](ForbiddenGaps/SingletonCount.lean#L17) | PQ |
| [`Counting.ell_singleton`](ForbiddenGaps/SingletonCount.lean#L26) | PCQ |
| [`Counting.residual_choose`](ForbiddenGaps/SingletonCount.lean#L41) | PQ |
| [`Counting.jam_singleton`](ForbiddenGaps/SingletonCount.lean#L49) | PCQ |
| [`Counting.count_singleton`](ForbiddenGaps/SingletonCount.lean#L61) | PCQ |
| [`Counting.summand`](ForbiddenGaps/SingletonCount.lean#L68) | PCQ |
| [`Counting.jam_lower`](ForbiddenGaps/SingletonCount.lean#L74) | PCQ |
| [`Counting.count_lower`](ForbiddenGaps/SingletonCount.lean#L87) | PCQ |

## BandBounds

| Declaration | Axioms |
|---|---|
| [`Counting.jam_zero`](ForbiddenGaps/BandBounds.lean#L14) | PCQ |
| [`Counting.count_no_iso`](ForbiddenGaps/BandBounds.lean#L21) | PCQ |
| [`Counting.Start.two`](ForbiddenGaps/BandBounds.lean#L26) | PQ |
| [`Counting.Start.spacing`](ForbiddenGaps/BandBounds.lean#L31) | PQ |
| [`Counting.beta_le`](ForbiddenGaps/BandBounds.lean#L40) | PCQ |
| [`Counting.beta_mono`](ForbiddenGaps/BandBounds.lean#L62) | PCQ |
| [`Counting.beta_lt`](ForbiddenGaps/BandBounds.lean#L66) | PCQ |

## FiniteBands

| Declaration | Axioms |
|---|---|
| [`Counting.band_cases`](ForbiddenGaps/FiniteBands.lean#L28) | PCQ |
| [`Counting.visible_size`](ForbiddenGaps/FiniteBands.lean#L47) | PCQ |
| [`Counting.visible_band`](ForbiddenGaps/FiniteBands.lean#L59) | – |
| [`Counting.band_upper`](ForbiddenGaps/FiniteBands.lean#L65) | PCQ |
| [`Counting.last_start`](ForbiddenGaps/FiniteBands.lean#L74) | PCQ |
| [`Counting.attain_bands`](ForbiddenGaps/FiniteBands.lean#L94) | PCQ |
| [`Counting.bounded_iff`](ForbiddenGaps/FiniteBands.lean#L107) | PCQ |
| [`Counting.band_maximum`](ForbiddenGaps/FiniteBands.lean#L120) | PCQ |

## LengthCount

| Declaration | Axioms |
|---|---|
| [`Counting.three_counts`](ForbiddenGaps/LengthCount.lean#L27) | PQ |
| [`Counting.number_correct`](ForbiddenGaps/LengthCount.lean#L33) | PCQ |
| [`Counting.same_content`](ForbiddenGaps/LengthCount.lean#L42) | PCQ |
| [`Counting.length_iff`](ForbiddenGaps/LengthCount.lean#L52) | PCQ |
| [`Counting.total_correct`](ForbiddenGaps/LengthCount.lean#L85) | PCQ |
| [`Counting.linear`](ForbiddenGaps/LengthCount.lean#L98) | PCQ |
| [`Counting.sum_bound`](ForbiddenGaps/LengthCount.lean#L107) | PCQ |
| [`Counting.total_cubic`](ForbiddenGaps/LengthCount.lean#L115) | PCQ |
| [`Counting.total_bigO`](ForbiddenGaps/LengthCount.lean#L127) | PCQ |

## TwoRightStats

| Declaration | Axioms |
|---|---|
| [`TwoRight.offsets`](ForbiddenGaps/TwoRightStats.lean#L32) | PQ |
| [`TwoRight.swap_effect`](ForbiddenGaps/TwoRightStats.lean#L51) | PCQ |
| [`TwoRight.position_bound`](ForbiddenGaps/TwoRightStats.lean#L72) | PCQ |

## TwoRightBarrier

| Declaration | Axioms |
|---|---|
| [`TwoRight.rank_prefix`](ForbiddenGaps/TwoRightBarrier.lean#L19) | PQ |
| [`TwoRight.inside_skip`](ForbiddenGaps/TwoRightBarrier.lean#L26) | PQ |
| [`TwoRight.inside_none`](ForbiddenGaps/TwoRightBarrier.lean#L34) | PCQ |
| [`TwoRight.inside_one`](ForbiddenGaps/TwoRightBarrier.lean#L41) | PCQ |
| [`TwoRight.turn_bound`](ForbiddenGaps/TwoRightBarrier.lean#L53) | PCQ |
| [`TwoRight.edge_bound`](ForbiddenGaps/TwoRightBarrier.lean#L74) | PCQ |
| [`TwoRight.path_bound`](ForbiddenGaps/TwoRightBarrier.lean#L95) | PCQ |

## TwoRightWords

| Declaration | Axioms |
|---|---|
| [`TwoRight.pad_zero`](ForbiddenGaps/TwoRightWords.lean#L23) | – |
| [`TwoRight.pad_succ`](ForbiddenGaps/TwoRightWords.lean#L26) | P |
| [`TwoRight.pad_last`](ForbiddenGaps/TwoRightWords.lean#L30) | P |
| [`TwoRight.pad_L`](ForbiddenGaps/TwoRightWords.lean#L36) | PQ |
| [`TwoRight.pad_R`](ForbiddenGaps/TwoRightWords.lean#L40) | PQ |
| [`TwoRight.pad_position`](ForbiddenGaps/TwoRightWords.lean#L44) | PQ |
| [`TwoRight.pad_rank`](ForbiddenGaps/TwoRightWords.lean#L52) | P |
| [`TwoRight.pad_inside`](ForbiddenGaps/TwoRightWords.lean#L58) | PQ |
| [`TwoRight.endpoint_values`](ForbiddenGaps/TwoRightWords.lean#L68) | PCQ |
| [`TwoRight.pad_legal`](ForbiddenGaps/TwoRightWords.lean#L75) | PCQ |
| [`TwoRight.pad_first`](ForbiddenGaps/TwoRightWords.lean#L81) | P |
| [`TwoRight.pad_lead`](ForbiddenGaps/TwoRightWords.lean#L87) | PQ |
| [`TwoRight.source_good`](ForbiddenGaps/TwoRightWords.lean#L93) | PCQ |
| [`TwoRight.target_good`](ForbiddenGaps/TwoRightWords.lean#L98) | PCQ |
| [`TwoRight.legal_lower`](ForbiddenGaps/TwoRightWords.lean#L102) | PCQ |
| [`TwoRight.ambient_lower`](ForbiddenGaps/TwoRightWords.lean#L109) | PCQ |

## TwoRightPaths

| Declaration | Axioms |
|---|---|
| [`TwoRight.swap_pre`](ForbiddenGaps/TwoRightPaths.lean#L16) | P |
| [`TwoRight.swap_pad`](ForbiddenGaps/TwoRightPaths.lean#L21) | P |
| [`TwoRight.store_one`](ForbiddenGaps/TwoRightPaths.lean#L25) | P |
| [`TwoRight.left_one`](ForbiddenGaps/TwoRightPaths.lean#L32) | P |
| [`TwoRight.restore_one`](ForbiddenGaps/TwoRightPaths.lean#L38) | PQ |
| [`TwoRight.turn_once`](ForbiddenGaps/TwoRightPaths.lean#L44) | P |
| [`TwoRight.ambient_path`](ForbiddenGaps/TwoRightPaths.lean#L49) | PQ |
| [`TwoRight.legal_path`](ForbiddenGaps/TwoRightPaths.lean#L60) | PCQ |
| [`TwoRight.two_right_distances`](ForbiddenGaps/TwoRightPaths.lean#L79) | PCQ |

## InitialBand

| Declaration | Axioms |
|---|---|
| [`TwoRight.initial_main`](ForbiddenGaps/InitialBand.lean#L15) | PCQ |
| [`TwoRight.initial_connected`](ForbiddenGaps/InitialBand.lean#L30) | PCQ |
| [`TwoRight.main_endpoints`](ForbiddenGaps/InitialBand.lean#L36) | PCQ |

## Shapes

| Declaration | Axioms |
|---|---|
| [`Counting.prepend_size`](ForbiddenGaps/Shapes.lean#L31) | PCQ |
| [`Counting.split_size`](ForbiddenGaps/Shapes.lean#L39) | PCQ |
| [`Counting.shapes_no_R`](ForbiddenGaps/Shapes.lean#L46) | PCQ |
| [`Counting.shapes_no_L`](ForbiddenGaps/Shapes.lean#L81) | PCQ |
| [`Counting.after_positive`](ForbiddenGaps/Shapes.lean#L94) | PCQ |
| [`Counting.base_row`](ForbiddenGaps/Shapes.lean#L113) | PCQ |
| [`Counting.next_shapes`](ForbiddenGaps/Shapes.lean#L125) | PCQ |
| [`Counting.next_row`](ForbiddenGaps/Shapes.lean#L147) | PCQ |
| [`Counting.shapes_size`](ForbiddenGaps/Shapes.lean#L156) | PCQ |
| [`Counting.tally_le`](ForbiddenGaps/Shapes.lean#L161) | PCQ |

## BondIndex

| Declaration | Axioms |
|---|---|
| [`Counting.pair_iff`](ForbiddenGaps/BondIndex.lean#L23) | PCQ |
| [`Counting.slot_mem`](ForbiddenGaps/BondIndex.lean#L27) | PCQ |
| [`Counting.tally_sum`](ForbiddenGaps/BondIndex.lean#L32) | PCQ |
| [`Counting.slots_card`](ForbiddenGaps/BondIndex.lean#L47) | PCQ |
| [`Counting.Shapes.length`](ForbiddenGaps/BondIndex.lean#L56) | PQ |
| [`Counting.Content.shape`](ForbiddenGaps/BondIndex.lean#L62) | P |
| [`Counting.standard_card`](ForbiddenGaps/BondIndex.lean#L75) | PCQ |

## Reindex

| Declaration | Axioms |
|---|---|
| [`Counting.Sized.subfamily`](ForbiddenGaps/Reindex.lean#L11) | PCQ |
| [`Counting.Sized.image`](ForbiddenGaps/Reindex.lean#L19) | PCQ |
| [`Counting.Sized.uniform`](ForbiddenGaps/Reindex.lean#L26) | PCQ |
| [`Counting.perm_slots`](ForbiddenGaps/Reindex.lean#L51) | PCQ |

## Fibers

| Declaration | Axioms |
|---|---|
| [`Counting.payload_size`](ForbiddenGaps/Fibers.lean#L29) | PCQ |
| [`Counting.payload_perm`](ForbiddenGaps/Fibers.lean#L37) | PCQ |
| [`Counting.slots_size`](ForbiddenGaps/Fibers.lean#L50) | PCQ |
| [`Counting.W_zero`](ForbiddenGaps/Fibers.lean#L67) | PCQ |
| [`Counting.W_le`](ForbiddenGaps/Fibers.lean#L72) | PCQ |
| [`Counting.vertex_payload`](ForbiddenGaps/Fibers.lean#L77) | PCQ |
| [`Counting.payload_vertex`](ForbiddenGaps/Fibers.lean#L86) | PCQ |
| [`Counting.fiber_size`](ForbiddenGaps/Fibers.lean#L103) | PCQ |
| [`Counting.layer_size`](ForbiddenGaps/Fibers.lean#L118) | PCQ |

## Exceptional

| Declaration | Axioms |
|---|---|
| [`Counting.tau_inj`](ForbiddenGaps/Exceptional.lean#L25) | PQ |
| [`Counting.tau_ne`](ForbiddenGaps/Exceptional.lean#L33) | PCQ |
| [`Counting.tau_bond`](ForbiddenGaps/Exceptional.lean#L39) | PCQ |
| [`Counting.chain_slots`](ForbiddenGaps/Exceptional.lean#L47) | PCQ |
| [`Counting.chain_tally`](ForbiddenGaps/Exceptional.lean#L62) | PCQ |
| [`Counting.Outside.cases`](ForbiddenGaps/Exceptional.lean#L67) | PCQ |
| [`Counting.outside_chain`](ForbiddenGaps/Exceptional.lean#L74) | PCQ |
| [`Counting.exceptional_skeleton`](ForbiddenGaps/Exceptional.lean#L85) | PCQ |
| [`Counting.exceptional_slot`](ForbiddenGaps/Exceptional.lean#L95) | PCQ |
| [`Counting.exceptional_le`](ForbiddenGaps/Exceptional.lean#L109) | PCQ |

## GraphMass

| Declaration | Axioms |
|---|---|
| [`Counting.gapTuple_list`](ForbiddenGaps/GraphMass.lean#L19) | PCQ |
| [`Counting.exceptional_inj`](ForbiddenGaps/GraphMass.lean#L29) | PCQ |
| [`Counting.exceptional_injection`](ForbiddenGaps/GraphMass.lean#L39) | PCQ |
| [`Counting.sum_terms`](ForbiddenGaps/GraphMass.lean#L53) | PCQ |
| [`Counting.weighted_eq`](ForbiddenGaps/GraphMass.lean#L61) | PCQ |
| [`Counting.vertex_size`](ForbiddenGaps/GraphMass.lean#L69) | PCQ |
| [`Counting.exceptional_sizes`](ForbiddenGaps/GraphMass.lean#L83) | PCQ |
| [`Counting.outside_size`](ForbiddenGaps/GraphMass.lean#L90) | PCQ |
| [`Counting.main_mass`](ForbiddenGaps/GraphMass.lean#L106) | PCQ |

## Sharpness

| Declaration | Axioms |
|---|---|
| [`Counting.high_two`](ForbiddenGaps/Sharpness.lean#L16) | PCQ |
| [`Counting.many_outside`](ForbiddenGaps/Sharpness.lean#L24) | PCQ |
| [`Counting.one_L_upper`](ForbiddenGaps/Sharpness.lean#L37) | PCQ |
| [`Counting.two_layers`](ForbiddenGaps/Sharpness.lean#L49) | PQ |
| [`Counting.small_loss`](ForbiddenGaps/Sharpness.lean#L62) | PCQ |
| [`Counting.sharp_compare`](ForbiddenGaps/Sharpness.lean#L74) | PCQ |
| [`Counting.mass_sharp`](ForbiddenGaps/Sharpness.lean#L91) | PCQ |
| [`Counting.mass_convergence`](ForbiddenGaps/Sharpness.lean#L106) | PCQ |

## BandInterpretation

| Declaration | Axioms |
|---|---|
| [`Counting.band_interval`](ForbiddenGaps/BandInterpretation.lean#L16) | PCQ |
| [`Counting.iso_band`](ForbiddenGaps/BandInterpretation.lean#L39) | PCQ |
| [`Counting.beta_correct`](ForbiddenGaps/BandInterpretation.lean#L68) | PCQ |

## FirstLow

| Declaration | Axioms |
|---|---|
| [`TwoLeft.low_succ`](ForbiddenGaps/FirstLow.lean#L35) | PCQ |
| [`TwoLeft.new_low`](ForbiddenGaps/FirstLow.lean#L39) | PCQ |
| [`TwoLeft.front_stays`](ForbiddenGaps/FirstLow.lean#L63) | PCQ |
| [`TwoLeft.crossing`](ForbiddenGaps/FirstLow.lean#L76) | PCQ |
| [`TwoLeft.exit_edge`](ForbiddenGaps/FirstLow.lean#L98) | PCQ |
| [`TwoLeft.exit_path`](ForbiddenGaps/FirstLow.lean#L104) | PCQ |

## CrossingCost

| Declaration | Axioms |
|---|---|
| [`TwoLeft.increments`](ForbiddenGaps/CrossingCost.lean#L34) | PQ |
| [`TwoLeft.one_step`](ForbiddenGaps/CrossingCost.lean#L53) | PCQ |
| [`TwoLeft.costs`](ForbiddenGaps/CrossingCost.lean#L66) | PCQ |
| [`TwoLeft.suffix_empty`](ForbiddenGaps/CrossingCost.lean#L77) | PCQ |
| [`TwoLeft.pad_values`](ForbiddenGaps/CrossingCost.lean#L89) | PCQ |
| [`TwoLeft.witness_values`](ForbiddenGaps/CrossingCost.lean#L101) | PCQ |

## HighPair

| Declaration | Axioms |
|---|---|
| [`TwoLeft.rights_zero`](ForbiddenGaps/HighPair.lean#L21) | – |
| [`TwoLeft.rights_succ`](ForbiddenGaps/HighPair.lean#L24) | P |
| [`TwoLeft.rights_last`](ForbiddenGaps/HighPair.lean#L28) | P |
| [`TwoLeft.rights_L`](ForbiddenGaps/HighPair.lean#L34) | PQ |
| [`TwoLeft.rights_R`](ForbiddenGaps/HighPair.lean#L38) | PQ |
| [`TwoLeft.rights_o`](ForbiddenGaps/HighPair.lean#L42) | PQ |
| [`TwoLeft.rights_values`](ForbiddenGaps/HighPair.lean#L47) | PCQ |
| [`TwoLeft.endpoints`](ForbiddenGaps/HighPair.lean#L61) | PCQ |
| [`TwoLeft.pad_before`](ForbiddenGaps/HighPair.lean#L67) | P |
| [`TwoLeft.opposite`](ForbiddenGaps/HighPair.lean#L73) | PCQ |
| [`TwoLeft.lower`](ForbiddenGaps/HighPair.lean#L80) | PCQ |
| [`TwoLeft.ambient_lower`](ForbiddenGaps/HighPair.lean#L102) | PCQ |

## RunPaths

| Declaration | Axioms |
|---|---|
| [`TwoLeft.line`](ForbiddenGaps/RunPaths.lean#L15) | PQ |
| [`TwoLeft.legal_line`](ForbiddenGaps/RunPaths.lean#L29) | PQ |
| [`TwoLeft.rights_swap`](ForbiddenGaps/RunPaths.lean#L38) | P |
| [`TwoLeft.rights_good`](ForbiddenGaps/RunPaths.lean#L42) | PCQ |
| [`TwoLeft.lead_rights`](ForbiddenGaps/RunPaths.lean#L49) | P |
| [`TwoLeft.pad_add`](ForbiddenGaps/RunPaths.lean#L53) | P |
| [`TwoLeft.alternating_good`](ForbiddenGaps/RunPaths.lean#L57) | PCQ |
| [`TwoLeft.across_second`](ForbiddenGaps/RunPaths.lean#L70) | PCQ |
| [`TwoLeft.shift_first`](ForbiddenGaps/RunPaths.lean#L83) | PCQ |

## VacancyRun

| Declaration | Axioms |
|---|---|
| [`TwoLeft.rectangle`](ForbiddenGaps/VacancyRun.lean#L13) | PQ |
| [`TwoLeft.low_rectangle`](ForbiddenGaps/VacancyRun.lean#L35) | PCQ |
| [`TwoLeft.flip_first`](ForbiddenGaps/VacancyRun.lean#L54) | PCQ |
| [`TwoLeft.free_rectangle`](ForbiddenGaps/VacancyRun.lean#L67) | PCQ |
| [`TwoLeft.restore`](ForbiddenGaps/VacancyRun.lean#L75) | PCQ |

## HighDistance

| Declaration | Axioms |
|---|---|
| [`TwoLeft.cut_iff`](ForbiddenGaps/HighDistance.lean#L13) | PCQ |
| [`TwoLeft.legal_path`](ForbiddenGaps/HighDistance.lean#L38) | PCQ |
| [`TwoLeft.ambient_path`](ForbiddenGaps/HighDistance.lean#L58) | PCQ |
| [`TwoLeft.counts`](ForbiddenGaps/HighDistance.lean#L68) | PCQ |
| [`TwoLeft.leading_R`](ForbiddenGaps/HighDistance.lean#L72) | PCQ |
| [`TwoLeft.main_pair`](ForbiddenGaps/HighDistance.lean#L83) | PCQ |
| [`TwoLeft.high_pair_distances`](ForbiddenGaps/HighDistance.lean#L99) | PCQ |

## PairMetrics

| Declaration | Axioms |
|---|---|
| [`Metrics.exact_of_steps`](ForbiddenGaps/PairMetrics.lean#L24) | PCQ |
| [`Metrics.distance_eq`](ForbiddenGaps/PairMetrics.lean#L32) | PCQ |
| [`Metrics.steps_exist`](ForbiddenGaps/PairMetrics.lean#L37) | P |
| [`Metrics.pair_exact`](ForbiddenGaps/PairMetrics.lean#L56) | PCQ |
| [`Metrics.word_length`](ForbiddenGaps/PairMetrics.lean#L64) | PQ |
| [`Metrics.finite_pairs`](ForbiddenGaps/PairMetrics.lean#L69) | PCQ |
| [`Metrics.peak_exists`](ForbiddenGaps/PairMetrics.lean#L95) | PCQ |

## Excess

| Declaration | Axioms |
|---|---|
| [`Metrics.pair_exists`](ForbiddenGaps/Excess.lean#L26) | PCQ |
| [`Metrics.diameter_exists`](ForbiddenGaps/Excess.lean#L31) | PCQ |
| [`Metrics.Pair.at_length`](ForbiddenGaps/Excess.lean#L38) | PCQ |
| [`Metrics.length_peak`](ForbiddenGaps/Excess.lean#L42) | PCQ |
| [`Metrics.baseline_eq`](ForbiddenGaps/Excess.lean#L53) | PCQ |
| [`Metrics.excess_exists`](ForbiddenGaps/Excess.lean#L57) | PCQ |
| [`Metrics.DiameterExcess.witness`](ForbiddenGaps/Excess.lean#L84) | PCQ |
| [`Metrics.PairExcess.witness`](ForbiddenGaps/Excess.lean#L94) | PCQ |

## ExcessLower

| Declaration | Axioms |
|---|---|
| [`Metrics.of_exact`](ForbiddenGaps/ExcessLower.lean#L16) | PCQ |
| [`Metrics.high_excess`](ForbiddenGaps/ExcessLower.lean#L23) | PCQ |
| [`Metrics.separated_excess`](ForbiddenGaps/ExcessLower.lean#L38) | PCQ |
| [`Metrics.interval_lower`](ForbiddenGaps/ExcessLower.lean#L54) | PCQ |
| [`Metrics.quadratic_lower`](ForbiddenGaps/ExcessLower.lean#L65) | PCQ |

## Corners

| Declaration | Axioms |
|---|---|
| [`Metrics.sum_potentials`](ForbiddenGaps/Corners.lean#L34) | PQ |
| [`Metrics.complement`](ForbiddenGaps/Corners.lean#L43) | PQ |
| [`Metrics.up_prefix`](ForbiddenGaps/Corners.lean#L47) | PQ |
| [`Metrics.up_step`](ForbiddenGaps/Corners.lean#L65) | PCQ |
| [`Metrics.up_bound`](ForbiddenGaps/Corners.lean#L72) | PCQ |
| [`Metrics.corner_counts`](ForbiddenGaps/Corners.lean#L78) | PQ |
| [`Metrics.up_north`](ForbiddenGaps/Corners.lean#L83) | PQ |
| [`Metrics.down_south`](ForbiddenGaps/Corners.lean#L97) | PQ |
| [`Metrics.up_south`](ForbiddenGaps/Corners.lean#L111) | PQ |

## VacancyDrift

| Declaration | Axioms |
|---|---|
| [`Metrics.Drift.effect`](ForbiddenGaps/VacancyDrift.lean#L20) | PQ |
| [`Metrics.Drift.reflect`](ForbiddenGaps/VacancyDrift.lean#L28) | P |
| [`Metrics.first_hole`](ForbiddenGaps/VacancyDrift.lean#L35) | P |
| [`Metrics.first_legal`](ForbiddenGaps/VacancyDrift.lean#L46) | PCQ |
| [`Metrics.left_or_drift`](ForbiddenGaps/VacancyDrift.lean#L68) | PCQ |
| [`Metrics.right_or_drift`](ForbiddenGaps/VacancyDrift.lean#L86) | PCQ |

## CornerProgress

| Declaration | Axioms |
|---|---|
| [`Metrics.binary_order`](ForbiddenGaps/CornerProgress.lean#L12) | P |
| [`Metrics.particles`](ForbiddenGaps/CornerProgress.lean#L26) | P |
| [`Metrics.flip_drop`](ForbiddenGaps/CornerProgress.lean#L31) | PQ |
| [`Metrics.packed_good`](ForbiddenGaps/CornerProgress.lean#L39) | PCQ |
| [`Metrics.down_of_up`](ForbiddenGaps/CornerProgress.lean#L47) | PQ |
| [`Metrics.north_progress`](ForbiddenGaps/CornerProgress.lean#L54) | PCQ |
| [`Metrics.south_progress`](ForbiddenGaps/CornerProgress.lean#L71) | PCQ |

## CornerRoutes

| Declaration | Axioms |
|---|---|
| [`Metrics.content_step`](ForbiddenGaps/CornerRoutes.lean#L11) | PQ |
| [`Metrics.descend`](ForbiddenGaps/CornerRoutes.lean#L17) | PCQ |
| [`Metrics.routes`](ForbiddenGaps/CornerRoutes.lean#L37) | PCQ |
| [`Metrics.short_route`](ForbiddenGaps/CornerRoutes.lean#L45) | PCQ |
| [`Metrics.unrestricted`](ForbiddenGaps/CornerRoutes.lean#L55) | PQ |
| [`Metrics.ambient_le`](ForbiddenGaps/CornerRoutes.lean#L58) | PCQ |
| [`Metrics.ambient_corners`](ForbiddenGaps/CornerRoutes.lean#L66) | PCQ |
| [`Metrics.north_main`](ForbiddenGaps/CornerRoutes.lean#L77) | PCQ |
| [`Metrics.south_main`](ForbiddenGaps/CornerRoutes.lean#L85) | PCQ |

## LowDiameter

| Declaration | Axioms |
|---|---|
| [`Metrics.diameter_lower`](ForbiddenGaps/LowDiameter.lean#L12) | PCQ |
| [`Metrics.interval_main`](ForbiddenGaps/LowDiameter.lean#L21) | PCQ |
| [`Metrics.interval_diameter`](ForbiddenGaps/LowDiameter.lean#L31) | PCQ |
| [`Metrics.low_iff`](ForbiddenGaps/LowDiameter.lean#L48) | PCQ |
| [`Metrics.low_good`](ForbiddenGaps/LowDiameter.lean#L54) | PCQ |
| [`Metrics.low_interval`](ForbiddenGaps/LowDiameter.lean#L58) | PCQ |
| [`Metrics.low_diameter`](ForbiddenGaps/LowDiameter.lean#L69) | PCQ |
| [`Metrics.excess_order`](ForbiddenGaps/LowDiameter.lean#L78) | PCQ |
| [`Metrics.interval_excess`](ForbiddenGaps/LowDiameter.lean#L89) | PCQ |
| [`Metrics.empty_excess`](ForbiddenGaps/LowDiameter.lean#L97) | PCQ |

## OrderBounds

| Declaration | Axioms |
|---|---|
| [`Metrics.find_cut`](ForbiddenGaps/OrderBounds.lean#L16) | PCQ |
| [`Metrics.excess_high_band`](ForbiddenGaps/OrderBounds.lean#L34) | PCQ |
| [`Metrics.multiple_lower`](ForbiddenGaps/OrderBounds.lean#L42) | PCQ |
| [`Metrics.finite_interval`](ForbiddenGaps/OrderBounds.lean#L54) | PCQ |
| [`Metrics.single_band`](ForbiddenGaps/OrderBounds.lean#L66) | PCQ |

## PointMass

| Declaration | Axioms |
|---|---|
| [`Counting.tail_diff`](ForbiddenGaps/PointMass.lean#L24) | PQ |
| [`Counting.point_size`](ForbiddenGaps/PointMass.lean#L38) | PCQ |
| [`Counting.restricted_size`](ForbiddenGaps/PointMass.lean#L52) | PCQ |
| [`Counting.remaining_slots`](ForbiddenGaps/PointMass.lean#L68) | PCQ |
| [`Counting.amount_lower`](ForbiddenGaps/PointMass.lean#L87) | PCQ |
| [`Counting.amount_upper`](ForbiddenGaps/PointMass.lean#L109) | PCQ |

## SlotBounds

| Declaration | Axioms |
|---|---|
| [`Counting.rising_lower`](ForbiddenGaps/SlotBounds.lean#L11) | PCQ |
| [`Counting.slot_lower`](ForbiddenGaps/SlotBounds.lean#L41) | PCQ |
| [`Counting.slot_upper`](ForbiddenGaps/SlotBounds.lean#L54) | PCQ |

## TotalPopulation

| Declaration | Axioms |
|---|---|
| [`Counting.bare_size`](ForbiddenGaps/TotalPopulation.lean#L14) | PCQ |
| [`Counting.all_content`](ForbiddenGaps/TotalPopulation.lean#L50) | PCQ |
| [`Counting.vertex_sandwich`](ForbiddenGaps/TotalPopulation.lean#L78) | PCQ |

## HighFirst

| Declaration | Axioms |
|---|---|
| [`Counting.mem_high`](ForbiddenGaps/HighFirst.lean#L18) | PCQ |
| [`Counting.high_card`](ForbiddenGaps/HighFirst.lean#L23) | PCQ |
| [`Counting.high_first`](ForbiddenGaps/HighFirst.lean#L28) | PCQ |
| [`Counting.layer_upper`](ForbiddenGaps/HighFirst.lean#L44) | PCQ |
| [`Counting.sorted_outside`](ForbiddenGaps/HighFirst.lean#L59) | PCQ |
| [`Counting.outside_lower`](ForbiddenGaps/HighFirst.lean#L83) | PCQ |
| [`Counting.outside_upper`](ForbiddenGaps/HighFirst.lean#L96) | PCQ |

## DensityBounds

| Declaration | Axioms |
|---|---|
| [`Counting.population_exists`](ForbiddenGaps/DensityBounds.lean#L22) | PCQ |
| [`Counting.Population.positive`](ForbiddenGaps/DensityBounds.lean#L28) | PCQ |
| [`Counting.Population.mass_le`](ForbiddenGaps/DensityBounds.lean#L32) | PCQ |
| [`Counting.density_bounds`](ForbiddenGaps/DensityBounds.lean#L39) | PCQ |

## DensityLimit

| Declaration | Axioms |
|---|---|
| [`Counting.choose_power`](ForbiddenGaps/DensityLimit.lean#L15) | PQ |
| [`Counting.density_from_mass`](ForbiddenGaps/DensityLimit.lean#L31) | PCQ |
| [`Counting.mass_from_density`](ForbiddenGaps/DensityLimit.lean#L65) | PCQ |
| [`Counting.mass_criterion`](ForbiddenGaps/DensityLimit.lean#L97) | PCQ |

## ReflectedRatio

| Declaration | Axioms |
|---|---|
| [`TwoLeft.step_span`](ForbiddenGaps/ReflectedRatio.lean#L20) | PCQ |
| [`TwoLeft.path_span`](ForbiddenGaps/ReflectedRatio.lean#L29) | PCQ |
| [`TwoLeft.shifted_stats`](ForbiddenGaps/ReflectedRatio.lean#L35) | PCQ |
| [`TwoLeft.shifted_lower`](ForbiddenGaps/ReflectedRatio.lean#L48) | PCQ |
| [`TwoLeft.shifted_ambient`](ForbiddenGaps/ReflectedRatio.lean#L66) | PCQ |
| [`TwoLeft.shifted_exact`](ForbiddenGaps/ReflectedRatio.lean#L86) | PCQ |

## Ratio

| Declaration | Axioms |
|---|---|
| [`Ratio.reflect_at`](ForbiddenGaps/Ratio.lean#L17) | P |
| [`Ratio.reflect_path`](ForbiddenGaps/Ratio.lean#L24) | – |
| [`Ratio.reflect_exact`](ForbiddenGaps/Ratio.lean#L31) | PQ |
| [`Ratio.in_main`](ForbiddenGaps/Ratio.lean#L36) | PCQ |
| [`Ratio.separated`](ForbiddenGaps/Ratio.lean#L44) | PCQ |
| [`Ratio.previous_bad`](ForbiddenGaps/Ratio.lean#L58) | PCQ |
| [`Ratio.bounded_ambient`](ForbiddenGaps/Ratio.lean#L71) | PCQ |
| [`Ratio.unbounded`](ForbiddenGaps/Ratio.lean#L90) | PCQ |

## FourScore

| Declaration | Axioms |
|---|---|
| [`Four.single`](ForbiddenGaps/FourScore.lean#L28) | PCQ |
| [`Four.score_bound`](ForbiddenGaps/FourScore.lean#L40) | PCQ |
| [`Four.score_state`](ForbiddenGaps/FourScore.lean#L46) | PCQ |
| [`Four.score_hub`](ForbiddenGaps/FourScore.lean#L51) | PCQ |
| [`Four.reflect_hub`](ForbiddenGaps/FourScore.lean#L55) | P |
| [`Four.reflect_after`](ForbiddenGaps/FourScore.lean#L59) | P |
| [`Four.reflect_state`](ForbiddenGaps/FourScore.lean#L63) | P |

## FourCross

| Declaration | Axioms |
|---|---|
| [`Four.empty_tail`](ForbiddenGaps/FourCross.lean#L15) | PCQ |
| [`Four.one_tail`](ForbiddenGaps/FourCross.lean#L24) | PCQ |
| [`Four.cross_left`](ForbiddenGaps/FourCross.lean#L44) | PCQ |
| [`Four.cross`](ForbiddenGaps/FourCross.lean#L60) | PCQ |
| [`Four.detour`](ForbiddenGaps/FourCross.lean#L71) | PCQ |
| [`Four.lower`](ForbiddenGaps/FourCross.lean#L87) | PCQ |

## FourLead

| Declaration | Axioms |
|---|---|
| [`Four.initial_good`](ForbiddenGaps/FourLead.lean#L12) | PCQ |
| [`Four.main`](ForbiddenGaps/FourLead.lean#L17) | PCQ |
| [`Four.translate_initial`](ForbiddenGaps/FourLead.lean#L21) | PCQ |
| [`Four.hub_good`](ForbiddenGaps/FourLead.lean#L40) | PCQ |
| [`Four.open_pair`](ForbiddenGaps/FourLead.lean#L44) | PCQ |
| [`Four.to_hub`](ForbiddenGaps/FourLead.lean#L63) | PCQ |

## FourTrail

| Declaration | Axioms |
|---|---|
| [`Four.shift_last`](ForbiddenGaps/FourTrail.lean#L12) | PCQ |
| [`Four.translate_final`](ForbiddenGaps/FourTrail.lean#L23) | PCQ |
| [`Four.upper`](ForbiddenGaps/FourTrail.lean#L44) | PCQ |
| [`Four.ambient`](ForbiddenGaps/FourTrail.lean#L56) | PCQ |

## FourDistance

| Declaration | Axioms |
|---|---|
| [`Four.content_state`](ForbiddenGaps/FourDistance.lean#L16) | PQ |
| [`Four.four_distances`](ForbiddenGaps/FourDistance.lean#L21) | PCQ |
| [`Four.gap_two`](ForbiddenGaps/FourDistance.lean#L33) | PCQ |

## Budgets

| Declaration | Axioms |
|---|---|
| [`Sweep.Route.path`](ForbiddenGaps/Budgets.lean#L22) | PQ |
| [`Sweep.Route.perm`](ForbiddenGaps/Budgets.lean#L38) | PQ |
| [`Sweep.Route.good`](ForbiddenGaps/Budgets.lean#L43) | PQ |
| [`Sweep.Route.symm`](ForbiddenGaps/Budgets.lean#L48) | PQ |
| [`Sweep.Route.mirror`](ForbiddenGaps/Budgets.lean#L57) | PQ |
| [`Sweep.from_slides`](ForbiddenGaps/Budgets.lean#L67) | PQ |

## SweepSlides

| Declaration | Axioms |
|---|---|
| [`Sweep.free_right`](ForbiddenGaps/SweepSlides.lean#L13) | PCQ |
| [`Sweep.free_left`](ForbiddenGaps/SweepSlides.lean#L23) | PCQ |
| [`Sweep.one`](ForbiddenGaps/SweepSlides.lean#L34) | P |
| [`Sweep.run`](ForbiddenGaps/SweepSlides.lean#L52) | P |
| [`Sweep.travel`](ForbiddenGaps/SweepSlides.lean#L72) | PCQ |

## SweepFlips

| Declaration | Axioms |
|---|---|
| [`Sweep.front`](ForbiddenGaps/SweepFlips.lean#L11) | PCQ |
| [`Sweep.order`](ForbiddenGaps/SweepFlips.lean#L26) | PCQ |
| [`Sweep.descend`](ForbiddenGaps/SweepFlips.lean#L42) | PCQ |

## Gather

| Declaration | Axioms |
|---|---|
| [`Sweep.collect_one`](ForbiddenGaps/Gather.lean#L14) | PCQ |
| [`Sweep.gather`](ForbiddenGaps/Gather.lean#L24) | PCQ |
| [`Sweep.gathered_counts`](ForbiddenGaps/Gather.lean#L46) | PCQ |

## SweepSteps

| Declaration | Axioms |
|---|---|
| [`Sweep.collect_left`](ForbiddenGaps/SweepSteps.lean#L16) | PCQ |
| [`Sweep.collect_right`](ForbiddenGaps/SweepSteps.lean#L49) | PCQ |
| [`Sweep.reflect_desc`](ForbiddenGaps/SweepSteps.lean#L60) | P |

## LeftSweep

| Declaration | Axioms |
|---|---|
| [`Sweep.flip_charge`](ForbiddenGaps/LeftSweep.lean#L15) | PQ |
| [`Sweep.sweep`](ForbiddenGaps/LeftSweep.lean#L22) | PCQ |

## PrepareSweep

| Declaration | Axioms |
|---|---|
| [`Sweep.prepare_left`](ForbiddenGaps/PrepareSweep.lean#L11) | PCQ |
| [`Sweep.prepare`](ForbiddenGaps/PrepareSweep.lean#L24) | PCQ |

## BothSweeps

| Declaration | Axioms |
|---|---|
| [`Sweep.desc_counts`](ForbiddenGaps/BothSweeps.lean#L16) | PCQ |
| [`Sweep.second`](ForbiddenGaps/BothSweeps.lean#L24) | PCQ |
| [`Sweep.both`](ForbiddenGaps/BothSweeps.lean#L39) | PCQ |

## PackCost

| Declaration | Axioms |
|---|---|
| [`Sweep.packing`](ForbiddenGaps/PackCost.lean#L14) | PCQ |
| [`Sweep.seed_route`](ForbiddenGaps/PackCost.lean#L28) | PCQ |
| [`Sweep.mixed_route`](ForbiddenGaps/PackCost.lean#L35) | PCQ |

## QuadraticPath

| Declaration | Axioms |
|---|---|
| [`Sweep.binary_path`](ForbiddenGaps/QuadraticPath.lean#L15) | PQ |
| [`Sweep.quadratic_path`](ForbiddenGaps/QuadraticPath.lean#L32) | PCQ |
| [`Sweep.cost`](ForbiddenGaps/QuadraticPath.lean#L51) | PCQ |

## QuadraticMetric

| Declaration | Axioms |
|---|---|
| [`Metrics.standard_bound`](ForbiddenGaps/QuadraticMetric.lean#L12) | PCQ |
| [`Metrics.pair_bound`](ForbiddenGaps/QuadraticMetric.lean#L19) | PCQ |
| [`Metrics.diameter_bounds`](ForbiddenGaps/QuadraticMetric.lean#L29) | PCQ |
| [`Metrics.length_upper`](ForbiddenGaps/QuadraticMetric.lean#L38) | PCQ |
| [`Metrics.quadratic_orders`](ForbiddenGaps/QuadraticMetric.lean#L53) | PCQ |

## Balanced

| Declaration | Axioms |
|---|---|
| [`Metrics.balanced`](ForbiddenGaps/Balanced.lean#L11) | PCQ |
| [`Metrics.maximum_diameter`](ForbiddenGaps/Balanced.lean#L27) | PCQ |

## StableLabels

| Declaration | Axioms |
|---|---|
| [`Passage.read_target`](ForbiddenGaps/StableLabels.lean#L26) | PQ |
| [`Passage.ordered_target`](ForbiddenGaps/StableLabels.lean#L33) | PCQ |
| [`Passage.stable_of_ordered`](ForbiddenGaps/StableLabels.lean#L37) | – |
| [`Passage.first_min`](ForbiddenGaps/StableLabels.lean#L44) | P |
| [`Passage.unique`](ForbiddenGaps/StableLabels.lean#L50) | P |
| [`Passage.stable_swap`](ForbiddenGaps/StableLabels.lean#L68) | P |
| [`Passage.map_split`](ForbiddenGaps/StableLabels.lean#L80) | P |
| [`Passage.lift_swap`](ForbiddenGaps/StableLabels.lean#L93) | P |

## LabelCost

| Declaration | Axioms |
|---|---|
| [`Passage.inv_zero`](ForbiddenGaps/LabelCost.lean#L25) | PCQ |
| [`Passage.inv_drop`](ForbiddenGaps/LabelCost.lean#L38) | PQ |
| [`Passage.inv_bound`](ForbiddenGaps/LabelCost.lean#L50) | PCQ |
| [`Passage.lift_path`](ForbiddenGaps/LabelCost.lean#L58) | PCQ |
| [`Passage.ambient_lower`](ForbiddenGaps/LabelCost.lean#L69) | PCQ |

## ActivePhase

| Declaration | Axioms |
|---|---|
| [`Passage.erase_o`](ForbiddenGaps/ActivePhase.lean#L15) | P |
| [`Passage.Phase.data`](ForbiddenGaps/ActivePhase.lean#L32) | PQ |
| [`Passage.saturate`](ForbiddenGaps/ActivePhase.lean#L42) | PCQ |

## PhaseGuard

| Declaration | Axioms |
|---|---|
| [`Passage.Quiet.tail`](ForbiddenGaps/PhaseGuard.lean#L32) | – |
| [`Passage.Later.extend`](ForbiddenGaps/PhaseGuard.lean#L36) | P |
| [`Passage.guard_of_quiet`](ForbiddenGaps/PhaseGuard.lean#L44) | PQ |
| [`Passage.Later.perm`](ForbiddenGaps/PhaseGuard.lean#L68) | P |
| [`Passage.guard_swap`](ForbiddenGaps/PhaseGuard.lean#L72) | P |
| [`Passage.Phase.guard`](ForbiddenGaps/PhaseGuard.lean#L92) | P |

## PhaseReverse

| Declaration | Axioms |
|---|---|
| [`Passage.rev_within`](ForbiddenGaps/PhaseReverse.lean#L12) | PQ |
| [`Passage.reverse_pair`](ForbiddenGaps/PhaseReverse.lean#L19) | P |
| [`Passage.rev_quiet`](ForbiddenGaps/PhaseReverse.lean#L23) | P |
| [`Passage.Phase.back`](ForbiddenGaps/PhaseReverse.lean#L30) | P |

## PassiveOrder

| Declaration | Axioms |
|---|---|
| [`Passage.extend_vacancies`](ForbiddenGaps/PassiveOrder.lean#L15) | PQ |
| [`Passage.passive_forward`](ForbiddenGaps/PassiveOrder.lean#L29) | PQ |
| [`Passage.merge_passive`](ForbiddenGaps/PassiveOrder.lean#L58) | PQ |
| [`Passage.passive`](ForbiddenGaps/PassiveOrder.lean#L75) | PQ |

## ThirdPhase

| Declaration | Axioms |
|---|---|
| [`Passage.Phase.fixed`](ForbiddenGaps/ThirdPhase.lean#L13) | P |
| [`Passage.Phase.projection`](ForbiddenGaps/ThirdPhase.lean#L22) | P |
| [`Passage.Moving.swap`](ForbiddenGaps/ThirdPhase.lean#L34) | – |
| [`Passage.Phase.path`](ForbiddenGaps/ThirdPhase.lean#L39) | P |
| [`Passage.passive_sorted`](ForbiddenGaps/ThirdPhase.lean#L46) | P |
| [`Passage.final_order`](ForbiddenGaps/ThirdPhase.lean#L54) | PQ |
| [`Passage.ordered_eq`](ForbiddenGaps/ThirdPhase.lean#L80) | PQ |

## StableSort

| Declaration | Axioms |
|---|---|
| [`Passage.three_phases`](ForbiddenGaps/StableSort.lean#L13) | PCQ |
| [`Passage.swaps_of_perm`](ForbiddenGaps/StableSort.lean#L31) | P |
| [`Passage.labeling`](ForbiddenGaps/StableSort.lean#L44) | PCQ |

## AmbientMetric

| Declaration | Axioms |
|---|---|
| [`Passage.shortest`](ForbiddenGaps/AmbientMetric.lean#L15) | PCQ |
| [`Passage.symmetric`](ForbiddenGaps/AmbientMetric.lean#L20) | PCQ |
| [`Passage.triangle`](ForbiddenGaps/AmbientMetric.lean#L27) | PCQ |
| [`Passage.Phase.perm`](ForbiddenGaps/AmbientMetric.lean#L32) | PQ |
| [`Passage.Phase.upper`](ForbiddenGaps/AmbientMetric.lean#L36) | PCQ |
| [`Passage.exact_inversions`](ForbiddenGaps/AmbientMetric.lean#L43) | PCQ |
| [`Passage.stable_distance`](ForbiddenGaps/AmbientMetric.lean#L52) | PCQ |

## Factorization

| Declaration | Axioms |
|---|---|
| [`Passage.Moving.fixed`](ForbiddenGaps/Factorization.lean#L18) | P |
| [`Passage.pass_invariants`](ForbiddenGaps/Factorization.lean#L23) | P |
| [`Passage.factor_labels`](ForbiddenGaps/Factorization.lean#L37) | PCQ |
| [`Passage.factor_routes`](ForbiddenGaps/Factorization.lean#L54) | PCQ |
| [`Passage.unrestricted_factorization`](ForbiddenGaps/Factorization.lean#L61) | PCQ |

## PairProjection

| Declaration | Axioms |
|---|---|
| [`Passage.inv_cons`](ForbiddenGaps/PairProjection.lean#L25) | P |
| [`Passage.part_sum`](ForbiddenGaps/PairProjection.lean#L30) | PQ |
| [`Passage.partition`](ForbiddenGaps/PairProjection.lean#L45) | PQ |
| [`Passage.projected`](ForbiddenGaps/PairProjection.lean#L55) | PCQ |
| [`Passage.split_distance`](ForbiddenGaps/PairProjection.lean#L66) | PCQ |

## BinaryCode

| Declaration | Axioms |
|---|---|
| [`Passage.decode_code`](ForbiddenGaps/BinaryCode.lean#L30) | P |
| [`Passage.code_decode`](ForbiddenGaps/BinaryCode.lean#L35) | P |
| [`Passage.map_path`](ForbiddenGaps/BinaryCode.lean#L40) | P |
| [`Passage.image_distance`](ForbiddenGaps/BinaryCode.lean#L52) | PCQ |
| [`Passage.image_counts`](ForbiddenGaps/BinaryCode.lean#L63) | P |

## MarkCoordinates

| Declaration | Axioms |
|---|---|
| [`Passage.before_L`](ForbiddenGaps/MarkCoordinates.lean#L21) | PCQ |
| [`Passage.read_coord`](ForbiddenGaps/MarkCoordinates.lean#L32) | PCQ |
| [`Passage.profile_exact`](ForbiddenGaps/MarkCoordinates.lean#L42) | PCQ |
| [`Passage.binary_sum`](ForbiddenGaps/MarkCoordinates.lean#L59) | PCQ |

## MarkedDistance

| Declaration | Axioms |
|---|---|
| [`Passage.height_roles`](ForbiddenGaps/MarkedDistance.lean#L11) | P |
| [`Passage.column_roles`](ForbiddenGaps/MarkedDistance.lean#L15) | P |
| [`Passage.row_roles`](ForbiddenGaps/MarkedDistance.lean#L19) | P |
| [`Passage.mark_at`](ForbiddenGaps/MarkedDistance.lean#L29) | PCQ |
| [`Passage.height_at`](ForbiddenGaps/MarkedDistance.lean#L33) | PCQ |
| [`Passage.skeleton_distance`](ForbiddenGaps/MarkedDistance.lean#L37) | PCQ |
| [`Passage.marked_distance`](ForbiddenGaps/MarkedDistance.lean#L44) | PCQ |

## ProjectedLength

| Declaration | Axioms |
|---|---|
| [`Passage.binary_triangle`](ForbiddenGaps/ProjectedLength.lean#L14) | PCQ |
| [`Passage.skeleton_add`](ForbiddenGaps/ProjectedLength.lean#L20) | PCQ |
| [`Passage.Factor.skeleton_sum`](ForbiddenGaps/ProjectedLength.lean#L31) | PCQ |

## BinaryAmbient

| Declaration | Axioms |
|---|---|
| [`Metrics.binary_good`](ForbiddenGaps/BinaryAmbient.lean#L12) | PQ |
| [`Metrics.binary_lift`](ForbiddenGaps/BinaryAmbient.lean#L22) | PQ |
| [`Metrics.binary_isometry`](ForbiddenGaps/BinaryAmbient.lean#L32) | PCQ |

## ScanMark

| Declaration | Axioms |
|---|---|
| [`Scan.append_o`](ForbiddenGaps/ScanMark.lean#L21) | PCQ |
| [`Scan.Mark.good`](ForbiddenGaps/ScanMark.lean#L25) | PCQ |
| [`Scan.free_cut`](ForbiddenGaps/ScanMark.lean#L32) | P |
| [`Scan.Mark.transfer`](ForbiddenGaps/ScanMark.lean#L40) | P |
| [`Scan.Mark.finish`](ForbiddenGaps/ScanMark.lean#L46) | P |

## ScanMove

| Declaration | Axioms |
|---|---|
| [`Scan.shift_contact`](ForbiddenGaps/ScanMove.lean#L12) | PCQ |
| [`Scan.shift_R`](ForbiddenGaps/ScanMove.lean#L29) | PCQ |
| [`Scan.advance`](ForbiddenGaps/ScanMove.lean#L37) | PCQ |

## ScanSuffix

| Declaration | Axioms |
|---|---|
| [`Scan.over_L`](ForbiddenGaps/ScanSuffix.lean#L11) | PCQ |
| [`Scan.suffix`](ForbiddenGaps/ScanSuffix.lean#L18) | PCQ |
| [`Scan.from_contact`](ForbiddenGaps/ScanSuffix.lean#L46) | PCQ |

## TwoScans

| Declaration | Axioms |
|---|---|
| [`Scan.zero`](ForbiddenGaps/TwoScans.lean#L19) | P |
| [`Scan.packed_iff`](ForbiddenGaps/TwoScans.lean#L22) | PCQ |
| [`Scan.packed_low`](ForbiddenGaps/TwoScans.lean#L33) | PCQ |
| [`Scan.reflect_contact`](ForbiddenGaps/TwoScans.lean#L40) | P |
| [`Scan.scan_back`](ForbiddenGaps/TwoScans.lean#L46) | PCQ |
| [`Scan.clean_contact`](ForbiddenGaps/TwoScans.lean#L63) | PCQ |
| [`Scan.packed_access`](ForbiddenGaps/TwoScans.lean#L75) | PCQ |

## LowAccess

| Declaration | Axioms |
|---|---|
| [`Metrics.low_access`](ForbiddenGaps/LowAccess.lean#L16) | PCQ |
| [`Metrics.low_edge`](ForbiddenGaps/LowAccess.lean#L27) | PCQ |
| [`Metrics.via_low`](ForbiddenGaps/LowAccess.lean#L31) | PCQ |
| [`Metrics.low_upper`](ForbiddenGaps/LowAccess.lean#L41) | PCQ |

## GapOneOrders

| Declaration | Axioms |
|---|---|
| [`Metrics.diameter_gap_one`](ForbiddenGaps/GapOneOrders.lean#L13) | PCQ |
| [`Metrics.excess_gap_one`](ForbiddenGaps/GapOneOrders.lean#L26) | PCQ |
| [`Metrics.linear_diameter`](ForbiddenGaps/GapOneOrders.lean#L35) | PCQ |
| [`Metrics.two_diameter`](ForbiddenGaps/GapOneOrders.lean#L43) | PCQ |

## CleanBond

| Declaration | Axioms |
|---|---|
| [`Cleaning.bond`](ForbiddenGaps/CleanBond.lean#L13) | PCQ |
| [`Cleaning.shrink`](ForbiddenGaps/CleanBond.lean#L20) | PCQ |
| [`Cleaning.clear_gap`](ForbiddenGaps/CleanBond.lean#L31) | PCQ |
| [`Cleaning.keep_head`](ForbiddenGaps/CleanBond.lean#L52) | PCQ |

## CleanRight

| Declaration | Axioms |
|---|---|
| [`Cleaning.keep_bond`](ForbiddenGaps/CleanRight.lean#L13) | PCQ |
| [`Cleaning.clean_R`](ForbiddenGaps/CleanRight.lean#L32) | PCQ |
| [`Cleaning.erase_mirror`](ForbiddenGaps/CleanRight.lean#L48) | P |
| [`Cleaning.Right.ambient`](ForbiddenGaps/CleanRight.lean#L57) | PCQ |

## PackedMiddle

| Declaration | Axioms |
|---|---|
| [`Cleaning.Right.checkpoint`](ForbiddenGaps/PackedMiddle.lean#L24) | PCQ |
| [`Cleaning.clean_L`](ForbiddenGaps/PackedMiddle.lean#L28) | PCQ |
| [`Cleaning.packed_match`](ForbiddenGaps/PackedMiddle.lean#L40) | PCQ |
| [`Cleaning.middle_exact`](ForbiddenGaps/PackedMiddle.lean#L54) | PCQ |

## CleanFactor

| Declaration | Axioms |
|---|---|
| [`Cleaning.extra_cost`](ForbiddenGaps/CleanFactor.lean#L16) | PCQ |
| [`Cleaning.cleaned_factorization`](ForbiddenGaps/CleanFactor.lean#L37) | PCQ |

## PackedReduction

| Declaration | Axioms |
|---|---|
| [`Metrics.star_interval`](ForbiddenGaps/PackedReduction.lean#L14) | PQ |
| [`Metrics.star_good`](ForbiddenGaps/PackedReduction.lean#L20) | PQ |
| [`Metrics.reduce_to_packed`](ForbiddenGaps/PackedReduction.lean#L30) | PCQ |
| [`Metrics.excess_reduction`](ForbiddenGaps/PackedReduction.lean#L59) | PCQ |

## ExactCounts

| Declaration | Axioms |
|---|---|
| [`Sweep.Counted.steps`](ForbiddenGaps/ExactCounts.lean#L19) | P |
| [`Sweep.flip_projects`](ForbiddenGaps/ExactCounts.lean#L27) | P |
| [`Sweep.Counted.project`](ForbiddenGaps/ExactCounts.lean#L35) | P |
| [`Sweep.Counted.lower`](ForbiddenGaps/ExactCounts.lean#L44) | PCQ |
| [`Sweep.Route.realize`](ForbiddenGaps/ExactCounts.lean#L49) | – |
| [`Sweep.Route.tight`](ForbiddenGaps/ExactCounts.lean#L64) | PCQ |
| [`Sweep.Route.relax`](ForbiddenGaps/ExactCounts.lean#L70) | – |

## MirrorCost

| Declaration | Axioms |
|---|---|
| [`Passage.swap_reflect`](ForbiddenGaps/MirrorCost.lean#L11) | P |
| [`Passage.reflect_perm`](ForbiddenGaps/MirrorCost.lean#L17) | PQ |
| [`Passage.reflect_distance`](ForbiddenGaps/MirrorCost.lean#L22) | PCQ |
| [`Passage.reflect_flips`](ForbiddenGaps/MirrorCost.lean#L30) | PCQ |
| [`Passage.mirror_L`](ForbiddenGaps/MirrorCost.lean#L37) | PQ |
| [`Passage.skeleton_le`](ForbiddenGaps/MirrorCost.lean#L41) | PCQ |

## BatchInterface

| Declaration | Axioms |
|---|---|
| [`Cleaning.right_leg`](ForbiddenGaps/BatchInterface.lean#L23) | PCQ |
| [`Cleaning.mirror_checkpoint`](ForbiddenGaps/BatchInterface.lean#L33) | PCQ |
| [`Cleaning.left_leg`](ForbiddenGaps/BatchInterface.lean#L43) | PCQ |

## BatchJoin

| Declaration | Axioms |
|---|---|
| [`Cleaning.middle_cost`](ForbiddenGaps/BatchJoin.lean#L15) | PCQ |
| [`Cleaning.band_route`](ForbiddenGaps/BatchJoin.lean#L27) | PCQ |
| [`Cleaning.low_counts`](ForbiddenGaps/BatchJoin.lean#L51) | PCQ |
| [`Cleaning.star_counts`](ForbiddenGaps/BatchJoin.lean#L60) | PCQ |

## BatchBound

| Declaration | Axioms |
|---|---|
| [`Cleaning.star_cost`](ForbiddenGaps/BatchBound.lean#L14) | PCQ |
| [`Cleaning.main_cost`](ForbiddenGaps/BatchBound.lean#L24) | PCQ |
| [`Cleaning.pair_bound`](ForbiddenGaps/BatchBound.lean#L41) | PCQ |

## CanonicalClean

| Declaration | Axioms |
|---|---|
| [`Batch.tuck_R`](ForbiddenGaps/CanonicalClean.lean#L16) | P |
| [`Batch.first_clean`](ForbiddenGaps/CanonicalClean.lean#L38) | P |
| [`Batch.clean_pad`](ForbiddenGaps/CanonicalClean.lean#L44) | P |
| [`Batch.clean_bond`](ForbiddenGaps/CanonicalClean.lean#L50) | P |
| [`Batch.clean_free`](ForbiddenGaps/CanonicalClean.lean#L55) | P |
| [`Batch.right`](ForbiddenGaps/CanonicalClean.lean#L64) | PCQ |
| [`Batch.good`](ForbiddenGaps/CanonicalClean.lean#L82) | PCQ |

## CleanCuts

| Declaration | Axioms |
|---|---|
| [`Batch.tuck_append`](ForbiddenGaps/CleanCuts.lean#L13) | P |
| [`Batch.clean_joint`](ForbiddenGaps/CleanCuts.lean#L31) | PQ |
| [`Batch.clean_L_cut`](ForbiddenGaps/CleanCuts.lean#L48) | PQ |
| [`Batch.clean_run`](ForbiddenGaps/CleanCuts.lean#L53) | – |
| [`Batch.clean_end`](ForbiddenGaps/CleanCuts.lean#L63) | PQ |
| [`Batch.trail_end`](ForbiddenGaps/CleanCuts.lean#L73) | P |

## BatchVacancy

| Declaration | Axioms |
|---|---|
| [`Batch.absorbed`](ForbiddenGaps/BatchVacancy.lean#L13) | PQ |
| [`Batch.vacancy_step`](ForbiddenGaps/BatchVacancy.lean#L24) | PCQ |
| [`Batch.vacancy_run`](ForbiddenGaps/BatchVacancy.lean#L34) | PCQ |

## BatchContact

| Declaration | Axioms |
|---|---|
| [`Batch.park_left`](ForbiddenGaps/BatchContact.lean#L13) | PCQ |
| [`Batch.unpark_right`](ForbiddenGaps/BatchContact.lean#L30) | PCQ |
| [`Batch.run_last`](ForbiddenGaps/BatchContact.lean#L52) | P |

## BatchParking

| Declaration | Axioms |
|---|---|
| [`Batch.run_clean`](ForbiddenGaps/BatchParking.lean#L13) | PQ |
| [`Batch.left_wait`](ForbiddenGaps/BatchParking.lean#L23) | PCQ |

## BatchFlip

| Declaration | Axioms |
|---|---|
| [`Batch.clean_after`](ForbiddenGaps/BatchFlip.lean#L14) | PQ |
| [`Batch.particle_run`](ForbiddenGaps/BatchFlip.lean#L26) | PCQ |

## BatchCoordinates

| Declaration | Axioms |
|---|---|
| [`Batch.occurrence`](ForbiddenGaps/BatchCoordinates.lean#L13) | PCQ |
| [`Batch.coord_before`](ForbiddenGaps/BatchCoordinates.lean#L28) | PCQ |
| [`Batch.coord_after`](ForbiddenGaps/BatchCoordinates.lean#L34) | PCQ |
| [`Batch.split_cost`](ForbiddenGaps/BatchCoordinates.lean#L41) | PCQ |
| [`Batch.total_symm`](ForbiddenGaps/BatchCoordinates.lean#L58) | PCQ |

## BatchPrice

| Declaration | Axioms |
|---|---|
| [`Batch.run_count`](ForbiddenGaps/BatchPrice.lean#L16) | PQ |
| [`Batch.head_cost`](ForbiddenGaps/BatchPrice.lean#L21) | PCQ |
| [`Batch.peel`](ForbiddenGaps/BatchPrice.lean#L42) | PCQ |

## BatchCharge

| Declaration | Axioms |
|---|---|
| [`Batch.strip_run`](ForbiddenGaps/BatchCharge.lean#L14) | PCQ |
| [`Batch.strip_head`](ForbiddenGaps/BatchCharge.lean#L23) | PCQ |
| [`Batch.keep_count`](ForbiddenGaps/BatchCharge.lean#L29) | P |
| [`Batch.passive_count`](ForbiddenGaps/BatchCharge.lean#L40) | P |
| [`Batch.lead_strip`](ForbiddenGaps/BatchCharge.lean#L44) | PCQ |
| [`Batch.trail_run`](ForbiddenGaps/BatchCharge.lean#L59) | P |
| [`Batch.pay_vacancy`](ForbiddenGaps/BatchCharge.lean#L69) | PQ |
| [`Batch.pay_particle`](ForbiddenGaps/BatchCharge.lean#L81) | PCQ |

## BatchStep

| Declaration | Axioms |
|---|---|
| [`Batch.Can.back`](ForbiddenGaps/BatchStep.lean#L18) | PCQ |
| [`Batch.step_o`](ForbiddenGaps/BatchStep.lean#L26) | PCQ |
| [`Batch.step_L`](ForbiddenGaps/BatchStep.lean#L43) | PCQ |
| [`Batch.step`](ForbiddenGaps/BatchStep.lean#L59) | PCQ |

## BatchSchedule

| Declaration | Axioms |
|---|---|
| [`Batch.all_right`](ForbiddenGaps/BatchSchedule.lean#L12) | PCQ |
| [`Batch.expose`](ForbiddenGaps/BatchSchedule.lean#L24) | P |
| [`Batch.excess_supply`](ForbiddenGaps/BatchSchedule.lean#L40) | PQ |
| [`Batch.schedule`](ForbiddenGaps/BatchSchedule.lean#L48) | PCQ |

## BatchTheorem

| Declaration | Axioms |
|---|---|
| [`Batch.route_R`](ForbiddenGaps/BatchTheorem.lean#L15) | PCQ |
| [`Batch.route_L`](ForbiddenGaps/BatchTheorem.lean#L35) | PCQ |
| [`Batch.batch_counts`](ForbiddenGaps/BatchTheorem.lean#L46) | PCQ |
| [`Batch.right_batch`](ForbiddenGaps/BatchTheorem.lean#L69) | PCQ |

## BatchLegs

| Declaration | Axioms |
|---|---|
| [`Batch.begin_R`](ForbiddenGaps/BatchLegs.lean#L17) | PCQ |
| [`Batch.left`](ForbiddenGaps/BatchLegs.lean#L25) | PCQ |
| [`Batch.end_L`](ForbiddenGaps/BatchLegs.lean#L29) | PCQ |

## BandTwelve

| Declaration | Axioms |
|---|---|
| [`Batch.band_route`](ForbiddenGaps/BandTwelve.lean#L13) | PCQ |
| [`Batch.low_counts`](ForbiddenGaps/BandTwelve.lean#L38) | PCQ |
| [`Batch.star_counts`](ForbiddenGaps/BandTwelve.lean#L47) | PCQ |

## GapOneBound

| Declaration | Axioms |
|---|---|
| [`Batch.star_cost`](ForbiddenGaps/GapOneBound.lean#L12) | PCQ |
| [`Batch.main_cost`](ForbiddenGaps/GapOneBound.lean#L21) | PCQ |
| [`Batch.pair_bound`](ForbiddenGaps/GapOneBound.lean#L37) | PCQ |

## LinearGapOne

| Declaration | Axioms |
|---|---|
| [`Batch.low_twenty`](ForbiddenGaps/LinearGapOne.lean#L17) | PCQ |
| [`Batch.proposition_4_2`](ForbiddenGaps/LinearGapOne.lean#L25) | PCQ |
| [`Batch.interval_pair`](ForbiddenGaps/LinearGapOne.lean#L39) | PCQ |
| [`Batch.initial_orders`](ForbiddenGaps/LinearGapOne.lean#L55) | PCQ |
| [`Batch.multiple_orders`](ForbiddenGaps/LinearGapOne.lean#L66) | PCQ |

## FrontCost

| Declaration | Axioms |
|---|---|
| [`Collar.left_roles`](ForbiddenGaps/FrontCost.lean#L14) | P |
| [`Collar.right_roles`](ForbiddenGaps/FrontCost.lean#L18) | P |
| [`Collar.coordinate_le`](ForbiddenGaps/FrontCost.lean#L29) | PCQ |
| [`Collar.initial_le`](ForbiddenGaps/FrontCost.lean#L36) | PCQ |
| [`Collar.front_le`](ForbiddenGaps/FrontCost.lean#L48) | PCQ |
| [`Collar.drop_first`](ForbiddenGaps/FrontCost.lean#L55) | PCQ |
| [`Collar.front_triangle`](ForbiddenGaps/FrontCost.lean#L79) | PCQ |
| [`Collar.first_cross`](ForbiddenGaps/FrontCost.lean#L93) | PCQ |
| [`Collar.leading_charge`](ForbiddenGaps/FrontCost.lean#L109) | PCQ |

## EndTrace

| Declaration | Axioms |
|---|---|
| [`Collar.Trace.steps`](ForbiddenGaps/EndTrace.lean#L19) | P |
| [`Collar.record`](ForbiddenGaps/EndTrace.lean#L26) | – |
| [`Collar.Trace.perm`](ForbiddenGaps/EndTrace.lean#L35) | – |
| [`Collar.Trace.symm`](ForbiddenGaps/EndTrace.lean#L42) | PQ |
| [`Collar.mirror_gaps`](ForbiddenGaps/EndTrace.lean#L52) | P |
| [`Collar.Trace.mirror`](ForbiddenGaps/EndTrace.lean#L60) | PQ |
| [`Collar.Trace.charge`](ForbiddenGaps/EndTrace.lean#L71) | PCQ |
| [`Collar.Trace.variation`](ForbiddenGaps/EndTrace.lean#L86) | PCQ |

## CollarLeft

| Declaration | Axioms |
|---|---|
| [`Collar.first_guard`](ForbiddenGaps/CollarLeft.lean#L28) | P |
| [`Collar.guard_eq`](ForbiddenGaps/CollarLeft.lean#L34) | PQ |
| [`Collar.guard_append`](ForbiddenGaps/CollarLeft.lean#L44) | P |
| [`Collar.initial_pad`](ForbiddenGaps/CollarLeft.lean#L51) | P |
| [`Collar.guard_good`](ForbiddenGaps/CollarLeft.lean#L58) | PCQ |
| [`Collar.arm_good`](ForbiddenGaps/CollarLeft.lean#L75) | PCQ |
| [`Collar.arm_trail`](ForbiddenGaps/CollarLeft.lean#L86) | PQ |
| [`Collar.prepend_swap`](ForbiddenGaps/CollarLeft.lean#L106) | P |
| [`Collar.particle`](ForbiddenGaps/CollarLeft.lean#L113) | PQ |
| [`Collar.single`](ForbiddenGaps/CollarLeft.lean#L121) | PCQ |

## CollarStep

| Declaration | Axioms |
|---|---|
| [`Collar.double`](ForbiddenGaps/CollarStep.lean#L15) | PCQ |
| [`Collar.guarded_edge`](ForbiddenGaps/CollarStep.lean#L56) | PCQ |
| [`Collar.lift_edge`](ForbiddenGaps/CollarStep.lean#L98) | PCQ |

## ProtectedEnds

| Declaration | Axioms |
|---|---|
| [`Collar.Trace.extend`](ForbiddenGaps/ProtectedEnds.lean#L14) | PCQ |
| [`Collar.right_fit`](ForbiddenGaps/ProtectedEnds.lean#L32) | PQ |
| [`Collar.frame_good`](ForbiddenGaps/ProtectedEnds.lean#L42) | PCQ |
| [`Collar.Trace.frame_steps`](ForbiddenGaps/ProtectedEnds.lean#L48) | PCQ |
| [`Collar.protected_ends`](ForbiddenGaps/ProtectedEnds.lean#L59) | PCQ |
| [`Collar.lemma_4_3`](ForbiddenGaps/ProtectedEnds.lean#L74) | PCQ |

## PileCharge

| Declaration | Axioms |
|---|---|
| [`Pile.offset`](ForbiddenGaps/PileCharge.lean#L20) | P |
| [`Pile.slide_effect`](ForbiddenGaps/PileCharge.lean#L33) | PQ |
| [`Pile.flip_effect`](ForbiddenGaps/PileCharge.lean#L40) | PQ |
| [`Pile.lower`](ForbiddenGaps/PileCharge.lean#L48) | PQ |
| [`Pile.packed_work`](ForbiddenGaps/PileCharge.lean#L56) | PQ |
| [`Pile.pad_work`](ForbiddenGaps/PileCharge.lean#L66) | – |
| [`Pile.work_change`](ForbiddenGaps/PileCharge.lean#L74) | PQ |
| [`Pile.exact_slides`](ForbiddenGaps/PileCharge.lean#L88) | PQ |

## PileBlock

| Declaration | Axioms |
|---|---|
| [`Pile.Left.add`](ForbiddenGaps/PileBlock.lean#L21) | PCQ |
| [`Pile.Right.add`](ForbiddenGaps/PileBlock.lean#L27) | PCQ |
| [`Pile.good`](ForbiddenGaps/PileBlock.lean#L33) | PCQ |
| [`Pile.Left.seal`](ForbiddenGaps/PileBlock.lean#L38) | PCQ |
| [`Pile.Right.seal`](ForbiddenGaps/PileBlock.lean#L45) | PCQ |
| [`Pile.Left.pad`](ForbiddenGaps/PileBlock.lean#L51) | PCQ |
| [`Pile.Right.pad`](ForbiddenGaps/PileBlock.lean#L57) | PCQ |
| [`Pile.mixed`](ForbiddenGaps/PileBlock.lean#L65) | PCQ |

## PilePath

| Declaration | Axioms |
|---|---|
| [`Pile.split`](ForbiddenGaps/PilePath.lean#L14) | P |
| [`Pile.block_route`](ForbiddenGaps/PilePath.lean#L38) | PCQ |
| [`Pile.route`](ForbiddenGaps/PilePath.lean#L51) | PCQ |
| [`Pile.lemma_A_6`](ForbiddenGaps/PilePath.lean#L84) | PCQ |

## PileGather

| Declaration | Axioms |
|---|---|
| [`Few.gather_end`](ForbiddenGaps/PileGather.lean#L18) | PCQ |
| [`Few.split_core`](ForbiddenGaps/PileGather.lean#L50) | P |
| [`Few.clear`](ForbiddenGaps/PileGather.lean#L65) | PCQ |

## PileSweep

| Declaration | Axioms |
|---|---|
| [`Few.evacuate`](ForbiddenGaps/PileSweep.lean#L16) | PCQ |
| [`Few.sweep`](ForbiddenGaps/PileSweep.lean#L35) | PCQ |

## PileAccess

| Declaration | Axioms |
|---|---|
| [`Few.Core.reflect`](ForbiddenGaps/PileAccess.lean#L16) | PCQ |
| [`Few.bounded`](ForbiddenGaps/PileAccess.lean#L25) | PCQ |
| [`Few.both`](ForbiddenGaps/PileAccess.lean#L43) | PCQ |
| [`Few.from_contact`](ForbiddenGaps/PileAccess.lean#L67) | PCQ |
| [`Few.access`](ForbiddenGaps/PileAccess.lean#L101) | PCQ |

## FewVacancies

| Declaration | Axioms |
|---|---|
| [`Few.trailing`](ForbiddenGaps/FewVacancies.lean#L16) | P |
| [`Few.sort`](ForbiddenGaps/FewVacancies.lean#L24) | PCQ |
| [`Few.flip_bound`](ForbiddenGaps/FewVacancies.lean#L35) | PCQ |
| [`Few.bridge`](ForbiddenGaps/FewVacancies.lean#L41) | PCQ |
| [`Few.mixed_bound`](ForbiddenGaps/FewVacancies.lean#L62) | PCQ |
| [`Few.few_vacancies`](ForbiddenGaps/FewVacancies.lean#L79) | PCQ |
| [`Few.bounded_vacancies`](ForbiddenGaps/FewVacancies.lean#L102) | PCQ |

## CommonEnds

| Declaration | Axioms |
|---|---|
| [`Stocks.shift`](ForbiddenGaps/CommonEnds.lean#L17) | PCQ |
| [`Stocks.same`](ForbiddenGaps/CommonEnds.lean#L23) | PCQ |
| [`Stocks.prefix_binary`](ForbiddenGaps/CommonEnds.lean#L30) | PCQ |
| [`Stocks.prepend`](ForbiddenGaps/CommonEnds.lean#L50) | PCQ |
| [`Stocks.append`](ForbiddenGaps/CommonEnds.lean#L56) | PCQ |
| [`Stocks.isometry`](ForbiddenGaps/CommonEnds.lean#L63) | PCQ |
| [`Stocks.cancel`](ForbiddenGaps/CommonEnds.lean#L68) | PCQ |

## StockWords

| Declaration | Axioms |
|---|---|
| [`Stocks.reflect`](ForbiddenGaps/StockWords.lean#L30) | PQ |
| [`Stocks.inventory`](ForbiddenGaps/StockWords.lean#L34) | PCQ |
| [`Stocks.counts`](ForbiddenGaps/StockWords.lean#L41) | PCQ |
| [`Stocks.reserve`](ForbiddenGaps/StockWords.lean#L51) | PCQ |
| [`Stocks.packet`](ForbiddenGaps/StockWords.lean#L59) | PCQ |
| [`Stocks.left`](ForbiddenGaps/StockWords.lean#L68) | PCQ |
| [`Stocks.right`](ForbiddenGaps/StockWords.lean#L78) | PCQ |
| [`Stocks.legal`](ForbiddenGaps/StockWords.lean#L87) | PCQ |

## StockLegs

| Declaration | Axioms |
|---|---|
| [`Stocks.Budget.join`](ForbiddenGaps/StockLegs.lean#L19) | P |
| [`Stocks.Budget.symm`](ForbiddenGaps/StockLegs.lean#L26) | P |
| [`Stocks.Budget.mirror`](ForbiddenGaps/StockLegs.lean#L31) | PQ |
| [`Stocks.Budget.perm`](ForbiddenGaps/StockLegs.lean#L37) | – |
| [`Stocks.Budget.good`](ForbiddenGaps/StockLegs.lean#L43) | – |
| [`Stocks.Budget.lower`](ForbiddenGaps/StockLegs.lean#L48) | PCQ |
| [`Stocks.Budget.bound`](ForbiddenGaps/StockLegs.lean#L54) | PCQ |
| [`Stocks.left_leg`](ForbiddenGaps/StockLegs.lean#L68) | PCQ |
| [`Stocks.size`](ForbiddenGaps/StockLegs.lean#L82) | P |
| [`Stocks.middle`](ForbiddenGaps/StockLegs.lean#L86) | PCQ |
| [`Stocks.three_legs`](ForbiddenGaps/StockLegs.lean#L93) | PCQ |

## StockReduction

| Declaration | Axioms |
|---|---|
| [`Stocks.middle_distance`](ForbiddenGaps/StockReduction.lean#L32) | PCQ |
| [`Stocks.supplied`](ForbiddenGaps/StockReduction.lean#L47) | PCQ |
| [`Stocks.reduction`](ForbiddenGaps/StockReduction.lean#L74) | PCQ |
| [`Stocks.uniform_reduction`](ForbiddenGaps/StockReduction.lean#L92) | PCQ |

## ParkingPaths

| Declaration | Axioms |
|---|---|
| [`Park.cost`](ForbiddenGaps/ParkingPaths.lean#L20) | PQ |
| [`Park.edge`](ForbiddenGaps/ParkingPaths.lean#L23) | – |
| [`Park.swap_suffix`](ForbiddenGaps/ParkingPaths.lean#L27) | P |
| [`Park.extend_right`](ForbiddenGaps/ParkingPaths.lean#L32) | PCQ |
| [`Park.extend_left`](ForbiddenGaps/ParkingPaths.lean#L41) | PCQ |
| [`Park.left_good`](ForbiddenGaps/ParkingPaths.lean#L50) | P |
| [`Park.after_L`](ForbiddenGaps/ParkingPaths.lean#L53) | P |
| [`Park.empty_right`](ForbiddenGaps/ParkingPaths.lean#L56) | PCQ |
| [`Park.parked`](ForbiddenGaps/ParkingPaths.lean#L59) | P |
| [`Stocks.Budget.weaken`](ForbiddenGaps/ParkingPaths.lean#L72) | – |
| [`Stocks.Budget.stay`](ForbiddenGaps/ParkingPaths.lean#L77) | – |
| [`Stocks.Budget.right`](ForbiddenGaps/ParkingPaths.lean#L80) | PCQ |
| [`Stocks.Budget.left`](ForbiddenGaps/ParkingPaths.lean#L86) | PCQ |
| [`Stocks.Budget.keep`](ForbiddenGaps/ParkingPaths.lean#L92) | PCQ |

## ParkingWindow

| Declaration | Axioms |
|---|---|
| [`Park.mirror_main`](ForbiddenGaps/ParkingWindow.lean#L17) | PCQ |
| [`Park.tail_main`](ForbiddenGaps/ParkingWindow.lean#L28) | PCQ |
| [`Park.contact_main`](ForbiddenGaps/ParkingWindow.lean#L36) | PCQ |
| [`Park.window_algebra`](ForbiddenGaps/ParkingWindow.lean#L41) | PCQ |
| [`Park.window`](ForbiddenGaps/ParkingWindow.lean#L46) | PCQ |
| [`Park.to_sorted`](ForbiddenGaps/ParkingWindow.lean#L59) | PCQ |
| [`Park.prefix_good`](ForbiddenGaps/ParkingWindow.lean#L65) | PCQ |
| [`Park.suffix_good`](ForbiddenGaps/ParkingWindow.lean#L69) | PCQ |
| [`Park.tail_good`](ForbiddenGaps/ParkingWindow.lean#L73) | PCQ |
| [`Park.attach`](ForbiddenGaps/ParkingWindow.lean#L77) | PCQ |
| [`Park.fewer`](ForbiddenGaps/ParkingWindow.lean#L81) | P |

## ParkingPacket

| Declaration | Axioms |
|---|---|
| [`Park.core_good`](ForbiddenGaps/ParkingPacket.lean#L21) | PCQ |
| [`Park.packet_good`](ForbiddenGaps/ParkingPacket.lean#L26) | PCQ |
| [`Park.open_good`](ForbiddenGaps/ParkingPacket.lean#L35) | PCQ |
| [`Park.close_packet`](ForbiddenGaps/ParkingPacket.lean#L44) | PCQ |
| [`Park.grow_packet`](ForbiddenGaps/ParkingPacket.lean#L51) | PCQ |
| [`Park.pass_L`](ForbiddenGaps/ParkingPacket.lean#L63) | PCQ |

## ParkingCross

| Declaration | Axioms |
|---|---|
| [`Park.through`](ForbiddenGaps/ParkingCross.lean#L15) | PCQ |
| [`Park.pass_o`](ForbiddenGaps/ParkingCross.lean#L36) | PCQ |
| [`Park.step`](ForbiddenGaps/ParkingCross.lean#L49) | PCQ |
| [`Park.scan`](ForbiddenGaps/ParkingCross.lean#L64) | PCQ |

## ParkingFinish

| Declaration | Axioms |
|---|---|
| [`Park.end_group`](ForbiddenGaps/ParkingFinish.lean#L16) | PCQ |
| [`Park.finish`](ForbiddenGaps/ParkingFinish.lean#L32) | PCQ |
| [`Park.from_packet`](ForbiddenGaps/ParkingFinish.lean#L43) | PCQ |
| [`Park.binary_end`](ForbiddenGaps/ParkingFinish.lean#L62) | PQ |
| [`Park.move_run`](ForbiddenGaps/ParkingFinish.lean#L77) | PCQ |

## ParkingCuts

| Declaration | Axioms |
|---|---|
| [`Park.cut_aux`](ForbiddenGaps/ParkingCuts.lean#L15) | PCQ |
| [`Park.cut`](ForbiddenGaps/ParkingCuts.lean#L41) | PCQ |
| [`Park.cut_contact`](ForbiddenGaps/ParkingCuts.lean#L49) | PCQ |
| [`Park.first_R`](ForbiddenGaps/ParkingCuts.lean#L65) | P |
| [`Park.locate`](ForbiddenGaps/ParkingCuts.lean#L76) | P |

## ParkingHead

| Declaration | Axioms |
|---|---|
| [`Park.gather_R`](ForbiddenGaps/ParkingHead.lean#L16) | PCQ |
| [`Park.head`](ForbiddenGaps/ParkingHead.lean#L40) | PCQ |

## ParkingSuffix

| Declaration | Axioms |
|---|---|
| [`Park.expose`](ForbiddenGaps/ParkingSuffix.lean#L15) | PCQ |
| [`Park.behind`](ForbiddenGaps/ParkingSuffix.lean#L41) | PCQ |

## ParkingLoan

| Declaration | Axioms |
|---|---|
| [`Park.binary_join`](ForbiddenGaps/ParkingLoan.lean#L15) | PCQ |
| [`Park.transpose`](ForbiddenGaps/ParkingLoan.lean#L31) | P |
| [`Park.loan`](ForbiddenGaps/ParkingLoan.lean#L46) | PCQ |
| [`Park.helpers`](ForbiddenGaps/ParkingLoan.lean#L68) | PCQ |

## ParkingSecond

| Declaration | Axioms |
|---|---|
| [`Park.amortize`](ForbiddenGaps/ParkingSecond.lean#L22) | PCQ |
| [`Park.two_helpers`](ForbiddenGaps/ParkingSecond.lean#L31) | PCQ |
| [`Park.short_prefix`](ForbiddenGaps/ParkingSecond.lean#L74) | PCQ |
| [`Park.second`](ForbiddenGaps/ParkingSecond.lean#L99) | PCQ |

## ParkingIteration

| Declaration | Axioms |
|---|---|
| [`Park.seeded`](ForbiddenGaps/ParkingIteration.lean#L15) | PCQ |
| [`Park.first_binary`](ForbiddenGaps/ParkingIteration.lean#L27) | PCQ |
| [`Park.first_access`](ForbiddenGaps/ParkingIteration.lean#L48) | PCQ |
| [`Park.iterate`](ForbiddenGaps/ParkingIteration.lean#L68) | PCQ |
| [`Park.total_charge`](ForbiddenGaps/ParkingIteration.lean#L95) | P |
| [`Park.parking`](ForbiddenGaps/ParkingIteration.lean#L104) | PCQ |

## MinorityBound

| Declaration | Axioms |
|---|---|
| [`Park.right_cost`](ForbiddenGaps/MinorityBound.lean#L15) | PCQ |
| [`Park.minority_path`](ForbiddenGaps/MinorityBound.lean#L30) | PCQ |
| [`Park.corollary_A_4`](ForbiddenGaps/MinorityBound.lean#L43) | PCQ |
| [`Park.coefficient`](ForbiddenGaps/MinorityBound.lean#L52) | PCQ |
| [`Park.theorem_A_2`](ForbiddenGaps/MinorityBound.lean#L65) | PCQ |
| [`Park.minority`](ForbiddenGaps/MinorityBound.lean#L74) | PCQ |
| [`Park.reduce_4_7`](ForbiddenGaps/MinorityBound.lean#L84) | PCQ |

## MinorityMax

| Declaration | Axioms |
|---|---|
| [`Park.in_range`](ForbiddenGaps/MinorityMax.lean#L32) | PCQ |
| [`Park.peak`](ForbiddenGaps/MinorityMax.lean#L39) | PCQ |
| [`Park.maxima`](ForbiddenGaps/MinorityMax.lean#L49) | PCQ |
| [`Park.compare`](ForbiddenGaps/MinorityMax.lean#L78) | PCQ |
| [`Park.upper`](ForbiddenGaps/MinorityMax.lean#L89) | PCQ |

## MinorityOrders

| Declaration | Axioms |
|---|---|
| [`Park.first_pair`](ForbiddenGaps/MinorityOrders.lean#L18) | PCQ |
| [`Park.witness`](ForbiddenGaps/MinorityOrders.lean#L36) | PCQ |
| [`Park.lower`](ForbiddenGaps/MinorityOrders.lean#L56) | PCQ |
| [`Park.minority_orders`](ForbiddenGaps/MinorityOrders.lean#L69) | PCQ |

## EndDistances

| Declaration | Axioms |
|---|---|
| [`Park.Ambient.join`](ForbiddenGaps/EndDistances.lean#L20) | PCQ |
| [`Park.Ambient.weaken`](ForbiddenGaps/EndDistances.lean#L24) | PCQ |
| [`Park.Ambient.before`](ForbiddenGaps/EndDistances.lean#L28) | PCQ |
| [`Park.Ambient.after`](ForbiddenGaps/EndDistances.lean#L32) | PCQ |
| [`Park.pull`](ForbiddenGaps/EndDistances.lean#L37) | PCQ |
| [`Park.exchange`](ForbiddenGaps/EndDistances.lean#L51) | PCQ |
| [`Park.across_right`](ForbiddenGaps/EndDistances.lean#L63) | PCQ |
| [`Park.across_left`](ForbiddenGaps/EndDistances.lean#L71) | PCQ |

## EndMoves

| Declaration | Axioms |
|---|---|
| [`Park.local_move`](ForbiddenGaps/EndMoves.lean#L18) | PCQ |
| [`Park.Qleft`](ForbiddenGaps/EndMoves.lean#L28) | P |
| [`Park.q_main`](ForbiddenGaps/EndMoves.lean#L32) | PCQ |
| [`Park.main_q`](ForbiddenGaps/EndMoves.lean#L37) | PCQ |
| [`Park.block_right`](ForbiddenGaps/EndMoves.lean#L42) | PCQ |
| [`Park.block_left`](ForbiddenGaps/EndMoves.lean#L56) | PCQ |
| [`Park.pure_move`](ForbiddenGaps/EndMoves.lean#L68) | PCQ |

## EndSplit

| Declaration | Axioms |
|---|---|
| [`Park.last_occ`](ForbiddenGaps/EndSplit.lean#L14) | P |
| [`Park.before_last_run`](ForbiddenGaps/EndSplit.lean#L26) | P |
| [`Park.split_last`](ForbiddenGaps/EndSplit.lean#L40) | PCQ |

## EndStep

| Declaration | Axioms |
|---|---|
| [`Park.front_free`](ForbiddenGaps/EndStep.lean#L16) | P |
| [`Park.mixed_move`](ForbiddenGaps/EndStep.lean#L31) | PCQ |
| [`Park.pure_cost`](ForbiddenGaps/EndStep.lean#L55) | PCQ |
| [`Park.cross_part`](ForbiddenGaps/EndStep.lean#L63) | PCQ |

## EndSweep

| Declaration | Axioms |
|---|---|
| [`Park.carry`](ForbiddenGaps/EndSweep.lean#L16) | PCQ |
| [`Park.carry_in_context`](ForbiddenGaps/EndSweep.lean#L41) | PCQ |

## SeedCost

| Declaration | Axioms |
|---|---|
| [`Park.Seed.pay`](ForbiddenGaps/SeedCost.lean#L21) | – |
| [`Park.Seed.Pay.perm`](ForbiddenGaps/SeedCost.lean#L25) | – |
| [`Park.Seed.Pay.good`](ForbiddenGaps/SeedCost.lean#L28) | – |
| [`Park.Seed.Pay.join`](ForbiddenGaps/SeedCost.lean#L32) | P |
| [`Park.Seed.Pay.left`](ForbiddenGaps/SeedCost.lean#L40) | PCQ |
| [`Park.Seed.Pay.right`](ForbiddenGaps/SeedCost.lean#L46) | PCQ |
| [`Park.Seed.short`](ForbiddenGaps/SeedCost.lean#L52) | PQ |
| [`Park.Seed.Goal.weaken`](ForbiddenGaps/SeedCost.lean#L63) | – |
| [`Park.Seed.Pay.thenGoal`](ForbiddenGaps/SeedCost.lean#L68) | P |
| [`Park.Seed.exposed`](ForbiddenGaps/SeedCost.lean#L73) | PCQ |
| [`Park.Seed.up`](ForbiddenGaps/SeedCost.lean#L84) | PCQ |

## SeedSelect

| Declaration | Axioms |
|---|---|
| [`Park.Seed.extract`](ForbiddenGaps/SeedSelect.lean#L21) | PCQ |
| [`Park.Seed.front`](ForbiddenGaps/SeedSelect.lean#L44) | PCQ |
| [`Park.Seed.back`](ForbiddenGaps/SeedSelect.lean#L50) | PCQ |
| [`Park.Seed.spent`](ForbiddenGaps/SeedSelect.lean#L60) | PQ |

## SeedRuns

| Declaration | Axioms |
|---|---|
| [`Park.Seed.binary_pay`](ForbiddenGaps/SeedRuns.lean#L17) | PCQ |
| [`Park.Seed.run`](ForbiddenGaps/SeedRuns.lean#L26) | P |
| [`Park.Seed.right_run`](ForbiddenGaps/SeedRuns.lean#L34) | P |
| [`Park.Seed.gather_right`](ForbiddenGaps/SeedRuns.lean#L45) | PCQ |

## SeedPacked

| Declaration | Axioms |
|---|---|
| [`Park.Seed.open_block`](ForbiddenGaps/SeedPacked.lean#L18) | PCQ |
| [`Park.Seed.gather_left`](ForbiddenGaps/SeedPacked.lean#L40) | PCQ |
| [`Park.Seed.long_runs`](ForbiddenGaps/SeedPacked.lean#L51) | PCQ |

## SeedEdge

| Declaration | Axioms |
|---|---|
| [`Park.Seed.one_more`](ForbiddenGaps/SeedEdge.lean#L17) | PQ |
| [`Park.Seed.two_left`](ForbiddenGaps/SeedEdge.lean#L28) | PCQ |
| [`Park.Seed.edge_short`](ForbiddenGaps/SeedEdge.lean#L40) | PCQ |
| [`Park.Seed.at_start`](ForbiddenGaps/SeedEdge.lean#L56) | PCQ |

## SeedRight

| Declaration | Axioms |
|---|---|
| [`Park.Seed.next_right`](ForbiddenGaps/SeedRight.lean#L17) | P |
| [`Park.Seed.end_pair`](ForbiddenGaps/SeedRight.lean#L27) | PCQ |
| [`Park.Seed.merge_right`](ForbiddenGaps/SeedRight.lean#L42) | PCQ |
| [`Park.Seed.first_contact`](ForbiddenGaps/SeedRight.lean#L62) | PCQ |

## SeedPrevious

| Declaration | Axioms |
|---|---|
| [`Park.Seed.Cut.free`](ForbiddenGaps/SeedPrevious.lean#L20) | P |
| [`Park.Seed.separate`](ForbiddenGaps/SeedPrevious.lean#L26) | P |
| [`Park.Seed.previous`](ForbiddenGaps/SeedPrevious.lean#L34) | P |

## SeedBorrow

| Declaration | Axioms |
|---|---|
| [`Park.Seed.take_pair`](ForbiddenGaps/SeedBorrow.lean#L18) | PCQ |
| [`Park.Seed.pass_pair`](ForbiddenGaps/SeedBorrow.lean#L35) | PCQ |

## SeedMerge

| Declaration | Axioms |
|---|---|
| [`Park.Seed.merge`](ForbiddenGaps/SeedMerge.lean#L18) | PCQ |

## SeedRepeat

| Declaration | Axioms |
|---|---|
| [`Park.Seed.repeat_left`](ForbiddenGaps/SeedRepeat.lean#L18) | PCQ |
| [`Park.Seed.short_merge`](ForbiddenGaps/SeedRepeat.lean#L40) | PCQ |

## SeedAccess

| Declaration | Axioms |
|---|---|
| [`Park.Seed.truncate_run`](ForbiddenGaps/SeedAccess.lean#L19) | PCQ |
| [`Park.Seed.from_pair`](ForbiddenGaps/SeedAccess.lean#L41) | PCQ |
| [`Park.Seed.lemma_A_3`](ForbiddenGaps/SeedAccess.lean#L59) | PCQ |

## StockSelection

| Declaration | Axioms |
|---|---|
| [`Convoy.reorder_all`](ForbiddenGaps/StockSelection.lean#L18) | PCQ |
| [`Convoy.fits_length`](ForbiddenGaps/StockSelection.lean#L28) | PQ |
| [`Convoy.select_letters`](ForbiddenGaps/StockSelection.lean#L37) | PCQ |
| [`Convoy.absent`](ForbiddenGaps/StockSelection.lean#L54) | P |
| [`Convoy.rare`](ForbiddenGaps/StockSelection.lean#L59) | PQ |

## StockPacket

| Declaration | Axioms |
|---|---|
| [`Convoy.Packet.size`](ForbiddenGaps/StockPacket.lean#L22) | PQ |
| [`Convoy.prefix_contact`](ForbiddenGaps/StockPacket.lean#L25) | P |
| [`Convoy.suffix_contact`](ForbiddenGaps/StockPacket.lean#L30) | P |
| [`Convoy.Packet.before`](ForbiddenGaps/StockPacket.lean#L35) | PCQ |
| [`Convoy.Packet.after`](ForbiddenGaps/StockPacket.lean#L40) | PCQ |
| [`Convoy.slot_spec`](ForbiddenGaps/StockPacket.lean#L54) | PCQ |
| [`Convoy.spine_perm`](ForbiddenGaps/StockPacket.lean#L66) | PCQ |

## StockChange

| Declaration | Axioms |
|---|---|
| [`Convoy.linear_path`](ForbiddenGaps/StockChange.lean#L26) | PCQ |
| [`Convoy.local_path`](ForbiddenGaps/StockChange.lean#L37) | PCQ |
| [`Convoy.absorb`](ForbiddenGaps/StockChange.lean#L52) | PCQ |
| [`Convoy.one_kind`](ForbiddenGaps/StockChange.lean#L65) | PCQ |
| [`Convoy.take_left`](ForbiddenGaps/StockChange.lean#L81) | PCQ |

## StockCharge

| Declaration | Axioms |
|---|---|
| [`Convoy.short_fees`](ForbiddenGaps/StockCharge.lean#L22) | PCQ |
| [`Convoy.two_fees`](ForbiddenGaps/StockCharge.lean#L31) | PCQ |
| [`Convoy.one_fee`](ForbiddenGaps/StockCharge.lean#L46) | PCQ |
| [`Convoy.divide`](ForbiddenGaps/StockCharge.lean#L52) | PQ |
| [`Convoy.monotone`](ForbiddenGaps/StockCharge.lean#L58) | PQ |

## StockMixed

| Declaration | Axioms |
|---|---|
| [`Convoy.mixed_change`](ForbiddenGaps/StockMixed.lean#L19) | PCQ |
| [`Convoy.mixed_split`](ForbiddenGaps/StockMixed.lean#L46) | P |
| [`Convoy.change`](ForbiddenGaps/StockMixed.lean#L53) | PCQ |

## StockScan

| Declaration | Axioms |
|---|---|
| [`Convoy.scan`](ForbiddenGaps/StockScan.lean#L19) | PCQ |
| [`Convoy.sweep_left`](ForbiddenGaps/StockScan.lean#L57) | PCQ |
| [`Convoy.sweep_right`](ForbiddenGaps/StockScan.lean#L67) | PCQ |

## StockContact

| Declaration | Axioms |
|---|---|
| [`Convoy.pair_free`](ForbiddenGaps/StockContact.lean#L20) | PCQ |
| [`Convoy.pair_step`](ForbiddenGaps/StockContact.lean#L24) | PCQ |
| [`Convoy.take_pair`](ForbiddenGaps/StockContact.lean#L36) | PCQ |
| [`Convoy.take_last`](ForbiddenGaps/StockContact.lean#L48) | PCQ |

## StockChain

| Declaration | Axioms |
|---|---|
| [`Convoy.chain_left`](ForbiddenGaps/StockChain.lean#L23) | PCQ |
| [`Convoy.chain_counts`](ForbiddenGaps/StockChain.lean#L29) | PCQ |
| [`Convoy.chain_spec`](ForbiddenGaps/StockChain.lean#L37) | PCQ |
| [`Convoy.assemble`](ForbiddenGaps/StockChain.lean#L43) | PCQ |

## StockFixed

| Declaration | Axioms |
|---|---|
| [`Convoy.at_front`](ForbiddenGaps/StockFixed.lean#L23) | PCQ |
| [`Convoy.separate_ends`](ForbiddenGaps/StockFixed.lean#L37) | PCQ |
| [`Convoy.fixed`](ForbiddenGaps/StockFixed.lean#L50) | PCQ |

## StockAccess

| Declaration | Axioms |
|---|---|
| [`Convoy.single`](ForbiddenGaps/StockAccess.lean#L18) | PCQ |
| [`Convoy.double`](ForbiddenGaps/StockAccess.lean#L26) | PCQ |
| [`Convoy.access_exact`](ForbiddenGaps/StockAccess.lean#L43) | PCQ |
| [`Convoy.lemma_4_4`](ForbiddenGaps/StockAccess.lean#L57) | PCQ |
| [`Convoy.middle`](ForbiddenGaps/StockAccess.lean#L65) | PCQ |

## StockReductionTwo

| Declaration | Axioms |
|---|---|
| [`Convoy.transport_bound`](ForbiddenGaps/StockReductionTwo.lean#L22) | PCQ |
| [`Convoy.reduce_4_7`](ForbiddenGaps/StockReductionTwo.lean#L32) | PCQ |

## StockThreshold

| Declaration | Axioms |
|---|---|
| [`Convoy.access_polynomial`](ForbiddenGaps/StockThreshold.lean#L18) | P |
| [`Convoy.necessary`](ForbiddenGaps/StockThreshold.lean#L25) | PCQ |
| [`Convoy.access_iff`](ForbiddenGaps/StockThreshold.lean#L33) | PCQ |
| [`Convoy.exact_supply`](ForbiddenGaps/StockThreshold.lean#L45) | PCQ |

## FlowPrefix

| Declaration | Axioms |
|---|---|
| [`Vacancy.locate`](ForbiddenGaps/FlowPrefix.lean#L20) | PCQ |
| [`Vacancy.read`](ForbiddenGaps/FlowPrefix.lean#L38) | PCQ |
| [`Vacancy.early`](ForbiddenGaps/FlowPrefix.lean#L49) | PCQ |
| [`Vacancy.late`](ForbiddenGaps/FlowPrefix.lean#L55) | PCQ |
| [`Vacancy.ht_le`](ForbiddenGaps/FlowPrefix.lean#L61) | PCQ |
| [`Vacancy.pile`](ForbiddenGaps/FlowPrefix.lean#L67) | PCQ |
| [`Vacancy.blanks`](ForbiddenGaps/FlowPrefix.lean#L73) | P |
| [`Vacancy.distance_sum`](ForbiddenGaps/FlowPrefix.lean#L77) | PCQ |

## FlowCut

| Declaration | Axioms |
|---|---|
| [`Vacancy.perm`](ForbiddenGaps/FlowCut.lean#L17) | PCQ |
| [`Vacancy.split`](ForbiddenGaps/FlowCut.lean#L27) | PCQ |
| [`Vacancy.clean`](ForbiddenGaps/FlowCut.lean#L57) | P |
| [`Vacancy.flat`](ForbiddenGaps/FlowCut.lean#L63) | PCQ |

## FlowDistance

| Declaration | Axioms |
|---|---|
| [`Vacancy.holes`](ForbiddenGaps/FlowDistance.lean#L17) | PQ |
| [`Vacancy.large_sum`](ForbiddenGaps/FlowDistance.lean#L22) | PCQ |
| [`Vacancy.cross`](ForbiddenGaps/FlowDistance.lean#L52) | PCQ |

## FlowCell

| Declaration | Axioms |
|---|---|
| [`Vacancy.Cell.main`](ForbiddenGaps/FlowCell.lean#L23) | PCQ |
| [`Vacancy.Cell.pad`](ForbiddenGaps/FlowCell.lean#L28) | PCQ |
| [`Vacancy.Cell.back`](ForbiddenGaps/FlowCell.lean#L41) | PCQ |
| [`Vacancy.Cell.front`](ForbiddenGaps/FlowCell.lean#L44) | PCQ |
| [`Vacancy.Cell.packed`](ForbiddenGaps/FlowCell.lean#L49) | P |
| [`Vacancy.local_move`](ForbiddenGaps/FlowCell.lean#L67) | PCQ |

## FlowLarge

| Declaration | Axioms |
|---|---|
| [`Vacancy.length_eq`](ForbiddenGaps/FlowLarge.lean#L17) | PQ |
| [`Vacancy.large`](ForbiddenGaps/FlowLarge.lean#L28) | PCQ |
| [`Vacancy.small`](ForbiddenGaps/FlowLarge.lean#L55) | PCQ |
| [`Vacancy.step`](ForbiddenGaps/FlowLarge.lean#L63) | PCQ |

## FlowJoin

| Declaration | Axioms |
|---|---|
| [`Vacancy.Near.reverse`](ForbiddenGaps/FlowJoin.lean#L22) | PCQ |
| [`Vacancy.Near.weaken`](ForbiddenGaps/FlowJoin.lean#L28) | PCQ |
| [`Vacancy.join`](ForbiddenGaps/FlowJoin.lean#L34) | PCQ |
| [`Vacancy.Cell.extend`](ForbiddenGaps/FlowJoin.lean#L59) | PCQ |
| [`Vacancy.Aligned.info`](ForbiddenGaps/FlowJoin.lean#L69) | PCQ |

## FlowAligned

| Declaration | Axioms |
|---|---|
| [`Vacancy.push`](ForbiddenGaps/FlowAligned.lean#L18) | PCQ |
| [`Vacancy.Aligned.route`](ForbiddenGaps/FlowAligned.lean#L36) | PCQ |
| [`Vacancy.transport`](ForbiddenGaps/FlowAligned.lean#L61) | PCQ |

## FlowReady

| Declaration | Axioms |
|---|---|
| [`Vacancy.packed_contact`](ForbiddenGaps/FlowReady.lean#L18) | PQ |
| [`Vacancy.from_packed`](ForbiddenGaps/FlowReady.lean#L31) | PCQ |
| [`Vacancy.leg`](ForbiddenGaps/FlowReady.lean#L50) | PCQ |

## FlowReduction

| Declaration | Axioms |
|---|---|
| [`Vacancy.relax`](ForbiddenGaps/FlowReduction.lean#L18) | PCQ |
| [`Vacancy.reduce_4_7`](ForbiddenGaps/FlowReduction.lean#L25) | PCQ |

## CellColumn

| Declaration | Axioms |
|---|---|
| [`Partitioning.Start.append`](ForbiddenGaps/CellColumn.lean#L16) | – |
| [`Partitioning.first_group`](ForbiddenGaps/CellColumn.lean#L27) | PCQ |
| [`Partitioning.split_counts`](ForbiddenGaps/CellColumn.lean#L43) | PCQ |

## CellPlan

| Declaration | Axioms |
|---|---|
| [`Partitioning.finish`](ForbiddenGaps/CellPlan.lean#L39) | PCQ |
| [`Partitioning.loan`](ForbiddenGaps/CellPlan.lean#L47) | PCQ |
| [`Partitioning.plan`](ForbiddenGaps/CellPlan.lean#L68) | PCQ |

## CellCuts

| Declaration | Axioms |
|---|---|
| [`Partitioning.counts`](ForbiddenGaps/CellCuts.lean#L16) | P |
| [`Partitioning.project`](ForbiddenGaps/CellCuts.lean#L25) | P |
| [`Partitioning.read_prefix`](ForbiddenGaps/CellCuts.lean#L30) | P |
| [`Partitioning.before_letter`](ForbiddenGaps/CellCuts.lean#L53) | P |
| [`Partitioning.raw_cut`](ForbiddenGaps/CellCuts.lean#L70) | P |

## CellSelect

| Declaration | Axioms |
|---|---|
| [`Partitioning.place`](ForbiddenGaps/CellSelect.lean#L15) | PCQ |
| [`Partitioning.single_species`](ForbiddenGaps/CellSelect.lean#L32) | PCQ |
| [`Partitioning.take_L`](ForbiddenGaps/CellSelect.lean#L49) | PCQ |
| [`Partitioning.take_Y`](ForbiddenGaps/CellSelect.lean#L68) | PCQ |

## CellLayout

| Declaration | Axioms |
|---|---|
| [`Partitioning.layout`](ForbiddenGaps/CellLayout.lean#L27) | PCQ |
| [`Partitioning.clean_ends`](ForbiddenGaps/CellLayout.lean#L48) | PQ |
| [`Partitioning.clean_projection`](ForbiddenGaps/CellLayout.lean#L63) | PCQ |

## CellPacket

| Declaration | Axioms |
|---|---|
| [`Partitioning.initial`](ForbiddenGaps/CellPacket.lean#L20) | PQ |
| [`Partitioning.carrier`](ForbiddenGaps/CellPacket.lean#L37) | PCQ |
| [`Partitioning.inventory`](ForbiddenGaps/CellPacket.lean#L65) | PCQ |
| [`Partitioning.balance`](ForbiddenGaps/CellPacket.lean#L75) | PCQ |

## CellPacked

| Declaration | Axioms |
|---|---|
| [`Partitioning.cap_info`](ForbiddenGaps/CellPacked.lean#L19) | PCQ |
| [`Partitioning.arrange`](ForbiddenGaps/CellPacked.lean#L30) | PCQ |
| [`Partitioning.target`](ForbiddenGaps/CellPacked.lean#L65) | PCQ |

## CellCost

| Declaration | Axioms |
|---|---|
| [`Partitioning.local_cost`](ForbiddenGaps/CellCost.lean#L15) | PCQ |
| [`Partitioning.small_window`](ForbiddenGaps/CellCost.lean#L36) | PCQ |
| [`Partitioning.replacement`](ForbiddenGaps/CellCost.lean#L49) | PCQ |

## CellGuard

| Declaration | Axioms |
|---|---|
| [`Partitioning.arm_eq`](ForbiddenGaps/CellGuard.lean#L18) | P |
| [`Partitioning.lift`](ForbiddenGaps/CellGuard.lean#L25) | PCQ |
| [`Partitioning.Block.free`](ForbiddenGaps/CellGuard.lean#L40) | PCQ |
| [`Partitioning.extend`](ForbiddenGaps/CellGuard.lean#L46) | PCQ |
| [`Partitioning.Exterior.good`](ForbiddenGaps/CellGuard.lean#L58) | PCQ |

## CellStep

| Declaration | Axioms |
|---|---|
| [`Partitioning.account`](ForbiddenGaps/CellStep.lean#L17) | PCQ |
| [`Partitioning.Begins.append`](ForbiddenGaps/CellStep.lean#L27) | – |
| [`Partitioning.Start.free`](ForbiddenGaps/CellStep.lean#L32) | PCQ |
| [`Partitioning.perform`](ForbiddenGaps/CellStep.lean#L39) | PCQ |
| [`Partitioning.terminal`](ForbiddenGaps/CellStep.lean#L57) | PCQ |

## CellSweep

| Declaration | Axioms |
|---|---|
| [`Partitioning.stage`](ForbiddenGaps/CellSweep.lean#L21) | PCQ |
| [`Partitioning.sweep`](ForbiddenGaps/CellSweep.lean#L41) | PCQ |

## CellFactors

| Declaration | Axioms |
|---|---|
| [`Partitioning.head_free`](ForbiddenGaps/CellFactors.lean#L14) | PCQ |
| [`Partitioning.final_carrier`](ForbiddenGaps/CellFactors.lean#L19) | PCQ |
| [`Partitioning.reattach`](ForbiddenGaps/CellFactors.lean#L24) | PCQ |
| [`Partitioning.lemma_4_5`](ForbiddenGaps/CellFactors.lean#L39) | PCQ |
| [`Partitioning.polynomial`](ForbiddenGaps/CellFactors.lean#L51) | P |

## CellVacancy

| Declaration | Axioms |
|---|---|
| [`Partitioning.vacancy_cell`](ForbiddenGaps/CellVacancy.lean#L15) | PCQ |
| [`Partitioning.aligned`](ForbiddenGaps/CellVacancy.lean#L27) | PCQ |
| [`Partitioning.tail_free`](ForbiddenGaps/CellVacancy.lean#L38) | PCQ |
| [`Partitioning.prepare`](ForbiddenGaps/CellVacancy.lean#L46) | PCQ |
| [`Partitioning.vacancy_leg`](ForbiddenGaps/CellVacancy.lean#L61) | PCQ |
| [`Partitioning.vacancy_polynomial`](ForbiddenGaps/CellVacancy.lean#L66) | PQ |
| [`Partitioning.reduce_4_7`](ForbiddenGaps/CellVacancy.lean#L76) | PCQ |

## BankMetric

| Declaration | Axioms |
|---|---|
| [`Bank.involution`](ForbiddenGaps/BankMetric.lean#L24) | P |
| [`Bank.map_steps`](ForbiddenGaps/BankMetric.lean#L30) | P |
| [`Bank.isometry`](ForbiddenGaps/BankMetric.lean#L42) | PCQ |
| [`Bank.projection`](ForbiddenGaps/BankMetric.lean#L50) | P |
| [`Bank.population`](ForbiddenGaps/BankMetric.lean#L58) | P |
| [`Bank.perm`](ForbiddenGaps/BankMetric.lean#L65) | PCQ |
| [`Bank.run`](ForbiddenGaps/BankMetric.lean#L72) | P |
| [`Bank.blank`](ForbiddenGaps/BankMetric.lean#L75) | PCQ |
| [`Bank.factors`](ForbiddenGaps/BankMetric.lean#L78) | P |

## BankCut

| Declaration | Axioms |
|---|---|
| [`Bank.split`](ForbiddenGaps/BankCut.lean#L15) | PCQ |
| [`Bank.large_sum`](ForbiddenGaps/BankCut.lean#L32) | PCQ |

## BankWord

| Declaration | Axioms |
|---|---|
| [`Bank.starts`](ForbiddenGaps/BankWord.lean#L21) | P |
| [`Bank.Starts.append`](ForbiddenGaps/BankWord.lean#L30) | – |
| [`Bank.safe`](ForbiddenGaps/BankWord.lean#L35) | PCQ |
| [`Bank.emit`](ForbiddenGaps/BankWord.lean#L50) | PCQ |
| [`Bank.advance`](ForbiddenGaps/BankWord.lean#L60) | PCQ |

## BankAmbient

| Declaration | Axioms |
|---|---|
| [`Bank.pair_up`](ForbiddenGaps/BankAmbient.lean#L14) | PCQ |
| [`Bank.regroup`](ForbiddenGaps/BankAmbient.lean#L20) | PCQ |
| [`Bank.with_packet`](ForbiddenGaps/BankAmbient.lean#L31) | PCQ |
| [`Bank.content`](ForbiddenGaps/BankAmbient.lean#L53) | PCQ |

## BankLift

| Declaration | Axioms |
|---|---|
| [`Bank.protected_start`](ForbiddenGaps/BankLift.lean#L15) | P |
| [`Bank.protect`](ForbiddenGaps/BankLift.lean#L24) | PCQ |
| [`Bank.near`](ForbiddenGaps/BankLift.lean#L40) | PCQ |
| [`Bank.small_side`](ForbiddenGaps/BankLift.lean#L54) | PQ |

## BankShort

| Declaration | Axioms |
|---|---|
| [`Bank.short`](ForbiddenGaps/BankShort.lean#L24) | PCQ |
| [`Bank.length_bound`](ForbiddenGaps/BankShort.lean#L50) | PQ |
| [`Bank.reset`](ForbiddenGaps/BankShort.lean#L60) | PCQ |

## BankChange

| Declaration | Axioms |
|---|---|
| [`Bank.Change.weaken`](ForbiddenGaps/BankChange.lean#L22) | PCQ |
| [`Bank.change`](ForbiddenGaps/BankChange.lean#L29) | PCQ |
| [`Bank.Route.reverse`](ForbiddenGaps/BankChange.lean#L54) | PCQ |

## BankRoute

| Declaration | Axioms |
|---|---|
| [`Bank.info`](ForbiddenGaps/BankRoute.lean#L15) | PCQ |
| [`Bank.push`](ForbiddenGaps/BankRoute.lean#L30) | PCQ |
| [`Bank.route`](ForbiddenGaps/BankRoute.lean#L62) | PCQ |

## BankReduction

| Declaration | Axioms |
|---|---|
| [`Bank.prepared`](ForbiddenGaps/BankReduction.lean#L15) | PCQ |
| [`Bank.right_leg`](ForbiddenGaps/BankReduction.lean#L28) | PCQ |
| [`Bank.reduce_4_7`](ForbiddenGaps/BankReduction.lean#L56) | PCQ |

## BankProtection

| Declaration | Axioms |
|---|---|
| [`Bank.select_arm`](ForbiddenGaps/BankProtection.lean#L16) | P |
| [`Bank.guard_good`](ForbiddenGaps/BankProtection.lean#L25) | PCQ |
| [`Bank.right_arm`](ForbiddenGaps/BankProtection.lean#L33) | PQ |
| [`Bank.protect_both`](ForbiddenGaps/BankProtection.lean#L43) | PCQ |

## BankRun

| Declaration | Axioms |
|---|---|
| [`Bank.add_R`](ForbiddenGaps/BankRun.lean#L16) | PCQ |
| [`Bank.guard_run`](ForbiddenGaps/BankRun.lean#L27) | PCQ |
| [`Bank.rectangle`](ForbiddenGaps/BankRun.lean#L37) | PCQ |
| [`Bank.turn_back`](ForbiddenGaps/BankRun.lean#L46) | PCQ |

## BankPassage

| Declaration | Axioms |
|---|---|
| [`Bank.passage`](ForbiddenGaps/BankPassage.lean#L28) | PCQ |
| [`Bank.borrow`](ForbiddenGaps/BankPassage.lean#L50) | PCQ |
| [`Bank.reduced_free`](ForbiddenGaps/BankPassage.lean#L60) | PCQ |

## BankSort

| Declaration | Axioms |
|---|---|
| [`Bank.reverse`](ForbiddenGaps/BankSort.lean#L15) | PCQ |
| [`Bank.layout`](ForbiddenGaps/BankSort.lean#L19) | PCQ |
| [`Bank.sort`](ForbiddenGaps/BankSort.lean#L26) | PCQ |
| [`Bank.size`](ForbiddenGaps/BankSort.lean#L34) | PQ |
| [`Bank.rectangle_bound`](ForbiddenGaps/BankSort.lean#L38) | PQ |
| [`Bank.to_end`](ForbiddenGaps/BankSort.lean#L47) | PCQ |
| [`Bank.from_front`](ForbiddenGaps/BankSort.lean#L55) | PCQ |
| [`Bank.stage_ambient`](ForbiddenGaps/BankSort.lean#L60) | PCQ |

## BankStage

| Declaration | Axioms |
|---|---|
| [`Bank.suffix`](ForbiddenGaps/BankStage.lean#L16) | PCQ |
| [`Bank.staged_good`](ForbiddenGaps/BankStage.lean#L23) | PCQ |
| [`Bank.stage`](ForbiddenGaps/BankStage.lean#L34) | PCQ |
| [`Bank.before_stage`](ForbiddenGaps/BankStage.lean#L60) | PCQ |

## BankCore

| Declaration | Axioms |
|---|---|
| [`Bank.small_core`](ForbiddenGaps/BankCore.lean#L22) | PCQ |
| [`Bank.boundaries`](ForbiddenGaps/BankCore.lean#L33) | P |
| [`Bank.cores_main`](ForbiddenGaps/BankCore.lean#L45) | PCQ |
| [`Bank.core_bound`](ForbiddenGaps/BankCore.lean#L57) | PCQ |
| [`Bank.core_size`](ForbiddenGaps/BankCore.lean#L65) | PQ |

## BankRefill

| Declaration | Axioms |
|---|---|
| [`Bank.core_sort`](ForbiddenGaps/BankRefill.lean#L16) | PCQ |
| [`Bank.refill`](ForbiddenGaps/BankRefill.lean#L31) | PCQ |
| [`Bank.restore`](ForbiddenGaps/BankRefill.lean#L58) | PCQ |

## BankLoan

| Declaration | Axioms |
|---|---|
| [`Bank.combine_run`](ForbiddenGaps/BankLoan.lean#L16) | PQ |
| [`Bank.separate_run`](ForbiddenGaps/BankLoan.lean#L23) | P |
| [`Bank.loan`](ForbiddenGaps/BankLoan.lean#L30) | PCQ |
| [`Bank.restore_packet`](ForbiddenGaps/BankLoan.lean#L50) | PCQ |

## BankLarge

| Declaration | Axioms |
|---|---|
| [`Bank.large_step`](ForbiddenGaps/BankLarge.lean#L21) | PCQ |
| [`Bank.large`](ForbiddenGaps/BankLarge.lean#L48) | PCQ |

## BankTransport

| Declaration | Axioms |
|---|---|
| [`Bank.transport_polynomial`](ForbiddenGaps/BankTransport.lean#L19) | P |
| [`Bank.right`](ForbiddenGaps/BankTransport.lean#L27) | PCQ |
| [`Bank.vacancies`](ForbiddenGaps/BankTransport.lean#L32) | PCQ |
| [`Bank.lemma_4_6`](ForbiddenGaps/BankTransport.lean#L40) | PCQ |
| [`Bank.transport`](ForbiddenGaps/BankTransport.lean#L51) | PCQ |

## BankUniform

| Declaration | Axioms |
|---|---|
| [`Bank.expand`](ForbiddenGaps/BankUniform.lean#L19) | P |
| [`Bank.uniform`](ForbiddenGaps/BankUniform.lean#L26) | PCQ |
| [`Bank.theorem_4_7`](ForbiddenGaps/BankUniform.lean#L35) | PCQ |
| [`Bank.coefficient_bound`](ForbiddenGaps/BankUniform.lean#L43) | PCQ |
| [`Bank.quadratic_coefficient`](ForbiddenGaps/BankUniform.lean#L51) | PCQ |

## BankOrders

| Declaration | Axioms |
|---|---|
| [`Bank.pair_upper`](ForbiddenGaps/BankOrders.lean#L18) | PCQ |
| [`Bank.high_orders`](ForbiddenGaps/BankOrders.lean#L30) | PCQ |
| [`Bank.multiple_orders`](ForbiddenGaps/BankOrders.lean#L40) | PCQ |

## ExcessTable

| Declaration | Axioms |
|---|---|
| [`ExcessTable.exhaustive`](ForbiddenGaps/ExcessTable.lean#L21) | PCQ |
| [`ExcessTable.theorem_1_1`](ForbiddenGaps/ExcessTable.lean#L47) | PCQ |

## SeriesCoefficients

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.coeff_series`](ForbiddenGaps/SeriesCoefficients.lean#L33) | PCQ |
| [`ComponentSeries.convolution`](ForbiddenGaps/SeriesCoefficients.lean#L37) | PCQ |
| [`ComponentSeries.coeff_G`](ForbiddenGaps/SeriesCoefficients.lean#L43) | PCQ |
| [`ComponentSeries.geometric`](ForbiddenGaps/SeriesCoefficients.lean#L47) | PCQ |
| [`ComponentSeries.coeff_L_pow`](ForbiddenGaps/SeriesCoefficients.lean#L50) | PCQ |
| [`ComponentSeries.coeff_slots`](ForbiddenGaps/SeriesCoefficients.lean#L62) | PCQ |
| [`ComponentSeries.jam_series`](ForbiddenGaps/SeriesCoefficients.lean#L70) | PCQ |
| [`ComponentSeries.wall_series`](ForbiddenGaps/SeriesCoefficients.lean#L80) | PCQ |

## SeriesContents

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.coeff_gate`](ForbiddenGaps/SeriesContents.lean#L26) | PCQ |
| [`ComponentSeries.layer_term`](ForbiddenGaps/SeriesContents.lean#L31) | PCQ |
| [`ComponentSeries.extend_blocks`](ForbiddenGaps/SeriesContents.lean#L38) | PCQ |
| [`ComponentSeries.partition`](ForbiddenGaps/SeriesContents.lean#L56) | PCQ |
| [`ComponentSeries.layer_add`](ForbiddenGaps/SeriesContents.lean#L68) | PCQ |
| [`ComponentSeries.layer_sum`](ForbiddenGaps/SeriesContents.lean#L73) | PCQ |
| [`ComponentSeries.total_layers`](ForbiddenGaps/SeriesContents.lean#L83) | PCQ |

## SeriesBlocks

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.main_layer`](ForbiddenGaps/SeriesBlocks.lean#L33) | PCQ |
| [`ComponentSeries.wall_layer`](ForbiddenGaps/SeriesBlocks.lean#L42) | PCQ |
| [`ComponentSeries.truncation`](ForbiddenGaps/SeriesBlocks.lean#L49) | PCQ |
| [`ComponentSeries.block_zero`](ForbiddenGaps/SeriesBlocks.lean#L58) | PCQ |
| [`ComponentSeries.block_succ`](ForbiddenGaps/SeriesBlocks.lean#L63) | PCQ |
| [`ComponentSeries.telescope`](ForbiddenGaps/SeriesBlocks.lean#L69) | PCQ |
| [`ComponentSeries.block_late`](ForbiddenGaps/SeriesBlocks.lean#L78) | PCQ |
| [`ComponentSeries.product_local`](ForbiddenGaps/SeriesBlocks.lean#L82) | PCQ |
| [`ComponentSeries.jam_identity`](ForbiddenGaps/SeriesBlocks.lean#L91) | PCQ |
| [`ComponentSeries.factor`](ForbiddenGaps/SeriesBlocks.lean#L98) | PCQ |
| [`ComponentSeries.jam_alternative`](ForbiddenGaps/SeriesBlocks.lean#L104) | PCQ |

## ComponentGF

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.geometric_inv`](ForbiddenGaps/ComponentGF.lean#L16) | PCQ |
| [`ComponentSeries.q_unit`](ForbiddenGaps/ComponentGF.lean#L21) | PCQ |
| [`ComponentSeries.f_unit`](ForbiddenGaps/ComponentGF.lean#L25) | PCQ |
| [`ComponentSeries.jam_closed`](ForbiddenGaps/ComponentGF.lean#L29) | PCQ |
| [`ComponentSeries.jam_closed_f`](ForbiddenGaps/ComponentGF.lean#L35) | PCQ |
| [`ComponentSeries.numerator`](ForbiddenGaps/ComponentGF.lean#L41) | PCQ |
| [`ComponentSeries.dropX_mul`](ForbiddenGaps/ComponentGF.lean#L50) | PCQ |
| [`ComponentSeries.exact_division`](ForbiddenGaps/ComponentGF.lean#L56) | PCQ |
| [`ComponentSeries.generating_function`](ForbiddenGaps/ComponentGF.lean#L62) | PCQ |
| [`ComponentSeries.generating_function_f`](ForbiddenGaps/ComponentGF.lean#L69) | PCQ |
| [`ComponentSeries.corollary_1_2`](ForbiddenGaps/ComponentGF.lean#L77) | PCQ |
| [`ComponentSeries.fixed_coefficients`](ForbiddenGaps/ComponentGF.lean#L85) | PCQ |

## LengthMaximum

| Declaration | Axioms |
|---|---|
| [`ContentGrowth.in_triangle`](ForbiddenGaps/LengthMaximum.lean#L22) | PCQ |
| [`ContentGrowth.triangle_nonempty`](ForbiddenGaps/LengthMaximum.lean#L27) | PCQ |
| [`ContentGrowth.le_peak`](ForbiddenGaps/LengthMaximum.lean#L35) | PCQ |
| [`ContentGrowth.attained`](ForbiddenGaps/LengthMaximum.lean#L42) | PCQ |
| [`ContentGrowth.peak_correct`](ForbiddenGaps/LengthMaximum.lean#L51) | PCQ |
| [`ContentGrowth.count_contents`](ForbiddenGaps/LengthMaximum.lean#L61) | PCQ |
| [`ContentGrowth.at_least_one`](ForbiddenGaps/LengthMaximum.lean#L69) | PCQ |
| [`ContentGrowth.total_lower`](ForbiddenGaps/LengthMaximum.lean#L74) | PCQ |
| [`ContentGrowth.total_le_contents_peak`](ForbiddenGaps/LengthMaximum.lean#L79) | PCQ |
| [`ContentGrowth.peak_le_total`](ForbiddenGaps/LengthMaximum.lean#L93) | PCQ |

## ExponentialBounds

| Declaration | Axioms |
|---|---|
| [`ContentGrowth.alphabet_size`](ForbiddenGaps/ExponentialBounds.lean#L15) | PQ |
| [`ContentGrowth.words_size`](ForbiddenGaps/ExponentialBounds.lean#L20) | PCQ |
| [`ContentGrowth.total_upper`](ForbiddenGaps/ExponentialBounds.lean#L38) | PCQ |
| [`ContentGrowth.central_lower`](ForbiddenGaps/ExponentialBounds.lean#L51) | PCQ |
| [`ContentGrowth.padded_lower`](ForbiddenGaps/ExponentialBounds.lean#L61) | PCQ |
| [`ContentGrowth.peak_central`](ForbiddenGaps/ExponentialBounds.lean#L77) | PCQ |
| [`ContentGrowth.exponential`](ForbiddenGaps/ExponentialBounds.lean#L92) | PCQ |
| [`ContentGrowth.unbounded`](ForbiddenGaps/ExponentialBounds.lean#L98) | PCQ |

## FiniteDichotomy

| Declaration | Axioms |
|---|---|
| [`ContentGrowth.isolated_iff`](ForbiddenGaps/FiniteDichotomy.lean#L15) | PQ |
| [`ContentGrowth.beta_finite`](ForbiddenGaps/FiniteDichotomy.lean#L26) | PCQ |
| [`ContentGrowth.finite_upper`](ForbiddenGaps/FiniteDichotomy.lean#L40) | PCQ |
| [`ContentGrowth.finite_iff`](ForbiddenGaps/FiniteDichotomy.lean#L51) | PCQ |
| [`ContentGrowth.neighbor_test`](ForbiddenGaps/FiniteDichotomy.lean#L59) | PCQ |
| [`ContentGrowth.corollary_1_3c`](ForbiddenGaps/FiniteDichotomy.lean#L65) | PCQ |

## PeriodicGaps

| Declaration | Axioms |
|---|---|
| [`ContentGrowth.zero_allowed`](ForbiddenGaps/PeriodicGaps.lean#L17) | P |
| [`ContentGrowth.thirds_infinite`](ForbiddenGaps/PeriodicGaps.lean#L21) | PCQ |
| [`ContentGrowth.thirds_no_iso`](ForbiddenGaps/PeriodicGaps.lean#L31) | PQ |
| [`ContentGrowth.thirds_start`](ForbiddenGaps/PeriodicGaps.lean#L39) | PCQ |
| [`ContentGrowth.thirds_starts_size`](ForbiddenGaps/PeriodicGaps.lean#L44) | PCQ |
| [`ContentGrowth.thirds_beta`](ForbiddenGaps/PeriodicGaps.lean#L59) | PCQ |
| [`ContentGrowth.thirds_number`](ForbiddenGaps/PeriodicGaps.lean#L64) | PCQ |
| [`ContentGrowth.thirds_upper`](ForbiddenGaps/PeriodicGaps.lean#L70) | PCQ |
| [`ContentGrowth.thirds_peak`](ForbiddenGaps/PeriodicGaps.lean#L77) | PCQ |
| [`ContentGrowth.thirds_unbounded`](ForbiddenGaps/PeriodicGaps.lean#L94) | PCQ |
| [`ContentGrowth.corollary_1_3d`](ForbiddenGaps/PeriodicGaps.lean#L103) | PCQ |

## SeriesRecurrence

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.coeff_f`](ForbiddenGaps/SeriesRecurrence.lean#L17) | PCQ |
| [`ComponentSeries.f_zero`](ForbiddenGaps/SeriesRecurrence.lean#L23) | PCQ |
| [`ComponentSeries.f_support`](ForbiddenGaps/SeriesRecurrence.lean#L27) | PCQ |
| [`ComponentSeries.f_binary`](ForbiddenGaps/SeriesRecurrence.lean#L51) | PCQ |
| [`ComponentSeries.renewal`](ForbiddenGaps/SeriesRecurrence.lean#L59) | PCQ |
| [`ComponentSeries.jams_zero`](ForbiddenGaps/SeriesRecurrence.lean#L66) | PCQ |
| [`ComponentSeries.jam_recurrence`](ForbiddenGaps/SeriesRecurrence.lean#L71) | PCQ |

## RealGapSeries

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.term_nonneg`](ForbiddenGaps/RealGapSeries.lean#L29) | PCQ |
| [`ComponentSeries.term_bound`](ForbiddenGaps/RealGapSeries.lean#L33) | PCQ |
| [`ComponentSeries.real_summable`](ForbiddenGaps/RealGapSeries.lean#L43) | PCQ |
| [`ComponentSeries.realL_continuous`](ForbiddenGaps/RealGapSeries.lean#L49) | PCQ |
| [`ComponentSeries.realF_continuous`](ForbiddenGaps/RealGapSeries.lean#L57) | PCQ |
| [`ComponentSeries.realF_zero`](ForbiddenGaps/RealGapSeries.lean#L62) | PCQ |
| [`ComponentSeries.realL_nonneg`](ForbiddenGaps/RealGapSeries.lean#L66) | PCQ |
| [`ComponentSeries.realL_mono`](ForbiddenGaps/RealGapSeries.lean#L70) | PCQ |
| [`ComponentSeries.realF_strict`](ForbiddenGaps/RealGapSeries.lean#L78) | PCQ |
| [`ComponentSeries.monomial_le`](ForbiddenGaps/RealGapSeries.lean#L84) | PCQ |

## PositiveRoot

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.one_gap_root`](ForbiddenGaps/PositiveRoot.lean#L17) | PCQ |
| [`ComponentSeries.bracket`](ForbiddenGaps/PositiveRoot.lean#L29) | PCQ |
| [`ComponentSeries.root_exists`](ForbiddenGaps/PositiveRoot.lean#L39) | PCQ |
| [`ComponentSeries.root_iff`](ForbiddenGaps/PositiveRoot.lean#L52) | PCQ |
| [`ComponentSeries.positive_root`](ForbiddenGaps/PositiveRoot.lean#L58) | PCQ |

## DiskRoot

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.radial_term`](ForbiddenGaps/DiskRoot.lean#L28) | PCQ |
| [`ComponentSeries.complex_abs_summable`](ForbiddenGaps/DiskRoot.lean#L34) | PCQ |
| [`ComponentSeries.complex_summable`](ForbiddenGaps/DiskRoot.lean#L40) | PCQ |
| [`ComponentSeries.radial_bound`](ForbiddenGaps/DiskRoot.lean#L45) | PCQ |
| [`ComponentSeries.complexF_real`](ForbiddenGaps/DiskRoot.lean#L52) | PCQ |
| [`ComponentSeries.tangent_disks`](ForbiddenGaps/DiskRoot.lean#L57) | PCQ |
| [`ComponentSeries.disk_unique`](ForbiddenGaps/DiskRoot.lean#L67) | PCQ |
| [`ComponentSeries.dominant_root`](ForbiddenGaps/DiskRoot.lean#L79) | PCQ |

## RootExample

| Declaration | Axioms |
|---|---|
| [`ComponentSeries.iso_twoFour`](ForbiddenGaps/RootExample.lean#L18) | PCQ |
| [`ComponentSeries.realL_twoFour`](ForbiddenGaps/RootExample.lean#L23) | PCQ |
| [`ComponentSeries.realF_twoFour`](ForbiddenGaps/RootExample.lean#L30) | PCQ |
| [`ComponentSeries.root_interval`](ForbiddenGaps/RootExample.lean#L34) | PCQ |
| [`ComponentSeries.reciprocal_interval`](ForbiddenGaps/RootExample.lean#L51) | PCQ |

## ScalarEvaluation

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.Evaluates.unique`](ForbiddenGaps/ScalarEvaluation.lean#L28) | PCQ |
| [`ComponentAnalysis.Evaluates.add`](ForbiddenGaps/ScalarEvaluation.lean#L32) | PCQ |
| [`ComponentAnalysis.Evaluates.sub`](ForbiddenGaps/ScalarEvaluation.lean#L38) | PCQ |
| [`ComponentAnalysis.convolution_term`](ForbiddenGaps/ScalarEvaluation.lean#L45) | PCQ |
| [`ComponentAnalysis.Evaluates.mul`](ForbiddenGaps/ScalarEvaluation.lean#L58) | PCQ |
| [`ComponentAnalysis.eval_one`](ForbiddenGaps/ScalarEvaluation.lean#L67) | PCQ |
| [`ComponentAnalysis.Evaluates.pow`](ForbiddenGaps/ScalarEvaluation.lean#L75) | PCQ |
| [`ComponentAnalysis.eval_X`](ForbiddenGaps/ScalarEvaluation.lean#L82) | PCQ |
| [`ComponentAnalysis.eval_series`](ForbiddenGaps/ScalarEvaluation.lean#L91) | PCQ |

## WeightFunctions

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.scalar_sum`](ForbiddenGaps/WeightFunctions.lean#L29) | PCQ |
| [`ComponentAnalysis.radius_one`](ForbiddenGaps/WeightFunctions.lean#L34) | PCQ |
| [`ComponentAnalysis.diff_value`](ForbiddenGaps/WeightFunctions.lean#L45) | PCQ |
| [`ComponentAnalysis.indicator_eval`](ForbiddenGaps/WeightFunctions.lean#L60) | PCQ |
| [`ComponentAnalysis.atom_le`](ForbiddenGaps/WeightFunctions.lean#L71) | PCQ |
| [`ComponentAnalysis.wallAtom_le`](ForbiddenGaps/WeightFunctions.lean#L76) | PCQ |
| [`ComponentAnalysis.diff_L`](ForbiddenGaps/WeightFunctions.lean#L81) | PCQ |
| [`ComponentAnalysis.diff_F`](ForbiddenGaps/WeightFunctions.lean#L86) | PCQ |
| [`ComponentAnalysis.eval_G`](ForbiddenGaps/WeightFunctions.lean#L91) | PCQ |
| [`ComponentAnalysis.eval_f`](ForbiddenGaps/WeightFunctions.lean#L97) | PCQ |

## LengthEvaluation

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.one_sub_ne`](ForbiddenGaps/LengthEvaluation.lean#L28) | PCQ |
| [`ComponentAnalysis.diff_regular`](ForbiddenGaps/LengthEvaluation.lean#L34) | PCQ |
| [`ComponentAnalysis.diff_numerator`](ForbiddenGaps/LengthEvaluation.lean#L41) | PCQ |
| [`ComponentAnalysis.eval_base`](ForbiddenGaps/LengthEvaluation.lean#L47) | PCQ |
| [`ComponentAnalysis.eval_counts`](ForbiddenGaps/LengthEvaluation.lean#L52) | PCQ |
| [`ComponentAnalysis.cleared_identity`](ForbiddenGaps/LengthEvaluation.lean#L65) | PCQ |

## SimpleRoot

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.nonlinear_mono`](ForbiddenGaps/SimpleRoot.lean#L18) | PCQ |
| [`ComponentAnalysis.real_derivative`](ForbiddenGaps/SimpleRoot.lean#L26) | PCQ |
| [`ComponentAnalysis.derivative_cast`](ForbiddenGaps/SimpleRoot.lean#L35) | PCQ |
| [`ComponentAnalysis.derivative_lower`](ForbiddenGaps/SimpleRoot.lean#L45) | PCQ |
| [`ComponentAnalysis.simple_zero`](ForbiddenGaps/SimpleRoot.lean#L55) | PCQ |

## RootNeighborhood

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.cast_root`](ForbiddenGaps/RootNeighborhood.lean#L22) | PCQ |
| [`ComponentAnalysis.slope_identity`](ForbiddenGaps/RootNeighborhood.lean#L26) | PCQ |
| [`ComponentAnalysis.slope_diff`](ForbiddenGaps/RootNeighborhood.lean#L32) | PCQ |
| [`ComponentAnalysis.slope_nonzero`](ForbiddenGaps/RootNeighborhood.lean#L43) | PCQ |
| [`ComponentAnalysis.slope_open`](ForbiddenGaps/RootNeighborhood.lean#L54) | PCQ |
| [`ComponentAnalysis.larger_disk`](ForbiddenGaps/RootNeighborhood.lean#L64) | PCQ |

## PoleCoefficient

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.leading_pos`](ForbiddenGaps/PoleCoefficient.lean#L26) | PCQ |
| [`ComponentAnalysis.L_at_root`](ForbiddenGaps/PoleCoefficient.lean#L31) | PCQ |
| [`ComponentAnalysis.quotient_at_root`](ForbiddenGaps/PoleCoefficient.lean#L40) | PCQ |
| [`ComponentAnalysis.quotient_ne_zero`](ForbiddenGaps/PoleCoefficient.lean#L55) | PCQ |

## PoleRemainder

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.quotient_diff`](ForbiddenGaps/PoleRemainder.lean#L23) | PCQ |
| [`ComponentAnalysis.remainder_diff`](ForbiddenGaps/PoleRemainder.lean#L35) | PCQ |
| [`ComponentAnalysis.quotient_local`](ForbiddenGaps/PoleRemainder.lean#L47) | PCQ |
| [`ComponentAnalysis.local_subtraction`](ForbiddenGaps/PoleRemainder.lean#L57) | PCQ |

## CoefficientTransfer

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.local_expansion`](ForbiddenGaps/CoefficientTransfer.lean#L22) | PCQ |
| [`ComponentAnalysis.extend_expansion`](ForbiddenGaps/CoefficientTransfer.lean#L45) | PCQ |
| [`ComponentAnalysis.weighted_summable`](ForbiddenGaps/CoefficientTransfer.lean#L56) | PCQ |
| [`ComponentAnalysis.weighted_bound`](ForbiddenGaps/CoefficientTransfer.lean#L67) | PCQ |
| [`ComponentAnalysis.weighted_zero`](ForbiddenGaps/CoefficientTransfer.lean#L77) | PCQ |

## LengthError

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.pole_sum`](ForbiddenGaps/LengthError.lean#L24) | PCQ |
| [`ComponentAnalysis.error_sum`](ForbiddenGaps/LengthError.lean#L36) | PCQ |
| [`ComponentAnalysis.error_expansion`](ForbiddenGaps/LengthError.lean#L45) | PCQ |
| [`ComponentAnalysis.error_radius`](ForbiddenGaps/LengthError.lean#L54) | PCQ |
| [`ComponentAnalysis.exponential_error`](ForbiddenGaps/LengthError.lean#L64) | PCQ |

## LengthAsymptotic

| Declaration | Axioms |
|---|---|
| [`ComponentAnalysis.normalized_limit`](ForbiddenGaps/LengthAsymptotic.lean#L20) | PCQ |
| [`ComponentAnalysis.ratio_limit`](ForbiddenGaps/LengthAsymptotic.lean#L32) | PCQ |
| [`ComponentAnalysis.equivalent`](ForbiddenGaps/LengthAsymptotic.lean#L45) | PCQ |
| [`ComponentAnalysis.asymptotic`](ForbiddenGaps/LengthAsymptotic.lean#L54) | PCQ |
| [`ComponentAnalysis.graph_asymptotic`](ForbiddenGaps/LengthAsymptotic.lean#L70) | PCQ |
| [`ComponentAnalysis.corollary_1_3b`](ForbiddenGaps/LengthAsymptotic.lean#L81) | PCQ |

## WalkGraph

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.exchange_iff`](ForbiddenGaps/WalkGraph.lean#L54) | – |
| [`NeutralWalk.Exchange.back`](ForbiddenGaps/WalkGraph.lean#L69) | – |
| [`NeutralWalk.Exchange.frame`](ForbiddenGaps/WalkGraph.lean#L75) | P |
| [`NeutralWalk.Path.ends`](ForbiddenGaps/WalkGraph.lean#L81) | – |
| [`NeutralWalk.Path.back`](ForbiddenGaps/WalkGraph.lean#L88) | – |
| [`NeutralWalk.Path.perm`](ForbiddenGaps/WalkGraph.lean#L95) | – |
| [`NeutralWalk.Path.frame`](ForbiddenGaps/WalkGraph.lean#L105) | P |
| [`NeutralWalk.reorder`](ForbiddenGaps/WalkGraph.lean#L115) | PCQ |
| [`NeutralWalk.from_right`](ForbiddenGaps/WalkGraph.lean#L130) | P |

## WalkFactors

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.entry`](ForbiddenGaps/WalkFactors.lean#L27) | PCQ |
| [`NeutralWalk.legal_cons`](ForbiddenGaps/WalkFactors.lean#L42) | PCQ |
| [`NeutralWalk.empty_ok`](ForbiddenGaps/WalkFactors.lean#L56) | PCQ |
| [`NeutralWalk.Legal.tail`](ForbiddenGaps/WalkFactors.lean#L62) | PCQ |
| [`NeutralWalk.Legal.left`](ForbiddenGaps/WalkFactors.lean#L66) | P |
| [`NeutralWalk.Legal.right`](ForbiddenGaps/WalkFactors.lean#L71) | PCQ |
| [`NeutralWalk.front_cut`](ForbiddenGaps/WalkFactors.lean#L77) | P |
| [`NeutralWalk.cut`](ForbiddenGaps/WalkFactors.lean#L84) | PCQ |
| [`NeutralWalk.Path.onRight`](ForbiddenGaps/WalkFactors.lean#L91) | PCQ |
| [`NeutralWalk.Path.onLeft`](ForbiddenGaps/WalkFactors.lean#L98) | PCQ |
| [`NeutralWalk.prefix_free`](ForbiddenGaps/WalkFactors.lean#L103) | PCQ |
| [`NeutralWalk.front_append`](ForbiddenGaps/WalkFactors.lean#L113) | PCQ |
| [`NeutralWalk.suffix_free`](ForbiddenGaps/WalkFactors.lean#L131) | PCQ |
| [`NeutralWalk.add_left`](ForbiddenGaps/WalkFactors.lean#L153) | PCQ |
| [`NeutralWalk.add_right`](ForbiddenGaps/WalkFactors.lean#L157) | PCQ |
| [`NeutralWalk.packed`](ForbiddenGaps/WalkFactors.lean#L161) | P |

## WalkFront

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.free_side`](ForbiddenGaps/WalkFront.lean#L19) | PCQ |
| [`NeutralWalk.roll`](ForbiddenGaps/WalkFront.lean#L27) | PCQ |
| [`NeutralWalk.pass`](ForbiddenGaps/WalkFront.lean#L43) | PCQ |
| [`NeutralWalk.rightward`](ForbiddenGaps/WalkFront.lean#L53) | PCQ |
| [`NeutralWalk.leftward`](ForbiddenGaps/WalkFront.lean#L66) | PCQ |
| [`NeutralWalk.contact`](ForbiddenGaps/WalkFront.lean#L79) | PCQ |
| [`NeutralWalk.bypass`](ForbiddenGaps/WalkFront.lean#L87) | PCQ |
| [`NeutralWalk.expose`](ForbiddenGaps/WalkFront.lean#L101) | PCQ |
| [`NeutralWalk.bring_aux`](ForbiddenGaps/WalkFront.lean#L118) | PCQ |
| [`NeutralWalk.bring`](ForbiddenGaps/WalkFront.lean#L136) | PCQ |

## WalkSweep

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.Ordered.legal`](ForbiddenGaps/WalkSweep.lean#L27) | PCQ |
| [`NeutralWalk.ordered_insert`](ForbiddenGaps/WalkSweep.lean#L38) | PQ |
| [`NeutralWalk.sink`](ForbiddenGaps/WalkSweep.lean#L48) | PCQ |
| [`NeutralWalk.arrange`](ForbiddenGaps/WalkSweep.lean#L69) | PCQ |
| [`NeutralWalk.shift`](ForbiddenGaps/WalkSweep.lean#L93) | PCQ |
| [`NeutralWalk.shuffle`](ForbiddenGaps/WalkSweep.lean#L112) | PCQ |
| [`NeutralWalk.Path.withHole`](ForbiddenGaps/WalkSweep.lean#L120) | PCQ |
| [`NeutralWalk.sweep`](ForbiddenGaps/WalkSweep.lean#L128) | PCQ |
| [`NeutralWalk.normalize`](ForbiddenGaps/WalkSweep.lean#L151) | PCQ |
| [`NeutralWalk.cancel_holes`](ForbiddenGaps/WalkSweep.lean#L159) | P |
| [`NeutralWalk.connected`](ForbiddenGaps/WalkSweep.lean#L176) | PCQ |

## WalkBlocks

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.barrier_zero`](ForbiddenGaps/WalkBlocks.lean#L31) | P |
| [`NeutralWalk.markers_count`](ForbiddenGaps/WalkBlocks.lean#L44) | P |
| [`NeutralWalk.begins`](ForbiddenGaps/WalkBlocks.lean#L69) | – |
| [`NeutralWalk.sep_count`](ForbiddenGaps/WalkBlocks.lean#L74) | – |
| [`NeutralWalk.train_count`](ForbiddenGaps/WalkBlocks.lean#L78) | P |
| [`NeutralWalk.has_marker`](ForbiddenGaps/WalkBlocks.lean#L88) | P |
| [`NeutralWalk.block_legal`](ForbiddenGaps/WalkBlocks.lean#L93) | PCQ |
| [`NeutralWalk.join_legal`](ForbiddenGaps/WalkBlocks.lean#L99) | PCQ |
| [`NeutralWalk.train_legal`](ForbiddenGaps/WalkBlocks.lean#L112) | PCQ |
| [`NeutralWalk.block_unique`](ForbiddenGaps/WalkBlocks.lean#L119) | P |
| [`NeutralWalk.train_unique`](ForbiddenGaps/WalkBlocks.lean#L125) | PCQ |

## WalkObstruction

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.bad_one`](ForbiddenGaps/WalkObstruction.lean#L17) | P |
| [`NeutralWalk.bad_three`](ForbiddenGaps/WalkObstruction.lean#L22) | P |
| [`NeutralWalk.block_step`](ForbiddenGaps/WalkObstruction.lean#L28) | P |
| [`NeutralWalk.separator_step`](ForbiddenGaps/WalkObstruction.lean#L80) | PCQ |
| [`NeutralWalk.Toggle.size`](ForbiddenGaps/WalkObstruction.lean#L103) | P |
| [`NeutralWalk.train_step`](ForbiddenGaps/WalkObstruction.lean#L110) | PCQ |
| [`NeutralWalk.enclosed`](ForbiddenGaps/WalkObstruction.lean#L130) | PCQ |

## WalkComponent

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.sep_eq`](ForbiddenGaps/WalkComponent.lean#L17) | PCQ |
| [`NeutralWalk.toggle_exchange`](ForbiddenGaps/WalkComponent.lean#L23) | PCQ |
| [`NeutralWalk.cube_edges`](ForbiddenGaps/WalkComponent.lean#L38) | PCQ |
| [`NeutralWalk.switch_first`](ForbiddenGaps/WalkComponent.lean#L48) | P |
| [`NeutralWalk.switch_all`](ForbiddenGaps/WalkComponent.lean#L63) | PCQ |
| [`NeutralWalk.component`](ForbiddenGaps/WalkComponent.lean#L89) | PCQ |
| [`NeutralWalk.value_lt`](ForbiddenGaps/WalkComponent.lean#L103) | PQ |
| [`NeutralWalk.value_unique`](ForbiddenGaps/WalkComponent.lean#L111) | PCQ |
| [`NeutralWalk.bits_length`](ForbiddenGaps/WalkComponent.lean#L132) | P |
| [`NeutralWalk.value_bits`](ForbiddenGaps/WalkComponent.lean#L138) | PQ |
| [`NeutralWalk.component_size`](ForbiddenGaps/WalkComponent.lean#L156) | PCQ |

## WalkTheorem

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.content_iff`](ForbiddenGaps/WalkTheorem.lean#L19) | PCQ |
| [`NeutralWalk.gather`](ForbiddenGaps/WalkTheorem.lean#L24) | P |
| [`NeutralWalk.nonempty_content`](ForbiddenGaps/WalkTheorem.lean#L43) | PCQ |
| [`NeutralWalk.positive`](ForbiddenGaps/WalkTheorem.lean#L48) | PQ |
| [`NeutralWalk.separated`](ForbiddenGaps/WalkTheorem.lean#L63) | PCQ |
| [`NeutralWalk.obstruction`](ForbiddenGaps/WalkTheorem.lean#L82) | PCQ |
| [`NeutralWalk.criterion_at`](ForbiddenGaps/WalkTheorem.lean#L102) | PCQ |
| [`NeutralWalk.theorem_5_1`](ForbiddenGaps/WalkTheorem.lean#L120) | PCQ |

## WalkCompatibility

| Declaration | Axioms |
|---|---|
| [`NeutralWalk.swap_iff`](ForbiddenGaps/WalkCompatibility.lean#L18) | P |
| [`NeutralWalk.Path.reach`](ForbiddenGaps/WalkCompatibility.lean#L27) | P |
| [`NeutralWalk.path_iff`](ForbiddenGaps/WalkCompatibility.lean#L35) | P |
| [`NeutralWalk.reach_criterion`](ForbiddenGaps/WalkCompatibility.lean#L44) | PCQ |
| [`NeutralWalk.reach_obstruction`](ForbiddenGaps/WalkCompatibility.lean#L53) | PCQ |
| [`NeutralWalk.reach_component`](ForbiddenGaps/WalkCompatibility.lean#L61) | PCQ |

## EqBins

| Declaration | Axioms |
|---|---|
| [`EqualEnds.good_cons`](ForbiddenGaps/EqBins.lean#L80) | PQ |
| [`EqualEnds.good_cat`](ForbiddenGaps/EqBins.lean#L82) | P |
| [`EqualEnds.good_nil`](ForbiddenGaps/EqBins.lean#L88) | PQ |
| [`EqualEnds.ok_mark`](ForbiddenGaps/EqBins.lean#L90) | – |
| [`EqualEnds.ok_out`](ForbiddenGaps/EqBins.lean#L92) | – |
| [`EqualEnds.load_cat`](ForbiddenGaps/EqBins.lean#L94) | P |
| [`EqualEnds.marks_cat`](ForbiddenGaps/EqBins.lean#L97) | P |
| [`EqualEnds.shape_len`](ForbiddenGaps/EqBins.lean#L101) | P |
| [`EqualEnds.Step.stats`](ForbiddenGaps/EqBins.lean#L103) | PQ |
| [`EqualEnds.Step.frame`](ForbiddenGaps/EqBins.lean#L110) | P |
| [`EqualEnds.Path.ends`](ForbiddenGaps/EqBins.lean#L117) | – |
| [`EqualEnds.Path.stats`](ForbiddenGaps/EqBins.lean#L124) | PQ |
| [`EqualEnds.Path.content`](ForbiddenGaps/EqBins.lean#L132) | PQ |
| [`EqualEnds.Path.back`](ForbiddenGaps/EqBins.lean#L136) | – |
| [`EqualEnds.Path.frame`](ForbiddenGaps/EqBins.lean#L143) | P |
| [`EqualEnds.Path.pre`](ForbiddenGaps/EqBins.lean#L151) | PQ |
| [`EqualEnds.Path.keep`](ForbiddenGaps/EqBins.lean#L154) | PQ |
| [`EqualEnds.Path.post`](ForbiddenGaps/EqBins.lean#L157) | PQ |
| [`EqualEnds.Step.full`](ForbiddenGaps/EqBins.lean#L161) | – |
| [`EqualEnds.Path.full`](ForbiddenGaps/EqBins.lean#L167) | – |

## EqTransfer

| Declaration | Axioms |
|---|---|
| [`EqualEnds.isolated`](ForbiddenGaps/EqTransfer.lean#L21) | – |
| [`EqualEnds.transfer`](ForbiddenGaps/EqTransfer.lean#L31) | PQ |
| [`EqualEnds.drain`](ForbiddenGaps/EqTransfer.lean#L47) | PQ |
| [`EqualEnds.emptyRight`](ForbiddenGaps/EqTransfer.lean#L60) | PQ |
| [`EqualEnds.emptyLeft`](ForbiddenGaps/EqTransfer.lean#L66) | PQ |
| [`EqualEnds.pairLeft`](ForbiddenGaps/EqTransfer.lean#L72) | PQ |
| [`EqualEnds.pairRight`](ForbiddenGaps/EqTransfer.lean#L77) | PQ |

## EqTrapped

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Free.frame`](ForbiddenGaps/EqTrapped.lean#L21) | P |
| [`EqualEnds.Trapped.along`](ForbiddenGaps/EqTrapped.lean#L26) | – |
| [`EqualEnds.Trapped.part`](ForbiddenGaps/EqTrapped.lean#L32) | P |
| [`EqualEnds.Trapped.lock`](ForbiddenGaps/EqTrapped.lean#L40) | – |
| [`EqualEnds.Trapped.single`](ForbiddenGaps/EqTrapped.lean#L44) | – |
| [`EqualEnds.Trapped.outer`](ForbiddenGaps/EqTrapped.lean#L57) | P |
| [`EqualEnds.Step.or_free`](ForbiddenGaps/EqTrapped.lean#L64) | PQ |
| [`EqualEnds.Trapped.onlySlides`](ForbiddenGaps/EqTrapped.lean#L77) | PQ |
| [`EqualEnds.Trapped.separate`](ForbiddenGaps/EqTrapped.lean#L86) | PQ |
| [`EqualEnds.freeZero`](ForbiddenGaps/EqTrapped.lean#L90) | – |
| [`EqualEnds.Trapped.barrier`](ForbiddenGaps/EqTrapped.lean#L102) | PCQ |
| [`EqualEnds.Trapped.wall`](ForbiddenGaps/EqTrapped.lean#L123) | PCQ |

## EqBound

| Declaration | Axioms |
|---|---|
| [`EqualEnds.lower`](ForbiddenGaps/EqBound.lean#L18) | PCQ |
| [`EqualEnds.bookends`](ForbiddenGaps/EqBound.lean#L37) | PQ |
| [`EqualEnds.firstMark`](ForbiddenGaps/EqBound.lean#L47) | P |
| [`EqualEnds.wall_cost`](ForbiddenGaps/EqBound.lean#L58) | PCQ |
| [`EqualEnds.Trapped.cost`](ForbiddenGaps/EqBound.lean#L68) | PCQ |
| [`EqualEnds.Trapped.budget`](ForbiddenGaps/EqBound.lean#L95) | PCQ |

## EqSplit

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Step.localPair`](ForbiddenGaps/EqSplit.lean#L15) | PQ |
| [`EqualEnds.Step.splitAtWall`](ForbiddenGaps/EqSplit.lean#L30) | PQ |
| [`EqualEnds.Path.splitAtWall`](ForbiddenGaps/EqSplit.lean#L63) | PQ |
| [`EqualEnds.noMarkers`](ForbiddenGaps/EqSplit.lean#L79) | PCQ |
| [`EqualEnds.Path.singleton`](ForbiddenGaps/EqSplit.lean#L88) | PQ |
| [`EqualEnds.lockedOne`](ForbiddenGaps/EqSplit.lean#L97) | PCQ |
| [`EqualEnds.lockJoin`](ForbiddenGaps/EqSplit.lean#L106) | PCQ |
| [`EqualEnds.Iso.rigid`](ForbiddenGaps/EqSplit.lean#L119) | PCQ |

## EqPattern

| Declaration | Axioms |
|---|---|
| [`EqualEnds.bars_flags`](ForbiddenGaps/EqPattern.lean#L19) | PQ |
| [`EqualEnds.bars_cost`](ForbiddenGaps/EqPattern.lean#L28) | PCQ |
| [`EqualEnds.bars_trapped`](ForbiddenGaps/EqPattern.lean#L38) | PCQ |
| [`EqualEnds.spare_stats`](ForbiddenGaps/EqPattern.lean#L49) | PCQ |
| [`EqualEnds.Budget.realize`](ForbiddenGaps/EqPattern.lean#L61) | PCQ |
| [`EqualEnds.trapped_iff`](ForbiddenGaps/EqPattern.lean#L80) | PCQ |
| [`EqualEnds.two_walls`](ForbiddenGaps/EqPattern.lean#L89) | PCQ |

## EqMobile

| Declaration | Axioms |
|---|---|
| [`EqualEnds.pass`](ForbiddenGaps/EqMobile.lean#L19) | PQ |
| [`EqualEnds.carry`](ForbiddenGaps/EqMobile.lean#L24) | PQ |
| [`EqualEnds.Mobile.expose`](ForbiddenGaps/EqMobile.lean#L41) | PCQ |
| [`EqualEnds.takeTokens`](ForbiddenGaps/EqMobile.lean#L59) | PQ |
| [`EqualEnds.merge`](ForbiddenGaps/EqMobile.lean#L72) | PQ |
| [`EqualEnds.push`](ForbiddenGaps/EqMobile.lean#L79) | PQ |

## EqClear

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Settles.before`](ForbiddenGaps/EqClear.lean#L18) | – |
| [`EqualEnds.lastBin`](ForbiddenGaps/EqClear.lean#L23) | P |
| [`EqualEnds.sweep`](ForbiddenGaps/EqClear.lean#L33) | PQ |
| [`EqualEnds.settleTwo`](ForbiddenGaps/EqClear.lean#L54) | PQ |
| [`EqualEnds.blanks`](ForbiddenGaps/EqClear.lean#L74) | P |
| [`EqualEnds.Settles.home`](ForbiddenGaps/EqClear.lean#L91) | PQ |

## EqSweep

| Declaration | Axioms |
|---|---|
| [`EqualEnds.flexibleZeros`](ForbiddenGaps/EqSweep.lean#L14) | PCQ |
| [`EqualEnds.clearOne`](ForbiddenGaps/EqSweep.lean#L22) | PCQ |
| [`EqualEnds.clearShort`](ForbiddenGaps/EqSweep.lean#L50) | PQ |
| [`EqualEnds.Mobile.home`](ForbiddenGaps/EqSweep.lean#L95) | PCQ |
| [`EqualEnds.mobile_connected`](ForbiddenGaps/EqSweep.lean#L112) | PCQ |

## EqFour

| Declaration | Axioms |
|---|---|
| [`EqualEnds.center_ok`](ForbiddenGaps/EqFour.lean#L24) | PQ |
| [`EqualEnds.Four.unpack`](ForbiddenGaps/EqFour.lean#L30) | PQ |
| [`EqualEnds.Four.bound`](ForbiddenGaps/EqFour.lean#L46) | PQ |
| [`EqualEnds.clearL`](ForbiddenGaps/EqFour.lean#L52) | PCQ |
| [`EqualEnds.clearR`](ForbiddenGaps/EqFour.lean#L61) | PCQ |
| [`EqualEnds.cross`](ForbiddenGaps/EqFour.lean#L71) | PQ |
| [`EqualEnds.Four.normalize`](ForbiddenGaps/EqFour.lean#L76) | PCQ |

## EqLine

| Declaration | Axioms |
|---|---|
| [`EqualEnds.pair_of_step`](ForbiddenGaps/EqLine.lean#L27) | P |
| [`EqualEnds.Step.project`](ForbiddenGaps/EqLine.lean#L33) | PQ |
| [`EqualEnds.Path.project`](ForbiddenGaps/EqLine.lean#L68) | PQ |
| [`EqualEnds.middle`](ForbiddenGaps/EqLine.lean#L76) | PCQ |
| [`EqualEnds.Gate.lift`](ForbiddenGaps/EqLine.lean#L89) | PCQ |
| [`EqualEnds.Line.lift`](ForbiddenGaps/EqLine.lean#L102) | PCQ |
| [`EqualEnds.four_iff`](ForbiddenGaps/EqLine.lean#L111) | PCQ |

## EqCut

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Line.cut`](ForbiddenGaps/EqCut.lean#L17) | PCQ |
| [`EqualEnds.Short.cut`](ForbiddenGaps/EqCut.lean#L27) | PCQ |
| [`EqualEnds.toZero`](ForbiddenGaps/EqCut.lean#L42) | PCQ |
| [`EqualEnds.four_cut`](ForbiddenGaps/EqCut.lean#L60) | PCQ |
| [`EqualEnds.emptyFlags`](ForbiddenGaps/EqCut.lean#L74) | PQ |
| [`EqualEnds.home_ok`](ForbiddenGaps/EqCut.lean#L84) | PQ |
| [`EqualEnds.Budget.disconnect`](ForbiddenGaps/EqCut.lean#L99) | PCQ |
| [`EqualEnds.mobile_empty`](ForbiddenGaps/EqCut.lean#L107) | PCQ |

## EqCriterion

| Declaration | Axioms |
|---|---|
| [`EqualEnds.mobile_of_no_budget`](ForbiddenGaps/EqCriterion.lean#L14) | PCQ |
| [`EqualEnds.bin_criterion`](ForbiddenGaps/EqCriterion.lean#L19) | PCQ |
| [`EqualEnds.finite_least`](ForbiddenGaps/EqCriterion.lean#L51) | PCQ |
| [`EqualEnds.thresholds_iff`](ForbiddenGaps/EqCriterion.lean#L64) | PCQ |
| [`EqualEnds.bin_universal`](ForbiddenGaps/EqCriterion.lean#L83) | PCQ |

## EqWords

| Declaration | Axioms |
|---|---|
| [`EqualEnds.legal_iff`](ForbiddenGaps/EqWords.lean#L26) | PCQ |
| [`EqualEnds.reading`](ForbiddenGaps/EqWords.lean#L53) | P |
| [`EqualEnds.legal_rest`](ForbiddenGaps/EqWords.lean#L66) | PCQ |
| [`EqualEnds.legal_code`](ForbiddenGaps/EqWords.lean#L90) | PCQ |
| [`EqualEnds.body_stats`](ForbiddenGaps/EqWords.lean#L94) | PQ |
| [`EqualEnds.code_stats`](ForbiddenGaps/EqWords.lean#L111) | PQ |
| [`EqualEnds.counts_iff`](ForbiddenGaps/EqWords.lean#L124) | PQ |

## EqProject

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Swap.back`](ForbiddenGaps/EqProject.lean#L29) | – |
| [`EqualEnds.Travel.back`](ForbiddenGaps/EqProject.lean#L34) | – |
| [`EqualEnds.travel_iff`](ForbiddenGaps/EqProject.lean#L41) | – |
| [`EqualEnds.Step.touching`](ForbiddenGaps/EqProject.lean#L64) | – |
| [`EqualEnds.extend`](ForbiddenGaps/EqProject.lean#L83) | P |
| [`EqualEnds.Swap.project`](ForbiddenGaps/EqProject.lean#L101) | P |
| [`EqualEnds.Travel.project`](ForbiddenGaps/EqProject.lean#L118) | PCQ |

## EqDecode

| Declaration | Axioms |
|---|---|
| [`EqualEnds.finish_cons`](ForbiddenGaps/EqDecode.lean#L28) | P |
| [`EqualEnds.render_pair`](ForbiddenGaps/EqDecode.lean#L32) | P |
| [`EqualEnds.read_marks`](ForbiddenGaps/EqDecode.lean#L48) | P |
| [`EqualEnds.read_holes`](ForbiddenGaps/EqDecode.lean#L56) | P |
| [`EqualEnds.read_chunk`](ForbiddenGaps/EqDecode.lean#L64) | P |
| [`EqualEnds.read_tail`](ForbiddenGaps/EqDecode.lean#L74) | PQ |
| [`EqualEnds.decode`](ForbiddenGaps/EqDecode.lean#L97) | PQ |
| [`EqualEnds.realize`](ForbiddenGaps/EqDecode.lean#L116) | PCQ |

## EqShuffle

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Shuffle.frame`](ForbiddenGaps/EqShuffle.lean#L24) | P |
| [`EqualEnds.Shuffle.pre`](ForbiddenGaps/EqShuffle.lean#L33) | P |
| [`EqualEnds.same_body`](ForbiddenGaps/EqShuffle.lean#L37) | – |
| [`EqualEnds.Shuffle.code_eq`](ForbiddenGaps/EqShuffle.lean#L47) | – |
| [`EqualEnds.Shuffle.legal`](ForbiddenGaps/EqShuffle.lean#L57) | PCQ |
| [`EqualEnds.Shuffle.travel`](ForbiddenGaps/EqShuffle.lean#L62) | PCQ |
| [`EqualEnds.pastVacancies`](ForbiddenGaps/EqShuffle.lean#L72) | P |
| [`EqualEnds.pastMarkers`](ForbiddenGaps/EqShuffle.lean#L81) | P |
| [`EqualEnds.markerFirst`](ForbiddenGaps/EqShuffle.lean#L90) | P |
| [`EqualEnds.vacancyLast`](ForbiddenGaps/EqShuffle.lean#L96) | P |
| [`EqualEnds.markerLast`](ForbiddenGaps/EqShuffle.lean#L103) | P |
| [`EqualEnds.sortBins`](ForbiddenGaps/EqShuffle.lean#L109) | P |

## EqLift

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Step.words`](ForbiddenGaps/EqLift.lean#L18) | P |
| [`EqualEnds.Path.lift`](ForbiddenGaps/EqLift.lean#L43) | PCQ |
| [`EqualEnds.travel_code`](ForbiddenGaps/EqLift.lean#L60) | PCQ |
| [`EqualEnds.reach_code`](ForbiddenGaps/EqLift.lean#L68) | PCQ |
| [`EqualEnds.trap_code`](ForbiddenGaps/EqLift.lean#L78) | PCQ |

## EqExact

| Declaration | Axioms |
|---|---|
| [`EqualEnds.separated_iff`](ForbiddenGaps/EqExact.lean#L23) | PCQ |
| [`EqualEnds.exact_connectivity`](ForbiddenGaps/EqExact.lean#L35) | PCQ |
| [`EqualEnds.trapped_classes`](ForbiddenGaps/EqExact.lean#L40) | PCQ |
| [`EqualEnds.movable`](ForbiddenGaps/EqExact.lean#L50) | PCQ |
| [`EqualEnds.WordTrap.closed`](ForbiddenGaps/EqExact.lean#L54) | PCQ |
| [`EqualEnds.mobile_words`](ForbiddenGaps/EqExact.lean#L62) | PCQ |
| [`EqualEnds.four_words`](ForbiddenGaps/EqExact.lean#L69) | PCQ |
| [`EqualEnds.deleted`](ForbiddenGaps/EqExact.lean#L76) | PCQ |
| [`EqualEnds.universal`](ForbiddenGaps/EqExact.lean#L88) | PCQ |
| [`EqualEnds.five_letters`](ForbiddenGaps/EqExact.lean#L95) | PCQ |

## EqFamily

| Declaration | Axioms |
|---|---|
| [`EqualEnds.readPure`](ForbiddenGaps/EqFamily.lean#L19) | PCQ |
| [`EqualEnds.readOne`](ForbiddenGaps/EqFamily.lean#L34) | PCQ |
| [`EqualEnds.empty_body`](ForbiddenGaps/EqFamily.lean#L52) | PCQ |
| [`EqualEnds.code_framed`](ForbiddenGaps/EqFamily.lean#L66) | PQ |
| [`EqualEnds.enclosure_read`](ForbiddenGaps/EqFamily.lean#L72) | PCQ |
| [`EqualEnds.lead_run`](ForbiddenGaps/EqFamily.lean#L90) | – |
| [`EqualEnds.framed_injective`](ForbiddenGaps/EqFamily.lean#L98) | – |
| [`EqualEnds.code_family`](ForbiddenGaps/EqFamily.lean#L109) | PQ |
| [`EqualEnds.pocket_read`](ForbiddenGaps/EqFamily.lean#L113) | PCQ |
| [`EqualEnds.family_injective`](ForbiddenGaps/EqFamily.lean#L118) | – |

## EqPocket

| Declaration | Axioms |
|---|---|
| [`EqualEnds.framed_trapped`](ForbiddenGaps/EqPocket.lean#L17) | PCQ |
| [`EqualEnds.framed_vertex`](ForbiddenGaps/EqPocket.lean#L24) | PCQ |
| [`EqualEnds.framed_component`](ForbiddenGaps/EqPocket.lean#L31) | PCQ |
| [`EqualEnds.pocket_trapped`](ForbiddenGaps/EqPocket.lean#L44) | PCQ |
| [`EqualEnds.family_vertex`](ForbiddenGaps/EqPocket.lean#L51) | PCQ |
| [`EqualEnds.pocket_component`](ForbiddenGaps/EqPocket.lean#L57) | PCQ |
| [`EqualEnds.outside_vertex`](ForbiddenGaps/EqPocket.lean#L74) | PCQ |
| [`EqualEnds.pocket_outside`](ForbiddenGaps/EqPocket.lean#L85) | PCQ |

## EqBands

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Band.put_eq`](ForbiddenGaps/EqBands.lean#L35) | P |
| [`EqualEnds.Band.ends`](ForbiddenGaps/EqBands.lean#L39) | PQ |
| [`EqualEnds.Band.self`](ForbiddenGaps/EqBands.lean#L45) | PQ |
| [`EqualEnds.Band.neighbor`](ForbiddenGaps/EqBands.lean#L49) | PQ |
| [`EqualEnds.Band.symm`](ForbiddenGaps/EqBands.lean#L57) | PQ |
| [`EqualEnds.Band.trans`](ForbiddenGaps/EqBands.lean#L63) | PCQ |
| [`EqualEnds.Band.increase`](ForbiddenGaps/EqBands.lean#L71) | PQ |
| [`EqualEnds.Band.decrease`](ForbiddenGaps/EqBands.lean#L75) | PQ |
| [`EqualEnds.Band.fixed`](ForbiddenGaps/EqBands.lean#L83) | PQ |
| [`EqualEnds.Agree.ends`](ForbiddenGaps/EqBands.lean#L93) | PQ |
| [`EqualEnds.Agree.self`](ForbiddenGaps/EqBands.lean#L105) | PQ |
| [`EqualEnds.Agree.symm`](ForbiddenGaps/EqBands.lean#L114) | PQ |
| [`EqualEnds.Agree.trans`](ForbiddenGaps/EqBands.lean#L129) | PCQ |

## EqGradient

| Declaration | Axioms |
|---|---|
| [`EqualEnds.cost_symm`](ForbiddenGaps/EqGradient.lean#L16) | PQ |
| [`EqualEnds.cost_self`](ForbiddenGaps/EqGradient.lean#L26) | PQ |
| [`EqualEnds.Agree.keep`](ForbiddenGaps/EqGradient.lean#L32) | PQ |
| [`EqualEnds.Step.agree`](ForbiddenGaps/EqGradient.lean#L37) | PQ |
| [`EqualEnds.Path.agree`](ForbiddenGaps/EqGradient.lean#L54) | PCQ |
| [`EqualEnds.Step.lipschitz`](ForbiddenGaps/EqGradient.lean#L62) | PCQ |
| [`EqualEnds.Descent.keep`](ForbiddenGaps/EqGradient.lean#L93) | PQ |
| [`EqualEnds.seek`](ForbiddenGaps/EqGradient.lean#L102) | PCQ |
| [`EqualEnds.descent`](ForbiddenGaps/EqGradient.lean#L128) | PCQ |

## EqShortest

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Chain.path`](ForbiddenGaps/EqShortest.lean#L20) | – |
| [`EqualEnds.Chain.back`](ForbiddenGaps/EqShortest.lean#L27) | – |
| [`EqualEnds.descend_chain`](ForbiddenGaps/EqShortest.lean#L35) | PCQ |
| [`EqualEnds.Agree.shortest`](ForbiddenGaps/EqShortest.lean#L46) | PCQ |
| [`EqualEnds.Chain.bound`](ForbiddenGaps/EqShortest.lean#L65) | PCQ |
| [`EqualEnds.slide_classes`](ForbiddenGaps/EqShortest.lean#L73) | PCQ |
| [`EqualEnds.word_slide_classes`](ForbiddenGaps/EqShortest.lean#L77) | PCQ |

## EqBinary

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Length.path`](ForbiddenGaps/EqBinary.lean#L23) | – |
| [`EqualEnds.Length.unrestricted`](ForbiddenGaps/EqBinary.lean#L31) | – |
| [`EqualEnds.marker_count`](ForbiddenGaps/EqBinary.lean#L39) | PQ |
| [`EqualEnds.Shuffle.binary`](ForbiddenGaps/EqBinary.lean#L42) | PCQ |
| [`EqualEnds.binary_render`](ForbiddenGaps/EqBinary.lean#L55) | PCQ |
| [`EqualEnds.binary_swap`](ForbiddenGaps/EqBinary.lean#L59) | PCQ |
| [`EqualEnds.Chain.binary`](ForbiddenGaps/EqBinary.lean#L72) | PCQ |
| [`EqualEnds.binary_iff`](ForbiddenGaps/EqBinary.lean#L83) | PCQ |
| [`EqualEnds.Length.lower`](ForbiddenGaps/EqBinary.lean#L93) | PCQ |
| [`EqualEnds.binary_isometry`](ForbiddenGaps/EqBinary.lean#L113) | PCQ |

## EqLevels

| Declaration | Axioms |
|---|---|
| [`EqualEnds.noRigid`](ForbiddenGaps/EqLevels.lean#L22) | PQ |
| [`EqualEnds.outer_low`](ForbiddenGaps/EqLevels.lean#L34) | P |
| [`EqualEnds.Band.high_eq`](ForbiddenGaps/EqLevels.lean#L38) | PCQ |
| [`EqualEnds.band_of_bit`](ForbiddenGaps/EqLevels.lean#L51) | PCQ |
| [`EqualEnds.Agree.mask_eq`](ForbiddenGaps/EqLevels.lean#L66) | PCQ |
| [`EqualEnds.agree_of_mask`](ForbiddenGaps/EqLevels.lean#L80) | PCQ |
| [`EqualEnds.mask_iff`](ForbiddenGaps/EqLevels.lean#L101) | PCQ |

## EqMasks

| Declaration | Axioms |
|---|---|
| [`EqualEnds.partial_sum_range`](ForbiddenGaps/EqMasks.lean#L26) | P |
| [`EqualEnds.partial_pascal`](ForbiddenGaps/EqMasks.lean#L37) | PQ |
| [`EqualEnds.noTrue`](ForbiddenGaps/EqMasks.lean#L54) | PCQ |
| [`EqualEnds.choices_iff`](ForbiddenGaps/EqMasks.lean#L66) | PCQ |
| [`EqualEnds.nodup_prepend`](ForbiddenGaps/EqMasks.lean#L87) | PQ |
| [`EqualEnds.choices_nodup`](ForbiddenGaps/EqMasks.lean#L96) | PQ |
| [`EqualEnds.choices_length`](ForbiddenGaps/EqMasks.lean#L111) | PQ |
| [`EqualEnds.full_sum`](ForbiddenGaps/EqMasks.lean#L123) | PQ |

## EqCount

| Declaration | Axioms |
|---|---|
| [`EqualEnds.mask_cost`](ForbiddenGaps/EqCount.lean#L21) | PQ |
| [`EqualEnds.label_exists`](ForbiddenGaps/EqCount.lean#L34) | PCQ |
| [`EqualEnds.minimal_spec`](ForbiddenGaps/EqCount.lean#L53) | PCQ |
| [`EqualEnds.label_realize`](ForbiddenGaps/EqCount.lean#L71) | PCQ |
| [`EqualEnds.binary_count`](ForbiddenGaps/EqCount.lean#L106) | PCQ |
| [`EqualEnds.binary_full`](ForbiddenGaps/EqCount.lean#L116) | PCQ |

## EqWindow

| Declaration | Axioms |
|---|---|
| [`EqualEnds.within`](ForbiddenGaps/EqWindow.lean#L20) | PQ |
| [`EqualEnds.limits_exist`](ForbiddenGaps/EqWindow.lean#L31) | PCQ |
| [`EqualEnds.window_exists`](ForbiddenGaps/EqWindow.lean#L54) | PCQ |
| [`EqualEnds.Window.ordered`](ForbiddenGaps/EqWindow.lean#L65) | – |
| [`EqualEnds.Window.bound`](ForbiddenGaps/EqWindow.lean#L71) | PQ |
| [`EqualEnds.Window.fill`](ForbiddenGaps/EqWindow.lean#L85) | PQ |
| [`EqualEnds.Agree.fits`](ForbiddenGaps/EqWindow.lean#L100) | – |
| [`EqualEnds.Fits.agree`](ForbiddenGaps/EqWindow.lean#L111) | PQ |

## EqAttain

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Fits.self`](ForbiddenGaps/EqAttain.lean#L14) | PQ |
| [`EqualEnds.Fits.cat`](ForbiddenGaps/EqAttain.lean#L17) | – |
| [`EqualEnds.Fits.split`](ForbiddenGaps/EqAttain.lean#L23) | – |
| [`EqualEnds.Fits.locate`](ForbiddenGaps/EqAttain.lean#L34) | P |
| [`EqualEnds.marked_band`](ForbiddenGaps/EqAttain.lean#L47) | – |
| [`EqualEnds.load_range`](ForbiddenGaps/EqAttain.lean#L52) | PCQ |
| [`EqualEnds.attainable`](ForbiddenGaps/EqAttain.lean#L66) | PCQ |
| [`EqualEnds.interval_test`](ForbiddenGaps/EqAttain.lean#L97) | PCQ |

## EqCompartments

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Checks.trapped`](ForbiddenGaps/EqCompartments.lean#L20) | PCQ |
| [`EqualEnds.checks_of_trapped`](ForbiddenGaps/EqCompartments.lean#L28) | PCQ |
| [`EqualEnds.word_checks`](ForbiddenGaps/EqCompartments.lean#L47) | PCQ |
| [`EqualEnds.example_two_four`](ForbiddenGaps/EqCompartments.lean#L52) | PCQ |
| [`EqualEnds.example_one`](ForbiddenGaps/EqCompartments.lean#L71) | PCQ |

## EqPacked

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Budget.positive`](ForbiddenGaps/EqPacked.lean#L17) | PQ |
| [`EqualEnds.at_most_two`](ForbiddenGaps/EqPacked.lean#L25) | PCQ |
| [`EqualEnds.no_vacancies`](ForbiddenGaps/EqPacked.lean#L31) | PCQ |
| [`EqualEnds.packed_counts`](ForbiddenGaps/EqPacked.lean#L53) | PQ |
| [`EqualEnds.markers_only`](ForbiddenGaps/EqPacked.lean#L65) | P |
| [`EqualEnds.packed_tail`](ForbiddenGaps/EqPacked.lean#L71) | P |
| [`EqualEnds.packed_ok`](ForbiddenGaps/EqPacked.lean#L85) | PCQ |

## EqWitness

| Declaration | Axioms |
|---|---|
| [`EqualEnds.Trapped.flanked`](ForbiddenGaps/EqWitness.lean#L20) | PCQ |
| [`EqualEnds.flanked_word`](ForbiddenGaps/EqWitness.lean#L45) | PCQ |

## EqMinimum

| Declaration | Axioms |
|---|---|
| [`EqualEnds.shortest_five`](ForbiddenGaps/EqMinimum.lean#L19) | PCQ |
| [`EqualEnds.positive_isolated`](ForbiddenGaps/EqMinimum.lean#L31) | – |
| [`EqualEnds.shortest_positive`](ForbiddenGaps/EqMinimum.lean#L38) | PCQ |
| [`EqualEnds.shortest_exists`](ForbiddenGaps/EqMinimum.lean#L56) | PCQ |
| [`EqualEnds.minimum_two_four`](ForbiddenGaps/EqMinimum.lean#L66) | PCQ |
| [`EqualEnds.minimum_two_three_five`](ForbiddenGaps/EqMinimum.lean#L73) | PCQ |

## PairRows

| Declaration | Axioms |
|---|---|
| [`TwoRules.good_nil`](ForbiddenGaps/PairRows.lean#L89) | PQ |
| [`TwoRules.good_cons`](ForbiddenGaps/PairRows.lean#L91) | PQ |
| [`TwoRules.good_cat`](ForbiddenGaps/PairRows.lean#L93) | P |
| [`TwoRules.load_cat`](ForbiddenGaps/PairRows.lean#L100) | P |
| [`TwoRules.sk_cat`](ForbiddenGaps/PairRows.lean#L103) | P |
| [`TwoRules.allow_put`](ForbiddenGaps/PairRows.lean#L105) | – |
| [`TwoRules.free_of_not`](ForbiddenGaps/PairRows.lean#L108) | PQ |
| [`TwoRules.free_same`](ForbiddenGaps/PairRows.lean#L112) | PQ |
| [`TwoRules.Gap.free.flexible`](ForbiddenGaps/PairRows.lean#L115) | – |
| [`TwoRules.Gap.free.good`](ForbiddenGaps/PairRows.lean#L117) | – |
| [`TwoRules.Contact.zero`](ForbiddenGaps/PairRows.lean#L119) | – |
| [`TwoRules.Contact.good`](ForbiddenGaps/PairRows.lean#L122) | – |

## PairPaths

| Declaration | Axioms |
|---|---|
| [`TwoRules.Step.frame`](ForbiddenGaps/PairPaths.lean#L15) | P |
| [`TwoRules.Path.ends`](ForbiddenGaps/PairPaths.lean#L23) | – |
| [`TwoRules.Path.back`](ForbiddenGaps/PairPaths.lean#L30) | – |
| [`TwoRules.Path.frame`](ForbiddenGaps/PairPaths.lean#L37) | P |
| [`TwoRules.Path.pre`](ForbiddenGaps/PairPaths.lean#L45) | PQ |
| [`TwoRules.Path.keep`](ForbiddenGaps/PairPaths.lean#L48) | PQ |
| [`TwoRules.Path.post`](ForbiddenGaps/PairPaths.lean#L51) | PQ |
| [`TwoRules.Step.full`](ForbiddenGaps/PairPaths.lean#L55) | – |
| [`TwoRules.Path.full`](ForbiddenGaps/PairPaths.lean#L61) | – |
| [`TwoRules.linked_iff`](ForbiddenGaps/PairPaths.lean#L68) | – |
| [`TwoRules.linked_more`](ForbiddenGaps/PairPaths.lean#L81) | PQ |
| [`TwoRules.linked_last`](ForbiddenGaps/PairPaths.lean#L85) | PQ |
| [`TwoRules.linked_nil`](ForbiddenGaps/PairPaths.lean#L89) | – |
| [`TwoRules.linked_context`](ForbiddenGaps/PairPaths.lean#L92) | PQ |
| [`TwoRules.Step.linked`](ForbiddenGaps/PairPaths.lean#L101) | PQ |
| [`TwoRules.Path.linked`](ForbiddenGaps/PairPaths.lean#L114) | PQ |
| [`TwoRules.Step.total`](ForbiddenGaps/PairPaths.lean#L121) | PQ |
| [`TwoRules.Path.total`](ForbiddenGaps/PairPaths.lean#L128) | PQ |
| [`TwoRules.Step.content`](ForbiddenGaps/PairPaths.lean#L135) | P |
| [`TwoRules.Path.content`](ForbiddenGaps/PairPaths.lean#L146) | P |

## PairWords

| Declaration | Axioms |
|---|---|
| [`TwoRules.read_cat`](ForbiddenGaps/PairWords.lean#L44) | P |
| [`TwoRules.read_cons`](ForbiddenGaps/PairWords.lean#L46) | P |
| [`TwoRules.scan_link`](ForbiddenGaps/PairWords.lean#L50) | P |
| [`TwoRules.holes_stats`](ForbiddenGaps/PairWords.lean#L62) | P |
| [`TwoRules.read_scan`](ForbiddenGaps/PairWords.lean#L72) | P |
| [`TwoRules.scan_read`](ForbiddenGaps/PairWords.lean#L86) | P |
| [`TwoRules.entry`](ForbiddenGaps/PairWords.lean#L105) | PCQ |
| [`TwoRules.legal_cons`](ForbiddenGaps/PairWords.lean#L120) | PCQ |
| [`TwoRules.legal_more`](ForbiddenGaps/PairWords.lean#L133) | PCQ |
| [`TwoRules.legal_code`](ForbiddenGaps/PairWords.lean#L149) | PCQ |
| [`TwoRules.legal_read`](ForbiddenGaps/PairWords.lean#L155) | PCQ |

## PairWalk

| Declaration | Axioms |
|---|---|
| [`TwoRules.Swap.pre`](ForbiddenGaps/PairWalk.lean#L31) | – |
| [`TwoRules.Swap.back`](ForbiddenGaps/PairWalk.lean#L36) | – |
| [`TwoRules.swap_iff`](ForbiddenGaps/PairWalk.lean#L41) | – |
| [`TwoRules.Walk.ends`](ForbiddenGaps/PairWalk.lean#L54) | – |
| [`TwoRules.Walk.back`](ForbiddenGaps/PairWalk.lean#L60) | – |
| [`TwoRules.Walk.perm`](ForbiddenGaps/PairWalk.lean#L66) | – |
| [`TwoRules.Step.bumped`](ForbiddenGaps/PairWalk.lean#L80) | – |
| [`TwoRules.Swap.project`](ForbiddenGaps/PairWalk.lean#L93) | P |
| [`TwoRules.Step.read_swap`](ForbiddenGaps/PairWalk.lean#L114) | PQ |
| [`TwoRules.Walk.project`](ForbiddenGaps/PairWalk.lean#L144) | PCQ |
| [`TwoRules.Path.reading`](ForbiddenGaps/PairWalk.lean#L151) | PCQ |
| [`TwoRules.reach_iff`](ForbiddenGaps/PairWalk.lean#L159) | PCQ |

## PairTransfer

| Declaration | Axioms |
|---|---|
| [`TwoRules.transfer`](ForbiddenGaps/PairTransfer.lean#L15) | PQ |
| [`TwoRules.drain`](ForbiddenGaps/PairTransfer.lean#L31) | PQ |
| [`TwoRules.emptyRight`](ForbiddenGaps/PairTransfer.lean#L44) | PQ |
| [`TwoRules.emptyLeft`](ForbiddenGaps/PairTransfer.lean#L50) | PQ |
| [`TwoRules.lower`](ForbiddenGaps/PairTransfer.lean#L56) | PCQ |
| [`TwoRules.minimize`](ForbiddenGaps/PairTransfer.lean#L75) | PCQ |
| [`TwoRules.Optimal.along`](ForbiddenGaps/PairTransfer.lean#L90) | PQ |
| [`TwoRules.Path.enable`](ForbiddenGaps/PairTransfer.lean#L95) | – |
| [`TwoRules.Linked.initial`](ForbiddenGaps/PairTransfer.lean#L101) | PQ |
| [`TwoRules.Optimal.normal`](ForbiddenGaps/PairTransfer.lean#L106) | PCQ |
| [`TwoRules.optimize`](ForbiddenGaps/PairTransfer.lean#L124) | PCQ |

## PairBands

| Declaration | Axioms |
|---|---|
| [`TwoRules.Band.allow_eq`](ForbiddenGaps/PairBands.lean#L15) | P |
| [`TwoRules.Band.self`](ForbiddenGaps/PairBands.lean#L19) | PQ |
| [`TwoRules.Band.neighbor`](ForbiddenGaps/PairBands.lean#L22) | PQ |
| [`TwoRules.Band.symm`](ForbiddenGaps/PairBands.lean#L29) | PQ |
| [`TwoRules.Band.trans`](ForbiddenGaps/PairBands.lean#L34) | PCQ |
| [`TwoRules.Band.le`](ForbiddenGaps/PairBands.lean#L41) | PQ |
| [`TwoRules.Band.unique`](ForbiddenGaps/PairBands.lean#L51) | PQ |
| [`TwoRules.Match.self`](ForbiddenGaps/PairBands.lean#L57) | PQ |
| [`TwoRules.Match.symm`](ForbiddenGaps/PairBands.lean#L62) | PQ |
| [`TwoRules.Match.trans`](ForbiddenGaps/PairBands.lean#L67) | PCQ |
| [`TwoRules.Match.cat`](ForbiddenGaps/PairBands.lean#L72) | – |
| [`TwoRules.Step.matching`](ForbiddenGaps/PairBands.lean#L77) | PQ |
| [`TwoRules.Path.matching`](ForbiddenGaps/PairBands.lean#L86) | PCQ |
| [`TwoRules.Match.sk_eq`](ForbiddenGaps/PairBands.lean#L92) | – |
| [`TwoRules.Match.fixed`](ForbiddenGaps/PairBands.lean#L98) | PQ |
| [`TwoRules.Match.normal_eq`](ForbiddenGaps/PairBands.lean#L108) | PQ |
| [`TwoRules.slides_of_match`](ForbiddenGaps/PairBands.lean#L121) | PCQ |

## PairLow

| Declaration | Axioms |
|---|---|
| [`TwoRules.Band.low`](ForbiddenGaps/PairLow.lean#L20) | PQ |
| [`TwoRules.Band.boundary`](ForbiddenGaps/PairLow.lean#L28) | PQ |
| [`TwoRules.Match.find`](ForbiddenGaps/PairLow.lean#L32) | P |
| [`TwoRules.Match.mobile`](ForbiddenGaps/PairLow.lean#L42) | PQ |
| [`TwoRules.bright_contact`](ForbiddenGaps/PairLow.lean#L51) | – |
| [`TwoRules.Step.cases_low`](ForbiddenGaps/PairLow.lean#L60) | P |
| [`TwoRules.Path.frozen`](ForbiddenGaps/PairLow.lean#L69) | PCQ |
| [`TwoRules.Path.mobile`](ForbiddenGaps/PairLow.lean#L78) | PCQ |
| [`TwoRules.low_zero`](ForbiddenGaps/PairLow.lean#L82) | – |
| [`TwoRules.Normal.positive`](ForbiddenGaps/PairLow.lean#L90) | PCQ |
| [`TwoRules.Linked.head`](ForbiddenGaps/PairLow.lean#L97) | – |
| [`TwoRules.Linked.near`](ForbiddenGaps/PairLow.lean#L99) | P |
| [`TwoRules.Linked.final`](ForbiddenGaps/PairLow.lean#L112) | P |
| [`TwoRules.last_gap`](ForbiddenGaps/PairLow.lean#L124) | – |

## PairPeak

| Declaration | Axioms |
|---|---|
| [`TwoRules.after_first`](ForbiddenGaps/PairPeak.lean#L16) | P |
| [`TwoRules.Optimal.boundary`](ForbiddenGaps/PairPeak.lean#L27) | PCQ |
| [`TwoRules.left_change`](ForbiddenGaps/PairPeak.lean#L33) | PQ |
| [`TwoRules.right_change`](ForbiddenGaps/PairPeak.lean#L38) | PQ |
| [`TwoRules.Optimal.turn`](ForbiddenGaps/PairPeak.lean#L43) | PCQ |
| [`TwoRules.Optimal.next_zero`](ForbiddenGaps/PairPeak.lean#L69) | PCQ |
| [`TwoRules.Optimal.prev_zero`](ForbiddenGaps/PairPeak.lean#L79) | PCQ |
| [`TwoRules.Linked.around`](ForbiddenGaps/PairPeak.lean#L90) | PQ |

## PairSpread

| Declaration | Axioms |
|---|---|
| [`TwoRules.Optimal.right`](ForbiddenGaps/PairSpread.lean#L15) | PCQ |
| [`TwoRules.Optimal.left`](ForbiddenGaps/PairSpread.lean#L44) | PCQ |
| [`TwoRules.Linked.first_not`](ForbiddenGaps/PairSpread.lean#L75) | P |
| [`TwoRules.Optimal.packed`](ForbiddenGaps/PairSpread.lean#L82) | PCQ |
| [`TwoRules.to_packed`](ForbiddenGaps/PairSpread.lean#L110) | PCQ |

## PairPacking

| Declaration | Axioms |
|---|---|
| [`TwoRules.sk_read`](ForbiddenGaps/PairPacking.lean#L16) | P |
| [`TwoRules.count_read`](ForbiddenGaps/PairPacking.lean#L27) | PQ |
| [`TwoRules.stats`](ForbiddenGaps/PairPacking.lean#L36) | PQ |
| [`TwoRules.read_empty`](ForbiddenGaps/PairPacking.lean#L43) | PCQ |
| [`TwoRules.read_packed`](ForbiddenGaps/PairPacking.lean#L53) | PCQ |
| [`TwoRules.packed_legal`](ForbiddenGaps/PairPacking.lean#L63) | PCQ |
| [`TwoRules.packed_permute`](ForbiddenGaps/PairPacking.lean#L76) | PCQ |
| [`TwoRules.mobile_pack`](ForbiddenGaps/PairPacking.lean#L92) | PCQ |
| [`TwoRules.mobile_reach`](ForbiddenGaps/PairPacking.lean#L100) | PCQ |

## PairTheorem

| Declaration | Axioms |
|---|---|
| [`TwoRules.flex_of_no`](ForbiddenGaps/PairTheorem.lean#L19) | PCQ |
| [`TwoRules.fluid_of_no`](ForbiddenGaps/PairTheorem.lean#L31) | PCQ |
| [`TwoRules.high_iff`](ForbiddenGaps/PairTheorem.lean#L48) | PCQ |
| [`TwoRules.classify`](ForbiddenGaps/PairTheorem.lean#L62) | PCQ |
| [`TwoRules.two_sided`](ForbiddenGaps/PairTheorem.lean#L78) | PCQ |

## PairOne

| Declaration | Axioms |
|---|---|
| [`TwoRules.nonbond`](ForbiddenGaps/PairOne.lean#L28) | P |
| [`TwoRules.Bond.allowance`](ForbiddenGaps/PairOne.lean#L31) | P |
| [`TwoRules.hard_iff`](ForbiddenGaps/PairOne.lean#L34) | PCQ |
| [`TwoRules.Linked.rest`](ForbiddenGaps/PairOne.lean#L50) | P |
| [`TwoRules.Linked.uncons`](ForbiddenGaps/PairOne.lean#L59) | – |
| [`TwoRules.shape_sk`](ForbiddenGaps/PairOne.lean#L67) | PQ |
| [`TwoRules.startsR`](ForbiddenGaps/PairOne.lean#L72) | P |
| [`TwoRules.endsL`](ForbiddenGaps/PairOne.lean#L75) | P |
| [`TwoRules.sortRL`](ForbiddenGaps/PairOne.lean#L78) | PQ |

## PairBypass

| Declaration | Axioms |
|---|---|
| [`TwoRules.immediate`](ForbiddenGaps/PairBypass.lean#L19) | PQ |
| [`TwoRules.bypass_end`](ForbiddenGaps/PairBypass.lean#L25) | PQ |
| [`TwoRules.bypass`](ForbiddenGaps/PairBypass.lean#L38) | PQ |

## PairEscape

| Declaration | Axioms |
|---|---|
| [`TwoRules.past_flex`](ForbiddenGaps/PairEscape.lean#L18) | PQ |
| [`TwoRules.evacuate`](ForbiddenGaps/PairEscape.lean#L28) | PCQ |

## PairMirror

| Declaration | Axioms |
|---|---|
| [`TwoRules.turn_twice`](ForbiddenGaps/PairMirror.lean#L24) | P |
| [`TwoRules.mirror_cat`](ForbiddenGaps/PairMirror.lean#L27) | P |
| [`TwoRules.mirror_head`](ForbiddenGaps/PairMirror.lean#L30) | P |
| [`TwoRules.mirror_mirror`](ForbiddenGaps/PairMirror.lean#L33) | P |
| [`TwoRules.turn_ok`](ForbiddenGaps/PairMirror.lean#L36) | – |
| [`TwoRules.turn_bond`](ForbiddenGaps/PairMirror.lean#L39) | P |
| [`TwoRules.turn_hard`](ForbiddenGaps/PairMirror.lean#L42) | PCQ |
| [`TwoRules.Good.mirror_ok`](ForbiddenGaps/PairMirror.lean#L46) | PQ |
| [`TwoRules.Step.mirror_step`](ForbiddenGaps/PairMirror.lean#L51) | P |
| [`TwoRules.Path.reflect`](ForbiddenGaps/PairMirror.lean#L61) | PQ |
| [`TwoRules.Linked.rejoin`](ForbiddenGaps/PairMirror.lean#L69) | P |
| [`TwoRules.Linked.reflected`](ForbiddenGaps/PairMirror.lean#L86) | P |
| [`TwoRules.shape_mirror`](ForbiddenGaps/PairMirror.lean#L89) | P |

## PairMinimum

| Declaration | Axioms |
|---|---|
| [`TwoRules.drop_one`](ForbiddenGaps/PairMinimum.lean#L23) | PQ |
| [`TwoRules.least_exists`](ForbiddenGaps/PairMinimum.lean#L32) | PCQ |
| [`TwoRules.Least.still`](ForbiddenGaps/PairMinimum.lean#L37) | PQ |
| [`TwoRules.Least.no_zero`](ForbiddenGaps/PairMinimum.lean#L42) | PQ |
| [`TwoRules.Least.positive`](ForbiddenGaps/PairMinimum.lean#L56) | PCQ |
| [`TwoRules.evacuate_left`](ForbiddenGaps/PairMinimum.lean#L70) | PCQ |
| [`TwoRules.Least.guards`](ForbiddenGaps/PairMinimum.lean#L91) | PCQ |

## PairSplit

| Declaration | Axioms |
|---|---|
| [`TwoRules.Step.localPair`](ForbiddenGaps/PairSplit.lean#L18) | PQ |
| [`TwoRules.Step.splitAtWall`](ForbiddenGaps/PairSplit.lean#L33) | PQ |
| [`TwoRules.Path.splitAtWall`](ForbiddenGaps/PairSplit.lean#L66) | PQ |
| [`TwoRules.Path.cut`](ForbiddenGaps/PairSplit.lean#L87) | PQ |

## PairJam

| Declaration | Axioms |
|---|---|
| [`TwoRules.mark_free`](ForbiddenGaps/PairJam.lean#L29) | – |
| [`TwoRules.mark_data`](ForbiddenGaps/PairJam.lean#L32) | P |
| [`TwoRules.mark_hard`](ForbiddenGaps/PairJam.lean#L49) | P |
| [`TwoRules.mark_member`](ForbiddenGaps/PairJam.lean#L52) | PQ |
| [`TwoRules.mark_pair`](ForbiddenGaps/PairJam.lean#L56) | PQ |
| [`TwoRules.Jam.marked`](ForbiddenGaps/PairJam.lean#L70) | PQ |

## PairClosed

| Declaration | Axioms |
|---|---|
| [`TwoRules.mark_put`](ForbiddenGaps/PairClosed.lean#L18) | – |
| [`TwoRules.Jam.mobile_pair`](ForbiddenGaps/PairClosed.lean#L22) | PQ |
| [`TwoRules.Step.jammed`](ForbiddenGaps/PairClosed.lean#L31) | PQ |
| [`TwoRules.Jam.no_contact`](ForbiddenGaps/PairClosed.lean#L42) | – |
| [`TwoRules.Step.no_flip`](ForbiddenGaps/PairClosed.lean#L49) | P |
| [`TwoRules.Path.closed`](ForbiddenGaps/PairClosed.lean#L57) | PQ |
| [`TwoRules.Path.barrier`](ForbiddenGaps/PairClosed.lean#L72) | PQ |

## PairWings

| Declaration | Axioms |
|---|---|
| [`TwoRules.Clear.free`](ForbiddenGaps/PairWings.lean#L20) | P |
| [`TwoRules.right_clear`](ForbiddenGaps/PairWings.lean#L23) | PQ |
| [`TwoRules.Guard.reflect`](ForbiddenGaps/PairWings.lean#L53) | PCQ |
| [`TwoRules.Least.wings`](ForbiddenGaps/PairWings.lean#L67) | PCQ |
| [`TwoRules.Least.options`](ForbiddenGaps/PairWings.lean#L79) | PCQ |

## PairGather

| Declaration | Axioms |
|---|---|
| [`TwoRules.gather`](ForbiddenGaps/PairGather.lean#L18) | PCQ |
| [`TwoRules.gather_right`](ForbiddenGaps/PairGather.lean#L49) | PCQ |
| [`TwoRules.gather_zero`](ForbiddenGaps/PairGather.lean#L77) | PCQ |

## PairContact

| Declaration | Axioms |
|---|---|
| [`TwoRules.middle_ok`](ForbiddenGaps/PairContact.lean#L18) | PCQ |
| [`TwoRules.middle_permute`](ForbiddenGaps/PairContact.lean#L35) | PCQ |
| [`TwoRules.ordered`](ForbiddenGaps/PairContact.lean#L51) | P |
| [`TwoRules.ordered_clear`](ForbiddenGaps/PairContact.lean#L65) | PQ |
| [`TwoRules.release_zero`](ForbiddenGaps/PairContact.lean#L94) | PCQ |

## PairRegular

| Declaration | Axioms |
|---|---|
| [`TwoRules.bonds_cat`](ForbiddenGaps/PairRegular.lean#L22) | P |
| [`TwoRules.Clear.zero`](ForbiddenGaps/PairRegular.lean#L25) | P |
| [`TwoRules.Clear.regular`](ForbiddenGaps/PairRegular.lean#L34) | P |
| [`TwoRules.regular_one`](ForbiddenGaps/PairRegular.lean#L37) | P |
| [`TwoRules.alternative`](ForbiddenGaps/PairRegular.lean#L49) | PCQ |

## PairInside

| Declaration | Axioms |
|---|---|
| [`TwoRules.Meet.prepend`](ForbiddenGaps/PairInside.lean#L25) | – |
| [`TwoRules.not_inside`](ForbiddenGaps/PairInside.lean#L29) | PQ |
| [`TwoRules.Cut.outside`](ForbiddenGaps/PairInside.lean#L40) | PQ |
| [`TwoRules.first_load`](ForbiddenGaps/PairInside.lean#L46) | P |
| [`TwoRules.locate`](ForbiddenGaps/PairInside.lean#L56) | PQ |
| [`TwoRules.zero_slot`](ForbiddenGaps/PairInside.lean#L74) | PCQ |

## PairMeeting

| Declaration | Axioms |
|---|---|
| [`TwoRules.lender`](ForbiddenGaps/PairMeeting.lean#L18) | – |
| [`TwoRules.meet_left`](ForbiddenGaps/PairMeeting.lean#L23) | PQ |
| [`TwoRules.meet_right`](ForbiddenGaps/PairMeeting.lean#L32) | PQ |
| [`TwoRules.Regular.endpoint`](ForbiddenGaps/PairMeeting.lean#L41) | PCQ |
| [`TwoRules.Regular.meet`](ForbiddenGaps/PairMeeting.lean#L53) | PCQ |
| [`TwoRules.Jam.meet`](ForbiddenGaps/PairMeeting.lean#L67) | PCQ |
| [`TwoRules.meet_iff`](ForbiddenGaps/PairMeeting.lean#L85) | PCQ |

## PairOrder

| Declaration | Axioms |
|---|---|
| [`TwoRules.Reorder.perm`](ForbiddenGaps/PairOrder.lean#L26) | – |
| [`TwoRules.Reorder.at_cut`](ForbiddenGaps/PairOrder.lean#L33) | PQ |
| [`TwoRules.Reorder.cons`](ForbiddenGaps/PairOrder.lean#L46) | – |
| [`TwoRules.extract`](ForbiddenGaps/PairOrder.lean#L54) | P |
| [`TwoRules.split_first`](ForbiddenGaps/PairOrder.lean#L66) | PCQ |
| [`TwoRules.reorder_of_cuts`](ForbiddenGaps/PairOrder.lean#L77) | PCQ |

## PairChambers

| Declaration | Axioms |
|---|---|
| [`TwoRules.previous`](ForbiddenGaps/PairChambers.lean#L30) | PCQ |
| [`TwoRules.count_split`](ForbiddenGaps/PairChambers.lean#L46) | P |
| [`TwoRules.Chambers.prefix_eq`](ForbiddenGaps/PairChambers.lean#L51) | PCQ |
| [`TwoRules.both_counts`](ForbiddenGaps/PairChambers.lean#L61) | PQ |
| [`TwoRules.perm_of_true`](ForbiddenGaps/PairChambers.lean#L66) | PCQ |
| [`TwoRules.Reorder.chambers`](ForbiddenGaps/PairChambers.lean#L76) | PQ |
| [`TwoRules.Chambers.reorder`](ForbiddenGaps/PairChambers.lean#L91) | PCQ |

## PairAdjacent

| Declaration | Axioms |
|---|---|
| [`TwoRules.Inside.adjacent`](ForbiddenGaps/PairAdjacent.lean#L23) | PQ |
| [`TwoRules.Inside.bumped`](ForbiddenGaps/PairAdjacent.lean#L36) | PQ |
| [`TwoRules.scan_adjacent`](ForbiddenGaps/PairAdjacent.lean#L44) | PQ |
| [`TwoRules.adjacent_iff`](ForbiddenGaps/PairAdjacent.lean#L61) | PQ |

## PairPaint

| Declaration | Axioms |
|---|---|
| [`TwoRules.erased_run`](ForbiddenGaps/PairPaint.lean#L44) | PQ |
| [`TwoRules.particle_of`](ForbiddenGaps/PairPaint.lean#L57) | P |
| [`TwoRules.filler_of`](ForbiddenGaps/PairPaint.lean#L60) | PQ |
| [`TwoRules.lift_factor`](ForbiddenGaps/PairPaint.lean#L63) | PQ |
| [`TwoRules.erase_fill`](ForbiddenGaps/PairPaint.lean#L76) | P |
| [`TwoRules.avoid_iff`](ForbiddenGaps/PairPaint.lean#L81) | PQ |
| [`TwoRules.length_colors`](ForbiddenGaps/PairPaint.lean#L97) | P |
| [`TwoRules.recover`](ForbiddenGaps/PairPaint.lean#L104) | P |

## PairLift

| Declaration | Axioms |
|---|---|
| [`TwoRules.erase_cat`](ForbiddenGaps/PairLift.lean#L20) | P |
| [`TwoRules.colors_cat`](ForbiddenGaps/PairLift.lean#L23) | P |
| [`TwoRules.keep_colors`](ForbiddenGaps/PairLift.lean#L26) | P |
| [`TwoRules.Swap.lift`](ForbiddenGaps/PairLift.lean#L31) | PQ |
| [`TwoRules.Walk.lift`](ForbiddenGaps/PairLift.lean#L43) | PQ |
| [`TwoRules.fill_step`](ForbiddenGaps/PairLift.lean#L57) | PQ |
| [`TwoRules.Swap.down`](ForbiddenGaps/PairLift.lean#L69) | PQ |
| [`TwoRules.Walk.down`](ForbiddenGaps/PairLift.lean#L89) | PCQ |

## PairDye

| Declaration | Axioms |
|---|---|
| [`TwoRules.exchange_here`](ForbiddenGaps/PairDye.lean#L20) | PQ |
| [`TwoRules.exchange`](ForbiddenGaps/PairDye.lean#L45) | PCQ |
| [`TwoRules.Reorder.realize`](ForbiddenGaps/PairDye.lean#L61) | PCQ |

## PairFillers

| Declaration | Axioms |
|---|---|
| [`TwoRules.reach_painted`](ForbiddenGaps/PairFillers.lean#L21) | PCQ |
| [`TwoRules.two_fillers`](ForbiddenGaps/PairFillers.lean#L35) | PCQ |
| [`TwoRules.two_fillers_forbidden`](ForbiddenGaps/PairFillers.lean#L57) | PCQ |

## PairIsolated

| Declaration | Axioms |
|---|---|
| [`TwoRules.duo_link`](ForbiddenGaps/PairIsolated.lean#L28) | PQ |
| [`TwoRules.duo_code`](ForbiddenGaps/PairIsolated.lean#L31) | PQ |
| [`TwoRules.duo_allowed`](ForbiddenGaps/PairIsolated.lean#L34) | – |
| [`TwoRules.duo_good`](ForbiddenGaps/PairIsolated.lean#L37) | PQ |
| [`TwoRules.isolated_center`](ForbiddenGaps/PairIsolated.lean#L43) | PCQ |
| [`TwoRules.Path.single`](ForbiddenGaps/PairIsolated.lean#L52) | PCQ |
| [`TwoRules.Step.expose`](ForbiddenGaps/PairIsolated.lean#L66) | – |
| [`TwoRules.duo_edge`](ForbiddenGaps/PairIsolated.lean#L79) | PCQ |

## PairDuo

| Declaration | Axioms |
|---|---|
| [`TwoRules.Path.duo_ends`](ForbiddenGaps/PairDuo.lean#L20) | PCQ |
| [`TwoRules.duo_component`](ForbiddenGaps/PairDuo.lean#L34) | PCQ |
| [`TwoRules.duo_alone`](ForbiddenGaps/PairDuo.lean#L49) | PCQ |
| [`TwoRules.duo_low`](ForbiddenGaps/PairDuo.lean#L55) | PQ |
| [`TwoRules.duo_fixed`](ForbiddenGaps/PairDuo.lean#L62) | PQ |

## PairRemark

| Declaration | Axioms |
|---|---|
| [`TwoRules.isolated_zero`](ForbiddenGaps/PairRemark.lean#L24) | – |
| [`TwoRules.isolated_three`](ForbiddenGaps/PairRemark.lean#L26) | – |
| [`TwoRules.sk_pair`](ForbiddenGaps/PairRemark.lean#L29) | PQ |
| [`TwoRules.first_vertices`](ForbiddenGaps/PairRemark.lean#L38) | PCQ |
| [`TwoRules.first_example`](ForbiddenGaps/PairRemark.lean#L72) | PCQ |
| [`TwoRules.second_example`](ForbiddenGaps/PairRemark.lean#L80) | PCQ |

## PairGrammar

| Declaration | Axioms |
|---|---|
| [`TwoRules.Test.tail`](ForbiddenGaps/PairGrammar.lean#L36) | – |
| [`TwoRules.bond_eq`](ForbiddenGaps/PairGrammar.lean#L41) | P |
| [`TwoRules.hard_B`](ForbiddenGaps/PairGrammar.lean#L44) | PCQ |
| [`TwoRules.trailing_after`](ForbiddenGaps/PairGrammar.lean#L48) | PQ |
| [`TwoRules.blocks_of`](ForbiddenGaps/PairGrammar.lean#L70) | PCQ |

## PairPattern

| Declaration | Axioms |
|---|---|
| [`TwoRules.Jam.pattern`](ForbiddenGaps/PairPattern.lean#L18) | PCQ |
| [`TwoRules.Test.add`](ForbiddenGaps/PairPattern.lean#L49) | P |
| [`TwoRules.Test.add_B`](ForbiddenGaps/PairPattern.lean#L67) | P |
| [`TwoRules.test_trailing`](ForbiddenGaps/PairPattern.lean#L72) | P |
| [`TwoRules.Blocks.local_test`](ForbiddenGaps/PairPattern.lean#L81) | PCQ |
| [`TwoRules.Pattern.jam`](ForbiddenGaps/PairPattern.lean#L94) | PCQ |
| [`TwoRules.pattern_iff`](ForbiddenGaps/PairPattern.lean#L115) | PCQ |

## PairDividers

| Declaration | Axioms |
|---|---|
| [`TwoRules.divider_count`](ForbiddenGaps/PairDividers.lean#L31) | PQ |
| [`TwoRules.mem_dividers`](ForbiddenGaps/PairDividers.lean#L41) | PQ |
| [`TwoRules.Jam.dividers_eq`](ForbiddenGaps/PairDividers.lean#L66) | PQ |
| [`TwoRules.two_fillers_pattern`](ForbiddenGaps/PairDividers.lean#L79) | PCQ |

## CornerWork

| Declaration | Axioms |
|---|---|
| [`Corners.partition`](ForbiddenGaps/CornerWork.lean#L23) | PQ |
| [`Corners.ahead_cat`](ForbiddenGaps/CornerWork.lean#L32) | PQ |
| [`Corners.ahead_reflect`](ForbiddenGaps/CornerWork.lean#L41) | PCQ |
| [`Corners.opposite`](ForbiddenGaps/CornerWork.lean#L48) | PCQ |
| [`Corners.same_particles`](ForbiddenGaps/CornerWork.lean#L53) | PQ |
| [`Corners.ahead_clean`](ForbiddenGaps/CornerWork.lean#L57) | PQ |
| [`Corners.progress`](ForbiddenGaps/CornerWork.lean#L64) | PQ |
| [`Corners.progress_bound`](ForbiddenGaps/CornerWork.lean#L79) | PCQ |
| [`Corners.ahead_finish`](ForbiddenGaps/CornerWork.lean#L87) | PCQ |
| [`Corners.sk_finish`](ForbiddenGaps/CornerWork.lean#L95) | P |

## CornerAmbient

| Declaration | Axioms |
|---|---|
| [`Corners.finish_length`](ForbiddenGaps/CornerAmbient.lean#L16) | PQ |
| [`Corners.pack_ambient`](ForbiddenGaps/CornerAmbient.lean#L23) | PCQ |
| [`Corners.pack_distance`](ForbiddenGaps/CornerAmbient.lean#L36) | PCQ |
| [`Corners.packed_distance`](ForbiddenGaps/CornerAmbient.lean#L43) | PCQ |
| [`Corners.arbitrary_finish`](ForbiddenGaps/CornerAmbient.lean#L50) | PCQ |
| [`Corners.packed_sort`](ForbiddenGaps/CornerAmbient.lean#L62) | PCQ |
| [`Corners.finish_main`](ForbiddenGaps/CornerAmbient.lean#L68) | PCQ |

## CornerPiece

| Declaration | Axioms |
|---|---|
| [`Corners.next_piece`](ForbiddenGaps/CornerPiece.lean#L20) | PCQ |
| [`Corners.key_left`](ForbiddenGaps/CornerPiece.lean#L37) | P |
| [`Corners.key_right`](ForbiddenGaps/CornerPiece.lean#L40) | PCQ |
| [`Corners.piece_ambient`](ForbiddenGaps/CornerPiece.lean#L46) | PCQ |
| [`Corners.piece_move`](ForbiddenGaps/CornerPiece.lean#L53) | PCQ |

## CornerGuard

| Declaration | Axioms |
|---|---|
| [`Corners.guard_left`](ForbiddenGaps/CornerGuard.lean#L16) | P |
| [`Corners.pass_one`](ForbiddenGaps/CornerGuard.lean#L21) | PCQ |
| [`Corners.pass`](ForbiddenGaps/CornerGuard.lean#L30) | PCQ |
| [`Corners.piece_rate`](ForbiddenGaps/CornerGuard.lean#L53) | PQ |

## CornerRound

| Declaration | Axioms |
|---|---|
| [`Corners.replace_piece`](ForbiddenGaps/CornerRound.lean#L18) | PCQ |
| [`Corners.pass_pile`](ForbiddenGaps/CornerRound.lean#L29) | PCQ |
| [`Corners.advance`](ForbiddenGaps/CornerRound.lean#L51) | PCQ |
| [`Corners.last_piece`](ForbiddenGaps/CornerRound.lean#L61) | PCQ |

## CornerSweep

| Declaration | Axioms |
|---|---|
| [`Corners.add_charges`](ForbiddenGaps/CornerSweep.lean#L21) | PQ |
| [`Corners.sweep`](ForbiddenGaps/CornerSweep.lean#L29) | PCQ |
| [`Corners.restore`](ForbiddenGaps/CornerSweep.lean#L50) | PCQ |
| [`Corners.with_seed`](ForbiddenGaps/CornerSweep.lean#L60) | PCQ |

## CornerAccess

| Declaration | Axioms |
|---|---|
| [`Corners.rekey`](ForbiddenGaps/CornerAccess.lean#L16) | PCQ |
| [`Corners.access`](ForbiddenGaps/CornerAccess.lean#L23) | PCQ |
| [`Corners.transfer`](ForbiddenGaps/CornerAccess.lean#L34) | PCQ |
| [`Corners.overhead_eq`](ForbiddenGaps/CornerAccess.lean#L47) | PQ |
| [`Corners.seeded_packing`](ForbiddenGaps/CornerAccess.lean#L53) | PCQ |
| [`Corners.small_packing`](ForbiddenGaps/CornerAccess.lean#L63) | PCQ |
| [`Corners.packing_right`](ForbiddenGaps/CornerAccess.lean#L73) | PCQ |

## CornerDirections

| Declaration | Axioms |
|---|---|
| [`Corners.to_finish`](ForbiddenGaps/CornerDirections.lean#L17) | PCQ |
| [`Corners.via_right`](ForbiddenGaps/CornerDirections.lean#L23) | PCQ |
| [`Corners.via_left`](ForbiddenGaps/CornerDirections.lean#L31) | PCQ |
| [`Corners.charge_sum`](ForbiddenGaps/CornerDirections.lean#L42) | PCQ |
| [`Corners.charge_le`](ForbiddenGaps/CornerDirections.lean#L48) | PCQ |
| [`Corners.cheaper`](ForbiddenGaps/CornerDirections.lean#L54) | PCQ |
| [`Corners.ambient_right`](ForbiddenGaps/CornerDirections.lean#L63) | PCQ |
| [`Corners.ambient_charge`](ForbiddenGaps/CornerDirections.lean#L71) | PCQ |

## CornerExcess

| Declaration | Axioms |
|---|---|
| [`Corners.mandatory_eq`](ForbiddenGaps/CornerExcess.lean#L21) | PCQ |
| [`Corners.mandatory_int`](ForbiddenGaps/CornerExcess.lean#L28) | PCQ |
| [`Corners.mandatory_le`](ForbiddenGaps/CornerExcess.lean#L33) | PCQ |
| [`Corners.coefficient`](ForbiddenGaps/CornerExcess.lean#L39) | PQ |
| [`Corners.pair_cost`](ForbiddenGaps/CornerExcess.lean#L44) | PCQ |
| [`Corners.refined_excess`](ForbiddenGaps/CornerExcess.lean#L51) | PCQ |
| [`Corners.corollary_A_8`](ForbiddenGaps/CornerExcess.lean#L61) | PCQ |
| [`Corners.at_content`](ForbiddenGaps/CornerExcess.lean#L72) | PCQ |

## CornerDiameter

| Declaration | Axioms |
|---|---|
| [`Corners.sk_content`](ForbiddenGaps/CornerDiameter.lean#L16) | PQ |
| [`Corners.flip_le`](ForbiddenGaps/CornerDiameter.lean#L21) | PCQ |
| [`Corners.baseline_bound`](ForbiddenGaps/CornerDiameter.lean#L27) | PCQ |
| [`Corners.baseline_route`](ForbiddenGaps/CornerDiameter.lean#L35) | PCQ |
| [`Corners.diameter`](ForbiddenGaps/CornerDiameter.lean#L44) | PCQ |
| [`Corners.theorem_A_7`](ForbiddenGaps/CornerDiameter.lean#L53) | PCQ |
| [`Corners.excess_upper`](ForbiddenGaps/CornerDiameter.lean#L61) | PCQ |
| [`Corners.linear_excess`](ForbiddenGaps/CornerDiameter.lean#L70) | PCQ |
| [`Corners.linear_order`](ForbiddenGaps/CornerDiameter.lean#L82) | PCQ |

## CornerTargets

| Declaration | Axioms |
|---|---|
| [`Corners.finish_fixed`](ForbiddenGaps/CornerTargets.lean#L16) | PQ |
| [`Corners.right_target`](ForbiddenGaps/CornerTargets.lean#L22) | PCQ |
| [`Corners.left_target`](ForbiddenGaps/CornerTargets.lean#L28) | PCQ |
| [`Corners.north_packed`](ForbiddenGaps/CornerTargets.lean#L37) | PCQ |
| [`Corners.to_corners`](ForbiddenGaps/CornerTargets.lean#L47) | PCQ |
| [`Corners.corner_sum`](ForbiddenGaps/CornerTargets.lean#L57) | PCQ |
| [`Corners.through_corner`](ForbiddenGaps/CornerTargets.lean#L69) | PCQ |

## ThreePieces

| Declaration | Axioms |
|---|---|
| [`Corners.cross_mixed`](ForbiddenGaps/ThreePieces.lean#L19) | PCQ |
| [`Corners.cross_clean`](ForbiddenGaps/ThreePieces.lean#L46) | PCQ |
| [`Corners.clean_sweep`](ForbiddenGaps/ThreePieces.lean#L56) | PCQ |

## ThreeAccess

| Declaration | Axioms |
|---|---|
| [`Corners.clean_small`](ForbiddenGaps/ThreeAccess.lean#L20) | PCQ |
| [`Corners.clean_large`](ForbiddenGaps/ThreeAccess.lean#L32) | PCQ |
| [`Corners.clean_access`](ForbiddenGaps/ThreeAccess.lean#L51) | PCQ |
| [`Corners.packed_main`](ForbiddenGaps/ThreeAccess.lean#L65) | PCQ |

## ThreeReduction

| Declaration | Axioms |
|---|---|
| [`Corners.three_iff`](ForbiddenGaps/ThreeReduction.lean#L20) | PCQ |
| [`Corners.proposition_A_5`](ForbiddenGaps/ThreeReduction.lean#L26) | PCQ |
| [`Corners.include_three`](ForbiddenGaps/ThreeReduction.lean#L33) | – |
| [`Corners.transfer_three`](ForbiddenGaps/ThreeReduction.lean#L47) | PCQ |
| [`Corners.uniform_three`](ForbiddenGaps/ThreeReduction.lean#L67) | PCQ |

## CopyMark

| Declaration | Axioms |
|---|---|
| [`Copies.Move.le`](ForbiddenGaps/CopyMark.lean#L40) | P |
| [`Copies.Move.swap`](ForbiddenGaps/CopyMark.lean#L44) | P |
| [`Copies.track`](ForbiddenGaps/CopyMark.lean#L52) | PQ |

## CopyPass

| Declaration | Axioms |
|---|---|
| [`Copies.split_L`](ForbiddenGaps/CopyPass.lean#L16) | PCQ |
| [`Copies.double_L`](ForbiddenGaps/CopyPass.lean#L21) | PCQ |
| [`Copies.Mark.good`](ForbiddenGaps/CopyPass.lean#L27) | PCQ |
| [`Copies.middle`](ForbiddenGaps/CopyPass.lean#L39) | PCQ |
| [`Copies.across`](ForbiddenGaps/CopyPass.lean#L50) | PCQ |
| [`Copies.Move.expand`](ForbiddenGaps/CopyPass.lean#L71) | PCQ |

## CopyTrail

| Declaration | Axioms |
|---|---|
| [`Copies.follow`](ForbiddenGaps/CopyTrail.lean#L26) | PQ |
| [`Copies.Trail.start`](ForbiddenGaps/CopyTrail.lean#L40) | – |
| [`Copies.Trail.steps`](ForbiddenGaps/CopyTrail.lean#L44) | P |
| [`Copies.Trail.join`](ForbiddenGaps/CopyTrail.lean#L50) | P |
| [`Copies.lemma_A_1_lift`](ForbiddenGaps/CopyTrail.lean#L63) | PCQ |

## CopyHeight

| Declaration | Axioms |
|---|---|
| [`Copies.Mark.valid`](ForbiddenGaps/CopyHeight.lean#L17) | PCQ |
| [`Copies.Mark.read`](ForbiddenGaps/CopyHeight.lean#L21) | PCQ |
| [`Copies.Move.effect`](ForbiddenGaps/CopyHeight.lean#L36) | PCQ |
| [`Copies.triangle`](ForbiddenGaps/CopyHeight.lean#L61) | PQ |
| [`Copies.separate`](ForbiddenGaps/CopyHeight.lean#L68) | PQ |
| [`Copies.marked_triangle`](ForbiddenGaps/CopyHeight.lean#L83) | PCQ |

## CopyShortest

| Declaration | Axioms |
|---|---|
| [`Copies.variation`](ForbiddenGaps/CopyShortest.lean#L18) | PCQ |
| [`Copies.ShortPrefix.minimal`](ForbiddenGaps/CopyShortest.lean#L40) | P |
| [`Copies.no_backtrack`](ForbiddenGaps/CopyShortest.lean#L47) | PCQ |
| [`Copies.p_slides`](ForbiddenGaps/CopyShortest.lean#L54) | PCQ |
| [`Copies.follow_slides`](ForbiddenGaps/CopyShortest.lean#L62) | PQ |
| [`Copies.ShortPrefix.full`](ForbiddenGaps/CopyShortest.lean#L75) | – |
| [`Copies.height_lower`](ForbiddenGaps/CopyShortest.lean#L80) | PCQ |
| [`Copies.height_exact`](ForbiddenGaps/CopyShortest.lean#L93) | PCQ |
| [`Copies.between`](ForbiddenGaps/CopyShortest.lean#L98) | PCQ |

## CopyStop

| Declaration | Axioms |
|---|---|
| [`Copies.Stopped.trail`](ForbiddenGaps/CopyStop.lean#L31) | P |
| [`Copies.Stopped.bound`](ForbiddenGaps/CopyStop.lean#L40) | PCQ |
| [`Copies.lemma_A_1_stop`](ForbiddenGaps/CopyStop.lean#L51) | PCQ |

## DistanceBands

| Declaration | Axioms |
|---|---|
| [`PaperII.generate`](ForbiddenGaps/DistanceBands.lean#L25) | PCQ |
| [`PaperII.several_iff`](ForbiddenGaps/DistanceBands.lean#L33) | PCQ |
| [`PaperII.band_min`](ForbiddenGaps/DistanceBands.lean#L49) | PCQ |
| [`PaperII.previous`](ForbiddenGaps/DistanceBands.lean#L62) | PCQ |
| [`PaperII.cases_of_rule`](ForbiddenGaps/DistanceBands.lean#L76) | PCQ |

## DistanceOrders

| Declaration | Axioms |
|---|---|
| [`PaperII.initial_orders`](ForbiddenGaps/DistanceOrders.lean#L23) | PCQ |
| [`PaperII.several_orders`](ForbiddenGaps/DistanceOrders.lean#L32) | PCQ |
| [`PaperII.isolated_orders`](ForbiddenGaps/DistanceOrders.lean#L56) | PCQ |
| [`PaperII.theorem_1_1`](ForbiddenGaps/DistanceOrders.lean#L80) | PCQ |
| [`PaperII.largest_diameter`](ForbiddenGaps/DistanceOrders.lean#L96) | PCQ |

## DistanceClasses

| Declaration | Axioms |
|---|---|
| [`PaperII.wall_iff`](ForbiddenGaps/DistanceClasses.lean#L16) | PCQ |
| [`PaperII.jam_iff`](ForbiddenGaps/DistanceClasses.lean#L33) | PCQ |
| [`PaperII.residual_iff`](ForbiddenGaps/DistanceClasses.lean#L49) | PCQ |
| [`PaperII.family_good`](ForbiddenGaps/DistanceClasses.lean#L69) | PCQ |
| [`PaperII.family_eq`](ForbiddenGaps/DistanceClasses.lean#L74) | PCQ |
| [`PaperII.family_unique`](ForbiddenGaps/DistanceClasses.lean#L86) | PCQ |
| [`PaperII.theorem_2_1`](ForbiddenGaps/DistanceClasses.lean#L92) | PCQ |

## DistancePaths

| Declaration | Axioms |
|---|---|
| [`PaperII.attained`](ForbiddenGaps/DistancePaths.lean#L20) | PCQ |
| [`PaperII.proposition_2_2`](ForbiddenGaps/DistancePaths.lean#L31) | PCQ |
| [`PaperII.exceptional_isometry`](ForbiddenGaps/DistancePaths.lean#L41) | PCQ |
| [`PaperII.lemma_3_1`](ForbiddenGaps/DistancePaths.lean#L58) | PCQ |
| [`PaperII.theorem_3_2`](ForbiddenGaps/DistancePaths.lean#L75) | PCQ |

## DistanceDeletion

| Declaration | Axioms |
|---|---|
| [`PaperII.retained`](ForbiddenGaps/DistanceDeletion.lean#L18) | PQ |
| [`PaperII.projection_content`](ForbiddenGaps/DistanceDeletion.lean#L30) | PCQ |
| [`PaperII.projection_length`](ForbiddenGaps/DistanceDeletion.lean#L41) | PQ |
| [`PaperII.cleaned`](ForbiddenGaps/DistanceDeletion.lean#L55) | PCQ |
| [`PaperII.lemma_C_2`](ForbiddenGaps/DistanceDeletion.lean#L73) | PCQ |
| [`PaperII.batch_criterion`](ForbiddenGaps/DistanceDeletion.lean#L81) | PCQ |
| [`PaperII.deletion_counterexample`](ForbiddenGaps/DistanceDeletion.lean#L102) | PCQ |

## DistanceCells

| Declaration | Axioms |
|---|---|
| [`PaperII.cell_ends`](ForbiddenGaps/DistanceCells.lean#L33) | PCQ |
| [`PaperII.aligned_cell`](ForbiddenGaps/DistanceCells.lean#L45) | PCQ |
| [`PaperII.factors`](ForbiddenGaps/DistanceCells.lean#L57) | PCQ |
| [`PaperII.lemma_4_5`](ForbiddenGaps/DistanceCells.lean#L77) | PCQ |

## DistanceLow

| Declaration | Axioms |
|---|---|
| [`PaperII.induced_low`](ForbiddenGaps/DistanceLow.lean#L17) | PCQ |
| [`PaperII.proposition_C_1`](ForbiddenGaps/DistanceLow.lean#L37) | PCQ |
| [`PaperII.signed_counts`](ForbiddenGaps/DistanceLow.lean#L67) | PCQ |
| [`PaperII.theorem_C_3`](ForbiddenGaps/DistanceLow.lean#L77) | PCQ |

## DistanceWitnesses

| Declaration | Axioms |
|---|---|
| [`PaperII.proposition_5_1a`](ForbiddenGaps/DistanceWitnesses.lean#L18) | PCQ |
| [`PaperII.proposition_5_1b`](ForbiddenGaps/DistanceWitnesses.lean#L33) | PCQ |
| [`PaperII.proposition_5_1c`](ForbiddenGaps/DistanceWitnesses.lean#L48) | PCQ |
| [`PaperII.proposition_6_1`](ForbiddenGaps/DistanceWitnesses.lean#L62) | PCQ |
| [`PaperII.proposition_6_2`](ForbiddenGaps/DistanceWitnesses.lean#L84) | PCQ |

## DistanceTransport

| Declaration | Axioms |
|---|---|
| [`PaperII.lemma_4_4`](ForbiddenGaps/DistanceTransport.lean#L20) | PCQ |
| [`PaperII.lemma_4_6`](ForbiddenGaps/DistanceTransport.lean#L33) | PCQ |
| [`PaperII.theorem_4_7`](ForbiddenGaps/DistanceTransport.lean#L46) | PCQ |
| [`PaperII.pair_excess`](ForbiddenGaps/DistanceTransport.lean#L63) | PCQ |

## DistanceOccurrence

| Declaration | Axioms |
|---|---|
| [`PaperII.stable`](ForbiddenGaps/DistanceOccurrence.lean#L21) | PQ |
| [`PaperII.unique_mark`](ForbiddenGaps/DistanceOccurrence.lean#L30) | PCQ |
| [`PaperII.participates`](ForbiddenGaps/DistanceOccurrence.lean#L51) | PCQ |
| [`PaperII.unique_move`](ForbiddenGaps/DistanceOccurrence.lean#L61) | PCQ |

## DistanceItinerary

| Declaration | Axioms |
|---|---|
| [`PaperII.label_walk`](ForbiddenGaps/DistanceItinerary.lean#L37) | PQ |
| [`PaperII.Labeled.trail`](ForbiddenGaps/DistanceItinerary.lean#L53) | – |
| [`PaperII.Visits.steps`](ForbiddenGaps/DistanceItinerary.lean#L68) | P |
| [`PaperII.Labeled.lift`](ForbiddenGaps/DistanceItinerary.lean#L76) | PCQ |
| [`PaperII.lemma_A_1`](ForbiddenGaps/DistanceItinerary.lean#L92) | PCQ |

## DistanceStop

| Declaration | Axioms |
|---|---|
| [`PaperII.Labeled.append`](ForbiddenGaps/DistanceStop.lean#L18) | P |
| [`PaperII.Labeled.stable`](ForbiddenGaps/DistanceStop.lean#L30) | PQ |
| [`PaperII.Prefix.evidence`](ForbiddenGaps/DistanceStop.lean#L58) | P |
| [`PaperII.lemma_A_1_stopped`](ForbiddenGaps/DistanceStop.lean#L71) | PCQ |

## DistancePopulation

| Declaration | Axioms |
|---|---|
| [`PaperII.alternatives`](ForbiddenGaps/DistancePopulation.lean#L18) | PCQ |
| [`PaperII.bounded_population`](ForbiddenGaps/DistancePopulation.lean#L32) | PCQ |
| [`PaperII.diameter_at`](ForbiddenGaps/DistancePopulation.lean#L47) | PCQ |
| [`PaperII.three_bound`](ForbiddenGaps/DistancePopulation.lean#L55) | PCQ |

## ConnectivityGraph

| Declaration | Axioms |
|---|---|
| [`PaperI.sorted_main`](ForbiddenGaps/ConnectivityGraph.lean#L14) | PCQ |
| [`PaperI.is_component`](ForbiddenGaps/ConnectivityGraph.lean#L26) | PCQ |
| [`PaperI.distinguish`](ForbiddenGaps/ConnectivityGraph.lean#L38) | PCQ |
| [`PaperI.theorem_1_1`](ForbiddenGaps/ConnectivityGraph.lean#L47) | PCQ |
| [`PaperI.lemma_3_1`](ForbiddenGaps/ConnectivityGraph.lean#L71) | PCQ |
| [`PaperI.lemma_3_4`](ForbiddenGaps/ConnectivityGraph.lean#L85) | PCQ |

## ConnectivityShape

| Declaration | Axioms |
|---|---|
| [`PaperI.pairs_length`](ForbiddenGaps/ConnectivityShape.lean#L19) | PQ |
| [`PaperI.pairs_get`](ForbiddenGaps/ConnectivityShape.lean#L25) | PQ |
| [`PaperI.read_runs`](ForbiddenGaps/ConnectivityShape.lean#L39) | PCQ |
| [`PaperI.no_tight`](ForbiddenGaps/ConnectivityShape.lean#L72) | PCQ |

## ConnectivityTerminal

| Declaration | Axioms |
|---|---|
| [`PaperI.terminal_pattern`](ForbiddenGaps/ConnectivityTerminal.lean#L12) | PCQ |
| [`PaperI.lemma_3_3`](ForbiddenGaps/ConnectivityTerminal.lean#L47) | PCQ |

## ConnectivityBinomial

| Declaration | Axioms |
|---|---|
| [`PaperI.falling`](ForbiddenGaps/ConnectivityBinomial.lean#L16) | PQ |
| [`PaperI.choose_lower`](ForbiddenGaps/ConnectivityBinomial.lean#L34) | PCQ |
| [`PaperI.remove_slots`](ForbiddenGaps/ConnectivityBinomial.lean#L42) | PQ |
| [`PaperI.layer_gain`](ForbiddenGaps/ConnectivityBinomial.lean#L65) | PCQ |

## ConnectivitySizes

| Declaration | Axioms |
|---|---|
| [`PaperI.partition`](ForbiddenGaps/ConnectivitySizes.lean#L19) | PCQ |
| [`PaperI.outside_upper`](ForbiddenGaps/ConnectivitySizes.lean#L35) | PCQ |
| [`PaperI.packed_slots`](ForbiddenGaps/ConnectivitySizes.lean#L52) | PCQ |
| [`PaperI.packed_inside`](ForbiddenGaps/ConnectivitySizes.lean#L76) | PCQ |
| [`PaperI.inside_lower`](ForbiddenGaps/ConnectivitySizes.lean#L87) | PCQ |
| [`PaperI.dominance_counts`](ForbiddenGaps/ConnectivitySizes.lean#L97) | PCQ |

## ConnectivityGain

| Declaration | Axioms |
|---|---|
| [`PaperI.gain`](ForbiddenGaps/ConnectivityGain.lean#L13) | PCQ |

## ConnectivityDensity

| Declaration | Axioms |
|---|---|
| [`PaperI.ratio_limit`](ForbiddenGaps/ConnectivityDensity.lean#L16) | PCQ |
| [`PaperI.density`](ForbiddenGaps/ConnectivityDensity.lean#L47) | PCQ |
| [`PaperI.corollary_4_1`](ForbiddenGaps/ConnectivityDensity.lean#L64) | PCQ |

## ConnectivityMass

| Declaration | Axioms |
|---|---|
| [`PaperI.mass_bound`](ForbiddenGaps/ConnectivityMass.lean#L15) | PCQ |
| [`PaperI.sharp_limit`](ForbiddenGaps/ConnectivityMass.lean#L29) | PCQ |
| [`PaperI.sharp_supremum`](ForbiddenGaps/ConnectivityMass.lean#L56) | PCQ |
| [`PaperI.theorem_1_5`](ForbiddenGaps/ConnectivityMass.lean#L78) | PCQ |

## ConnectivityExponent

| Declaration | Axioms |
|---|---|
| [`PaperI.exponent_square`](ForbiddenGaps/ConnectivityExponent.lean#L15) | PCQ |
| [`PaperI.select_layer`](ForbiddenGaps/ConnectivityExponent.lean#L22) | PCQ |
| [`PaperI.round_gain`](ForbiddenGaps/ConnectivityExponent.lean#L62) | PCQ |

## ConnectivityDominance

| Declaration | Axioms |
|---|---|
| [`PaperI.exponential`](ForbiddenGaps/ConnectivityDominance.lean#L13) | PCQ |
| [`PaperI.full_proposition_1_5`](ForbiddenGaps/ConnectivityDominance.lean#L22) | PCQ |

## ConnectivityEqual

| Declaration | Axioms |
|---|---|
| [`PaperI.choose_eq`](ForbiddenGaps/ConnectivityEqual.lean#L18) | – |
| [`PaperI.sum_eq`](ForbiddenGaps/ConnectivityEqual.lean#L27) | PCQ |
| [`PaperI.proposition_6_2`](ForbiddenGaps/ConnectivityEqual.lean#L35) | PCQ |
| [`PaperI.nontrapped`](ForbiddenGaps/ConnectivityEqual.lean#L46) | PCQ |
| [`PaperI.proposition_6_6`](ForbiddenGaps/ConnectivityEqual.lean#L56) | PCQ |

## ConnectivityExample

| Declaration | Axioms |
|---|---|
| [`PaperI.iso24`](ForbiddenGaps/ConnectivityExample.lean#L15) | PCQ |
| [`PaperI.beta24`](ForbiddenGaps/ConnectivityExample.lean#L20) | PCQ |
| [`PaperI.accum_sum`](ForbiddenGaps/ConnectivityExample.lean#L39) | PCQ |
| [`PaperI.number24`](ForbiddenGaps/ConnectivityExample.lean#L48) | PCQ |
| [`PaperI.length24`](ForbiddenGaps/ConnectivityExample.lean#L56) | PCQ |
| [`PaperI.example_4_1`](ForbiddenGaps/ConnectivityExample.lean#L64) | PCQ |

## ConnectivityQueries

| Declaration | Axioms |
|---|---|
| [`PaperI.bond_bound`](ForbiddenGaps/ConnectivityQueries.lean#L15) | PCQ |
| [`PaperI.legal_of_queries`](ForbiddenGaps/ConnectivityQueries.lean#L19) | PCQ |
| [`PaperI.paths_of_queries`](ForbiddenGaps/ConnectivityQueries.lean#L27) | PCQ |
| [`PaperI.remark_3_5`](ForbiddenGaps/ConnectivityQueries.lean#L39) | PCQ |
| [`PaperI.band_queries`](ForbiddenGaps/ConnectivityQueries.lean#L52) | PCQ |
| [`PaperI.tight_queries`](ForbiddenGaps/ConnectivityQueries.lean#L61) | PCQ |
| [`PaperI.contest_count`](ForbiddenGaps/ConnectivityQueries.lean#L71) | PCQ |
