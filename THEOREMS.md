# The 35 comparison targets

Each name is in `LogEuler.Plane.Verified`. The first link on each row
opens the proof entry point. The second opens the independent specification.
For the hypotheses, constants, equation numbers and differences between
analytic and formal versions, see [Section 13](paper/08-formal.tex).
The table follows the order of [comparator.json](comparator.json).

| Declaration | Specification | Mathematical content |
| --- | --- | --- |
| [`amplification`](Solution.lean#L14) | [target](Challenge.lean#L727) | Single logarithm, arbitrarily large slopes, one datum for every sufficiently short window with a growth record by the end of that window. |
| [`hitting_time`](Solution.lean#L19) | [target](Challenge.lean#L732) | Single logarithm, first passage at equality with upper and lower time bounds for arbitrarily large slopes and strict inequality before passage. |
| [`power_records`](Solution.lean#L26) | [target](Challenge.lean#L739) | Growth records for both power families at each positive exponent, with the data chosen before the observation window. |
| [`power_passage`](Solution.lean#L29) | [target](Challenge.lean#L742) | Both time scales, a universal lower bound when M exceeds e and an upper bound at first attainment along unbounded initial slopes. |
| [`uniform_comparison`](Solution.lean#L32) | [target](Challenge.lean#L745) | Supremum comparison of two smooth solutions from UnitDatum data for either family on a common slab, with a constant depending on the reference solution. |
| [`stable_slab`](Solution.lean#L35) | [target](Challenge.lean#L748) | Stability within the UnitDatum class on a prescribed smooth reference slab under sufficiently small uniform perturbations with bounded initial slopes, including a bound on the velocity Lipschitz error. |
| [`marker_persistence`](Solution.lean#L38) | [target](Challenge.lean#L751) | Conditional on a smooth coarse slab, sufficiently fine markers persist on the full slab and give a dyadic lower bound on growth. |
| [`slab_alternative`](Solution.lean#L41) | [target](Challenge.lean#L754) | Sustained growth throughout a common slab or finite breakdown of all sufficiently fine members of a specified coarse family before each positive horizon. |
| [`regular_growth`](Solution.lean#L45) | [target](Challenge.lean#L758) | Sustained growth on smooth slabs for double powers with 0 < p ≤ 1, where the continuation obstruction is absent. |
| [`mixed_strain`](Solution.lean#L48) | [target](Challenge.lean#L761) | Absolutely convergent angular pairing of the central mixed strain for a scalar vanishing at the origin, with radial correction tending to one. |
| [`local_theory`](Solution.lean#L51) | [target](Challenge.lean#L764) | Local existence and uniqueness in the smooth class and continuation at bounded slope for both families at positive exponents. |
| [`double_regular`](Solution.lean#L55) | [target](Challenge.lean#L768) | Local theory and a solution on every finite slab for the double family, including Euler and the exponent one endpoint. |
| [`log_lifespan`](Solution.lean#L58) | [target](Challenge.lean#L771) | Lower existence time and necessary slope bound near a finite maximal time for each positive single power. |
| [`double_lifespan`](Solution.lean#L61) | [target](Challenge.lean#L774) | The corresponding lifespan and necessary slope bound for double powers above one. |
| [`distortion`](Solution.lean#L64) | [target](Challenge.lean#L777) | Velocity Lipschitz bound from amplitude and relative slope for each positive exponent in the two families. |
| [`heat_order`](Solution.lean#L68) | [target](Challenge.lean#L781) | Least heat representation order for each positive exponent in the two families. |
| [`compression_bound`](Solution.lean#L72) | [target](Challenge.lean#L785) | Single logarithm, central compression controls the weighted sum of dyadic square averages under quadrant sign. |
| [`moving_box`](Solution.lean#L77) | [target](Challenge.lean#L790) | Square deficit comparison at speed four times the square root of pi for odd-odd data of absolute value at most one at the single logarithm. |
| [`conservation`](Solution.lean#L83) | [target](Challenge.lean#L796) | Conservation of absolute positive moments and absolute superlevel areas at nonnegative levels, for either family including exponent zero. |
| [`reciprocal_test`](Solution.lean#L97) | [target](Challenge.lean#L803) | Convergence of the reciprocal strain integral exactly for positive single powers and for double powers above one. |
| [`strip_limit`](Solution.lean#L101) | [target](Challenge.lean#L807) | At strip width exp(−√L), amplitude bounded by a constant times width and log radius at most linear in L, all polynomial multiples of the one-strip gain vanish. |
| [`single_equilibria`](Solution.lean#L108) | [target](Challenge.lean#L814) | Smooth bounded equilibria in the convolution formulation with quadrant sign, quantitative slope and prescribed outer saturation. |
| [`approximate_equilibrium`](Solution.lean#L110) | [target](Challenge.lean#L816) | Control of the comparison error by the steady defect for a Schwartz reference on an existing smooth slab. |
| [`single_sustained`](Solution.lean#L117) | [target](Challenge.lean#L823) | Arbitrary finite slabs, compact support allowed to grow, initial slope in a fixed-factor interval, persistent central compression and exponential lower growth. |
| [`single_curve`](Solution.lean#L119) | [target](Challenge.lean#L825) | Every sufficiently large exact slope M, a rate chosen before the time horizon and tolerance, two-sided slope bounds and center estimates for all times in the slab. |
| [`single_depletion`](Solution.lean#L121) | [target](Challenge.lean#L827) | Exponential depletion in the first quadrant under the integrated tangential control of Section 8. |
| [`single_expense`](Solution.lean#L123) | [target](Challenge.lean#L829) | Integrated cost of relative increments on a closed interval under the relative control in Section 8. |
| [`single_relative`](Solution.lean#L125) | [target](Challenge.lean#L831) | Continuation at a finite endpoint assuming integrable control of relative increments. |
| [`single_travel`](Solution.lean#L127) | [target](Challenge.lean#L833) | An estimate along a single characteristic ending at a nonzero scalar value in the first quadrant, valid for every admissible control. |
| [`single_crossing`](Solution.lean#L129) | [target](Challenge.lean#L835) | An increase of the weighted depth functional on a sufficiently short interval forces failure of a probe inequality at an intermediate time. |
| [`single_renewal`](Solution.lean#L131) | [target](Challenge.lean#L837) | One radial cutoff, signed strain error and a first passage with a derivative bound and failure of the probe inequality. |
| [`single_ancestry`](Solution.lean#L133) | [target](Challenge.lean#L839) | One late interval for all generations of cutoffs, with signed supply at first passages on separated scales for qualifying terminal labels. |
| [`single_retention`](Solution.lean#L135) | [target](Challenge.lean#L841) | With strict outflow across the moving faces, the final interior area in any Borel set of scalar values is at most its initial area in the closed-sided region. |
| [`single_delivery`](Solution.lean#L137) | [target](Challenge.lean#L843) | Square averages and the signed contribution to central strain from the selected material, with the integral split justified. |
| [`single_filling`](Solution.lean#L139) | [target](Challenge.lean#L845) | Simultaneous filling, a nearby transition at each height range, slope growth and a quadratic strain contribution during the second half of a smooth slab for each positive integer scale count. |
