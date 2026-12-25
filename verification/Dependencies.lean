import GraphLimit
import PlaneLimit
import PeriodsLimit
open Lean

/- Inspect the transitive closure too. Importing the original proof is fine;
using its decisive steps would make the second proof circular as an audit. -/
private partial def ancestors (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut result := seen.insert n
  if let some info := env.find? n then
    for dep in info.getUsedConstantsAsSet do
      result := ancestors env dep result
  return result

/- Print direct references in proof terms, restricted to a named set of results. -/
run_cmd do
  let env ← getEnv
  let blocked := [`EPDF.Critical.band_closed, `EPDF.Critical.finite_dichotomy,
    `EPDF.Critical.estimate, `EPDF.Critical.dichotomy, `EPDF.Critical.critical_dichotomy,
    `EPDF.Critical.matched_limit, `EPDF.Critical.odd_stability, `EPDF.Critical.large_stability]
  let required := [`EPDF.CliqueProof.finite_cliques, `EPDF.CliqueProof.subgroup_clique,
    `EPDF.CliqueProof.two_subgroups, `EPDF.CliqueProof.forced_closure]
  for root in [`EPDF.CliqueProof.graph_matched, `EPDF.CliqueProof.graph_odd_closed,
      `EPDF.CliqueProof.graph_large] do
    let seen := ancestors env root {}
    for n in blocked do
      unless (env.find? n).isSome do throwError "Unknown exclusion {n}"
      if seen.contains n then throwError "Unexpected reference to {n}"
    for n in required do
      unless seen.contains n do throwError "Missing clique step {n}"
  let names := [
    `EPDF.TilingGap.paired_loss, `EPDF.TilingGap.tile_loss, `EPDF.TilingGap.tile_gap,
    `EPDF.TilingGap.tile_closed, `EPDF.TilingGap.tile_size, `EPDF.TilingGap.tile_repair,
    `EPDF.TilingGap.tile_preserve, `EPDF.TilingGap.tiles_iff, `EPDF.TilingGap.arbitrary_tile,
    `EPDF.TilingGap.Tiles.swap, `EPDF.TilingGap.simultaneous,
    `EPDF.TilingGap.repair, `EPDF.TilingGap.average_bound, `EPDF.Critical.hajos_bound,
    `EPDF.Critical.period_iff, `EPDF.Critical.period_part, `EPDF.Critical.parts,
    `EPDF.Critical.period_bound, `EPDF.Critical.periods_eq_erase, `EPDF.Critical.periodCount_eq,
    `EPDF.Critical.period_residual, `EPDF.Critical.period_leak, `EPDF.Critical.hajos_pair,
    `EPDF.Critical.hajos_count, `EPDF.Critical.far_periods, `EPDF.Critical.far_aperiodic,
    `EPDF.Critical.period_stability, `EPDF.Critical.hajos_stability, `EPDF.Critical.periodic_eventually_closed,
    `EPDF.Plane.binary_plane, `EPDF.Plane.classification, `EPDF.Plane.straight_iff,
    `EPDF.Critical.plane_distance, `EPDF.Critical.plane_stability,
    `EPDF.Critical.odd_eventually_closed, `EPDF.Critical.small_error_closed,
    `EPDF.Critical.odd_stability, `EPDF.Critical.critical_dichotomy, `EPDF.Critical.dichotomy,
    `EPDF.Critical.odd_gap, `EPDF.Critical.regular_even, `EPDF.Critical.regular_size,
    `EPDF.Critical.three_point_gap, `EPDF.Critical.gap_bound_three,
    `EPDF.Critical.gap_bound, `EPDF.Critical.clean, `EPDF.Critical.bad_cost,
    `EPDF.Critical.means, `EPDF.Critical.centered,
    `EPDF.Critical.leakage_formula, `EPDF.Critical.stable, `EPDF.Critical.reverse_stability,
    `EPDF.Critical.matching_bound, `EPDF.Critical.matched_limit,
    `EPDF.CliqueProof.part_clique, `EPDF.CliqueProof.size_part, `EPDF.CliqueProof.small,
    `EPDF.CliqueProof.through, `EPDF.CliqueProof.finite_cliques, `EPDF.CliqueProof.scaled,
    `EPDF.CliqueProof.unique_large_cliques, `EPDF.CliqueProof.reflect, `EPDF.CliqueProof.subgroup_clique,
    `EPDF.CliqueProof.closed_clique, `EPDF.CliqueProof.two_subgroups, `EPDF.CliqueProof.pair_bound,
    `EPDF.CliqueProof.forced_closure, `EPDF.CliqueProof.common_count, `EPDF.CliqueProof.factor_counts,
    `EPDF.CliqueProof.graph_step, `EPDF.CliqueProof.graph_estimate, `EPDF.CliqueProof.graph_bounds,
    `EPDF.CliqueProof.graph_dichotomy, `EPDF.CliqueProof.graph_critical, `EPDF.CliqueProof.graph_matched,
    `EPDF.CliqueProof.graph_large, `EPDF.CliqueProof.graph_odd, `EPDF.CliqueProof.graph_odd_closed]
  IO.println "```mermaid"
  IO.println "flowchart BT"
  for n in names do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    let refs := info.value.getUsedConstants
    for dep in names do
      if refs.contains dep then
        IO.println s!"  {dep.getString!} --> {n.getString!}"
  IO.println "```"
