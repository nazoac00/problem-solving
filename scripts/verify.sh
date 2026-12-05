#!/bin/sh
set -eu

case "${1:-}" in
  "") ;;
  --full) ;;
  *) echo "usage: sh scripts/verify.sh [--full]" >&2; exit 2 ;;
esac

lake --wfail build Cologne

lake env leanchecker Cologne
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import all Cologne
import Lean.Util.CollectAxioms
open Lean Elab Command

-- Check the public theorem against the explicit, unbounded problem statement.
example : ∀ (S : Finset Cologne.Cell) (u v : Cologne.Split S),
    (u.first = v.first ∧ u.second = v.second) ∨
    (u.first = v.second ∧ u.second = v.first) := Cologne.uniqueness

#check Cologne.uniqueness
#print axioms Cologne.uniqueness
#check Cologne.polyomino_uniqueness
#print axioms Cologne.polyomino_uniqueness

run_cmd do
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let required := [``Cologne.LatticeCrossing.square_zero, ``Cologne.walk_meets_quarter, ``Cologne.uniqueness_same_center,
      ``Cologne.four_intersections, ``Cologne.core_first, ``Cologne.core_second,
      ``Cologne.equal_projections, ``Cologne.remainder_strictly_inside,
      ``Cologne.support_exists, ``Cologne.support_sides, ``Cologne.support_sum_strict,
      ``Cologne.geometric_image_iff_offset, ``Cologne.centers_midpoint,
      ``Cologne.at_most_two_centers, ``Cologne.uniqueness_of_symmetric_piece,
      ``Cologne.same_partition_iff_symmetric,
      ``Cologne.uniqueness_iff_distinct_centers_symmetric, ``Cologne.half_exterior,
      ``Cologne.remainder_partner_exterior, ``Cologne.strip_paths_meet,
      ``Cologne.nonnearest_lattice_misses_neighbor, ``Cologne.no_triple_contact,
      ``Cologne.exists_contact_level, ``Cologne.protected_of_outside_components,
      ``Cologne.common_interface_winding, ``Cologne.outsideComponent_of_tour,
      ``Cologne.exterior_connected, ``Cologne.same_circuit_of_paths,
      ``Cologne.all_interface_sides_same_circuit, ``Cologne.interface_start_unique,
      ``Cologne.face_tour_at_most_two_changes, ``Cologne.outsideComponent_of_faceTour,
      ``Cologne.exposed_iff_exterior_neighbor, ``Cologne.exterior_face_tour,
      ``Cologne.outsideComponent_exists, ``Cologne.distinct_splits_force_protected_region,
      ``Cologne.quarter_copies_exterior, ``Cologne.holeFill_quarter_disjoint,
      ``Cologne.periodic_paths_cross, ``Cologne.closest_packing_copy, ``Cologne.lattice_packing,
      ``Cologne.center_mem_holeFill, ``Cologne.filledCells_connected, ``Cologne.filled_grid_packing,
      ``Cologne.grid_packing, ``Cologne.distinct_splits_force_packing, ``Cologne.support_width_ge_separation,
      ``Cologne.RefinementMap.extreme_parent, ``Cologne.RefinementMap.no_escape,
      ``Cologne.RefinementMap.no_compression, ``Cologne.CellReplacement.refinement,
      ``Cologne.LatticeShift.refinement, ``Cologne.LocalMotions.compatible, ``Cologne.route_around_obstacles,
      ``Cologne.physical_grid_packing, ``Cologne.buffered_physical_packing, ``Cologne.Template.clearance,
      ``Cologne.protected_board_exists, ``Cologne.ProtectedBoard.escape_routes,
      ``Cologne.TransportState.advance, ``Cologne.TransportState.follow, ``Cologne.TransportState.bound,
      ``Cologne.canMove_along_lane, ``Cologne.uniqueness, ``Cologne.geometric_uniqueness,
      ``Cologne.offset_of_footprints, ``Cologne.polyomino_uniqueness]
  let env ← getEnv
  let some idx := env.getModuleIdx? `Cologne | throwError "The Cologne module was not loaded."
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if env.getModuleIdxFor? name == some idx then acc.push name else acc
  unless required.all names.contains do
    throwError "Some required results are missing from the Cologne module."
  for name in names do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {name}: {axioms}"
    if required.contains name then logInfo m!"{name}: {axioms}"
  logInfo m!"Checked the axiom dependencies of all {names.size} declarations from Cologne."
LEAN
