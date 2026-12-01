import Research
import Lean.Util.CollectAxioms

/-! Run after building the default target. Reject any dependency outside the
standard Lean foundations and print the dependencies of the main results. -/
run_cmd
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[``Mathar.height_stack, ``Mathar.phase_complete, ``Mathar.phase_unique,
    ``Mathar.vertical_cell_reflection, ``Mathar.horizontal_cell_reflection,
    ``Mathar.boards_multiple, ``Mathar.boards_other, ``Mathar.junctions_expand,
    ``Mathar.congruent_iff, ``Mathar.board_orbit, ``Mathar.gridSeries_eq,
    ``Mathar.series_embedding_injective, ``Mathar.conjecture25, ``Mathar.conjecture26,
    ``Mathar.conjecture27, ``Mathar.conjecture28, ``Mathar.conjecture29, ``Mathar.conjecture30]
  for decl in results do
    for dependency in (← Lean.collectAxioms decl) do
      unless permitted.contains dependency do
        throwError "unexpected axiom {dependency} in {decl}"

#print axioms Mathar.boards_multiple
#print axioms Mathar.boards_other
#print axioms Mathar.junctions_expand
#print axioms Mathar.board_orbit
#print axioms Mathar.gridSeries_eq
#print axioms Mathar.conjecture25
#print axioms Mathar.conjecture26
#print axioms Mathar.conjecture27
#print axioms Mathar.conjecture28
#print axioms Mathar.conjecture29
#print axioms Mathar.conjecture30
