module

import Napoleon.Basic

/-!
Axiom report for the main declarations. `scripts/check_axioms.sh` elaborates this file and
checks that every reported dependency is one of `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms Napoleon.napoleon_of_offset
#print axioms Napoleon.napoleon_outer
#print axioms Napoleon.napoleon_inner
#print axioms Napoleon.rutherford_1825_question_1439
#print axioms Napoleon.apex_equilateral
#print axioms Napoleon.centroid_offset_im
#print axioms Napoleon.left_im_cycle
#print axioms Napoleon.outer_centroids_lie_outward
#print axioms Napoleon.inner_centroids_lie_inward
#print axioms Napoleon.positivelyOriented_vertices_ne
#print axioms Napoleon.right_isosceles_napoleon_nontrivial
