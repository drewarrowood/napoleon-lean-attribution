# Axiom report

Command, after `lake build` on the pinned toolchain (Lean `v4.36.0`, Mathlib `v4.36.0`, manifest revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
lake env lean Napoleon/Axioms.lean
```

`#print axioms` lines from that run:

```text
'Napoleon.napoleon_of_offset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.napoleon_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.napoleon_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.rutherford_1825_question_1439' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.apex_equilateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.centroid_offset_im' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.left_im_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.outer_centroids_lie_outward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.inner_centroids_lie_inward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.positivelyOriented_vertices_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Napoleon.right_isosceles_napoleon_nontrivial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard axioms. No declaration above depends on any other axiom.
