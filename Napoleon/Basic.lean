module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

/-!
# Napoleon's theorem

Equilateral triangles are erected on the sides of an arbitrary triangle in the complex plane.
Their centroids form an equilateral triangle.

The centroid on the directed side from `z` to `w` is

`centroid s z w = (z + w) / 2 + s * I * (w - z)`.

`I * (w - z)` points to the left of the directed segment. The equilateral altitude is `√3 / 2`
times the side, and the centroid sits one third of the way from the side to the new vertex, so
the two classical choices are `s = √3 / 6` and `s = -√3 / 6`. Both satisfy `s ^ 2 = 1 / 12`.

Orientation, proved in `centroid_offset_im` and `outer_centroids_lie_outward`:

* if `0 < s` and `z ≠ w`, the centroid lies strictly to the left of `z → w`;
* if `s < 0`, it lies strictly to the right.

A triangle `ABC` is called positively oriented when `C` lies to the left of `A → B`. For such a
triangle the interior lies to the left of each directed side `A → B`, `B → C`, `C → A`
(`left_im_cycle`). Therefore:

* `innerShift = √3 / 6` is the inward choice;
* `outerShift = -√3 / 6` is the outward choice.

The distance proof does not use that sign. It shows that consecutive edges of the centroid
triangle differ by multiplication with `edgeRotation s = -1/2 - 3 s I`, and that this factor
has norm 1 whenever `s ^ 2 = 1 / 12`. It is then a primitive cube root of unity, so the centroid
triangle is equilateral.
-/

noncomputable section

open Complex

open scoped ComplexConjugate

namespace Napoleon

/-- Inward offset: left of each directed side. Outward for a negatively oriented triangle. -/
def innerShift : ℝ := Real.sqrt 3 / 6

/-- Outward offset for a positively oriented triangle: right of each directed side. -/
def outerShift : ℝ := -Real.sqrt 3 / 6

/-- Centroid of the equilateral triangle on directed side `z → w`, shifted by `s`. -/
def centroid (s : ℝ) (z w : ℂ) : ℂ :=
  (z + w) / 2 + (s : ℂ) * I * (w - z)

/-- Third vertex of that equilateral triangle. The centroid is the average of `z`, `w`, and this
vertex (`centroid_eq_of_apex`). -/
def apex (s : ℝ) (z w : ℂ) : ℂ :=
  (z + w) / 2 + (3 * s : ℂ) * I * (w - z)

/-- `ρ` with `Gc - Gb = ρ (Gb - Ga)` when `s ^ 2 = 1 / 12`. -/
def edgeRotation (s : ℝ) : ℂ :=
  -1 / 2 - 3 * (s : ℂ) * I

/-- Twice the centroid, so the rotation identity can be checked by `ring` without division. -/
def sideSum (s : ℝ) (z w : ℂ) : ℂ :=
  z + w + (2 * s : ℂ) * I * (w - z)

/-- `C` lies strictly to the left of the directed side `A → B`. -/
def positivelyOriented (A B C : ℂ) : Prop :=
  0 < (conj (B - A) * (C - A)).im

lemma innerShift_sq : innerShift ^ 2 = 1 / 12 := by
  unfold innerShift
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma outerShift_sq : outerShift ^ 2 = 1 / 12 := by
  unfold outerShift
  rw [neg_div, neg_sq]
  exact innerShift_sq

lemma innerShift_pos : 0 < innerShift := by
  unfold innerShift
  positivity

lemma outerShift_neg : outerShift < 0 := by
  unfold outerShift
  rw [neg_div]
  exact neg_lt_zero.mpr innerShift_pos

lemma half_three_s_sq {s : ℝ} (hs : s ^ 2 = 1 / 12) :
    (1 / 2 : ℝ) ^ 2 + (3 * s) ^ 2 = 1 := by
  have h3 : (3 * s) ^ 2 = 9 * s ^ 2 := by ring
  rw [h3, hs]
  norm_num

lemma neg_half_three_s_sq {s : ℝ} (hs : s ^ 2 = 1 / 12) :
    (-1 / 2 : ℝ) ^ 2 + (3 * s) ^ 2 = 1 := by
  have hneg : (-1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 := by ring
  rw [hneg]
  exact half_three_s_sq hs

lemma edge_coeff_sq {s : ℝ} (hs : s ^ 2 = 1 / 12) :
    (-1 / 2 : ℝ) ^ 2 + (-3 * s) ^ 2 = 1 := by
  have hneg : (-3 * s) ^ 2 = (3 * s) ^ 2 := by ring
  rw [hneg]
  exact neg_half_three_s_sq hs

/-- `(2 s I) ^ 2 = -1 / 3` when `s ^ 2 = 1 / 12`. -/
lemma two_s_I_sq {s : ℝ} (hs : s ^ 2 = 1 / 12) :
    ((2 * s : ℝ) : ℂ) * I * (((2 * s : ℝ) : ℂ) * I) = -1 / 3 := by
  have hreal : (2 * s) * (2 * s) = (1 : ℝ) / 3 := by
    calc
      (2 * s) * (2 * s) = 4 * s ^ 2 := by ring
      _ = 4 * (1 / 12) := by rw [hs]
      _ = 1 / 3 := by norm_num
  calc
    ((2 * s : ℝ) : ℂ) * I * (((2 * s : ℝ) : ℂ) * I)
        = (((2 * s : ℝ) : ℂ) * ((2 * s : ℝ) : ℂ)) * (I * I) := by ring
    _ = (((2 * s) * (2 * s) : ℝ) : ℂ) * (I * I) := by rw [← ofReal_mul]
    _ = (((2 * s) * (2 * s) : ℝ) : ℂ) * (-1) := by rw [I_mul_I]
    _ = ((1 / 3 : ℝ) : ℂ) * (-1) := by rw [hreal]
    _ = -((1 / 3 : ℝ) : ℂ) := by ring
    _ = -1 / 3 := by
          rw [ofReal_div, ofReal_one]
          have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
          rw [h3, neg_div]

lemma sideSum_lin (t : ℂ) (s : ℝ) (z w : ℂ) (ht : t = (2 * s : ℂ) * I) :
    sideSum s z w = (1 - t) * z + (1 + t) * w := by
  unfold sideSum
  rw [← ht]
  ring

/-- The polynomial identity behind the rotation. `t * t = -1 / 3` kills the right-hand side. -/
lemma rotateFactor (t A B C : ℂ) :
    2 * (((1 - t) * A + (1 + t) * B) - ((1 - t) * C + (1 + t) * A))
        - (-1 - 3 * t) * (((1 - t) * C + (1 + t) * A) - ((1 - t) * B + (1 + t) * C))
      = (1 + 3 * (t * t)) * (A + B - 2 * C) := by
  ring

lemma one_add_three_neg_third : (1 : ℂ) + 3 * (-1 / 3) = 0 := by
  have hr : (1 : ℝ) + 3 * (-1 / 3) = 0 := by norm_num
  have hc :
      (((1 : ℝ) + 3 * (-1 / 3) : ℝ) : ℂ) = (1 : ℂ) + 3 * (-1 / 3) := by
    simp [ofReal_add, ofReal_mul, ofReal_neg, ofReal_div, ofReal_one]
  simpa [hc] using congrArg (fun r : ℝ => (r : ℂ)) hr

lemma edgeRotation_div (s : ℝ) :
    edgeRotation s = (-1 - 3 * ((2 * s : ℂ) * I)) / 2 := by
  unfold edgeRotation
  field_simp

lemma sideSum_step {s : ℝ} (hs : s ^ 2 = 1 / 12) (A B C : ℂ) :
    sideSum s A B - sideSum s C A
      = edgeRotation s * (sideSum s C A - sideSum s B C) := by
  set t : ℂ := (2 * s : ℂ) * I
  have ht2 : t * t = -1 / 3 := by
    simpa [t] using two_s_I_sq hs
  have hSab : sideSum s A B = (1 - t) * A + (1 + t) * B := sideSum_lin t s A B rfl
  have hSbc : sideSum s B C = (1 - t) * B + (1 + t) * C := sideSum_lin t s B C rfl
  have hSca : sideSum s C A = (1 - t) * C + (1 + t) * A := sideSum_lin t s C A rfl
  have hdiff :
      2 * (sideSum s A B - sideSum s C A)
          - (-1 - 3 * t) * (sideSum s C A - sideSum s B C)
        = 0 := by
    rw [hSab, hSbc, hSca, rotateFactor, ht2, one_add_three_neg_third, zero_mul]
  have hscaled :
      2 * (sideSum s A B - sideSum s C A)
        = (-1 - 3 * t) * (sideSum s C A - sideSum s B C) := by
    rwa [sub_eq_zero] at hdiff
  calc
    sideSum s A B - sideSum s C A
        = (2 * (sideSum s A B - sideSum s C A)) / 2 := by field_simp
    _ = ((-1 - 3 * t) * (sideSum s C A - sideSum s B C)) / 2 := by rw [hscaled]
    _ = ((-1 - 3 * t) / 2) * (sideSum s C A - sideSum s B C) := by rw [mul_div_right_comm]
    _ = edgeRotation s * (sideSum s C A - sideSum s B C) := by
          rw [← edgeRotation_div]

lemma centroid_eq_sideSum (s : ℝ) (z w : ℂ) :
    centroid s z w = sideSum s z w / 2 := by
  unfold centroid sideSum
  field_simp

lemma centroid_step {s : ℝ} (hs : s ^ 2 = 1 / 12) (A B C : ℂ) :
    centroid s A B - centroid s C A
      = edgeRotation s * (centroid s C A - centroid s B C) := by
  rw [centroid_eq_sideSum, centroid_eq_sideSum, centroid_eq_sideSum]
  have h := sideSum_step hs A B C
  calc
    sideSum s A B / 2 - sideSum s C A / 2
        = (sideSum s A B - sideSum s C A) / 2 := by rw [div_sub_div_same]
    _ = (edgeRotation s * (sideSum s C A - sideSum s B C)) / 2 := by rw [h]
    _ = edgeRotation s * ((sideSum s C A - sideSum s B C) / 2) := by rw [mul_div_assoc]
    _ = edgeRotation s * (sideSum s C A / 2 - sideSum s B C / 2) := by rw [div_sub_div_same]

lemma edgeRotation_coords (s : ℝ) :
    edgeRotation s = ((-1 / 2 : ℝ) : ℂ) + ((-3 * s : ℝ) : ℂ) * I := by
  unfold edgeRotation
  apply ext
  · simp [add_re, sub_re, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, ofReal_div, ofReal_neg,
      ofReal_one, ofReal_mul]
  · simp [add_im, sub_im, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, ofReal_div, ofReal_neg,
      ofReal_one, ofReal_mul]

lemma edgeRotation_norm {s : ℝ} (hs : s ^ 2 = 1 / 12) : ‖edgeRotation s‖ = 1 := by
  rw [edgeRotation_coords, norm_def, normSq_add_mul_I, edge_coeff_sq hs, Real.sqrt_one]

/-- For any real offset with `s ^ 2 = 1 / 12`, the three centroids form an equilateral triangle.
`Ga` is the centroid on side `BC`, `Gb` on `CA`, `Gc` on `AB`. -/
theorem napoleon_of_offset {s : ℝ} (hs : s ^ 2 = 1 / 12) (A B C : ℂ) :
    dist (centroid s B C) (centroid s C A) = dist (centroid s C A) (centroid s A B) ∧
      dist (centroid s C A) (centroid s A B) = dist (centroid s A B) (centroid s B C) := by
  have hρ : ‖edgeRotation s‖ = 1 := edgeRotation_norm hs
  have hGB : centroid s A B - centroid s C A
      = edgeRotation s * (centroid s C A - centroid s B C) :=
    centroid_step hs A B C
  have hAG : centroid s B C - centroid s A B
      = edgeRotation s * (centroid s A B - centroid s C A) :=
    centroid_step hs B C A
  have d1 : dist (centroid s C A) (centroid s B C) = dist (centroid s A B) (centroid s C A) := by
    rw [dist_eq, dist_eq, hGB, Complex.norm_mul, hρ, one_mul]
  have d2 : dist (centroid s A B) (centroid s C A) = dist (centroid s B C) (centroid s A B) := by
    rw [dist_eq, dist_eq, hAG, Complex.norm_mul, hρ, one_mul]
  refine ⟨?_, ?_⟩
  · calc
      dist (centroid s B C) (centroid s C A)
          = dist (centroid s C A) (centroid s B C) := dist_comm _ _
      _ = dist (centroid s A B) (centroid s C A) := d1
      _ = dist (centroid s C A) (centroid s A B) := dist_comm _ _
  · calc
      dist (centroid s C A) (centroid s A B)
          = dist (centroid s A B) (centroid s C A) := dist_comm _ _
      _ = dist (centroid s B C) (centroid s A B) := d2
      _ = dist (centroid s A B) (centroid s B C) := dist_comm _ _

/-- Outer Napoleon triangle.
`Ga = centroid outerShift B C`, `Gb = centroid outerShift C A`, `Gc = centroid outerShift A B`,
with `outerShift = -√3 / 6`. Then `dist Ga Gb = dist Gb Gc` and `dist Gb Gc = dist Gc Ga`.
For a positively oriented triangle this is the outward erection
(`outer_centroids_lie_outward`). -/
theorem napoleon_outer (A B C : ℂ) :
    dist (centroid outerShift B C) (centroid outerShift C A) =
        dist (centroid outerShift C A) (centroid outerShift A B) ∧
      dist (centroid outerShift C A) (centroid outerShift A B) =
        dist (centroid outerShift A B) (centroid outerShift B C) :=
  napoleon_of_offset outerShift_sq A B C

/-- Inner Napoleon triangle.
`Ga = centroid innerShift B C`, `Gb = centroid innerShift C A`, `Gc = centroid innerShift A B`,
with `innerShift = √3 / 6`. Then `dist Ga Gb = dist Gb Gc` and `dist Gb Gc = dist Gc Ga`.
For a positively oriented triangle this is the inward erection
(`inner_centroids_lie_inward`). -/
theorem napoleon_inner (A B C : ℂ) :
    dist (centroid innerShift B C) (centroid innerShift C A) =
        dist (centroid innerShift C A) (centroid innerShift A B) ∧
      dist (centroid innerShift C A) (centroid innerShift A B) =
        dist (centroid innerShift A B) (centroid innerShift B C) :=
  napoleon_of_offset innerShift_sq A B C

/-- Same statement as `napoleon_outer`.
W. Rutherford asked for a proof of this geometry as question 1439 in *The Ladies' Diary* for
1825. The kernel accepts the declaration name `rutherford_1825_question_1439` and the name
`napoleon_outer` identically: this proof is the term `napoleon_outer`. -/
theorem rutherford_1825_question_1439 (A B C : ℂ) :
    dist (centroid outerShift B C) (centroid outerShift C A) =
        dist (centroid outerShift C A) (centroid outerShift A B) ∧
      dist (centroid outerShift C A) (centroid outerShift A B) =
        dist (centroid outerShift A B) (centroid outerShift B C) :=
  napoleon_outer A B C

/-! ### The erected triangles are equilateral -/

lemma centroid_eq_of_apex (s : ℝ) (z w : ℂ) :
    centroid s z w = (z + w + apex s z w) / 3 := by
  unfold centroid apex
  field_simp
  ring

lemma ofReal_half : (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) :=
  (ofReal_div (1 : ℝ) (2 : ℝ)).symm

lemma factor_norm {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖((a : ℂ) + (b : ℂ) * I)‖ = 1 := by
  rw [norm_def, normSq_add_mul_I, hab, Real.sqrt_one]

lemma apex_sub_left (s : ℝ) (z w : ℂ) :
    apex s z w - z = (w - z) * ((1 : ℂ) / 2 + (3 : ℂ) * s * I) := by
  unfold apex
  field_simp
  ring

lemma apex_sub_right (s : ℝ) (z w : ℂ) :
    apex s z w - w = (w - z) * ((-1 : ℂ) / 2 + (3 : ℂ) * s * I) := by
  unfold apex
  field_simp
  ring

lemma left_factor_repr (s : ℝ) :
    (1 : ℂ) / 2 + (3 : ℂ) * s * I = ((1 / 2 : ℝ) : ℂ) + ((3 * s : ℝ) : ℂ) * I := by
  rw [ofReal_half]
  have h3 : (3 : ℂ) * s = ((3 * s : ℝ) : ℂ) := (ofReal_mul (3 : ℝ) s).symm
  rw [h3]

lemma right_factor_repr (s : ℝ) :
    (-1 : ℂ) / 2 + (3 : ℂ) * s * I = ((-1 / 2 : ℝ) : ℂ) + ((3 * s : ℝ) : ℂ) * I := by
  have hneg : (-1 : ℂ) / 2 = ((-1 / 2 : ℝ) : ℂ) := by
    rw [neg_div, ofReal_half, ← ofReal_neg]
    congr 1
    ring
  rw [hneg]
  have h3 : (3 : ℂ) * s = ((3 * s : ℝ) : ℂ) := (ofReal_mul (3 : ℝ) s).symm
  rw [h3]

/-- `apex s z w` completes an equilateral triangle on `z w` whenever `s ^ 2 = 1 / 12`. -/
theorem apex_equilateral {s : ℝ} (hs : s ^ 2 = 1 / 12) (z w : ℂ) :
    dist z (apex s z w) = dist z w ∧ dist w (apex s z w) = dist z w := by
  have hleft : ‖apex s z w - z‖ = ‖w - z‖ := by
    rw [apex_sub_left, Complex.norm_mul, left_factor_repr,
      factor_norm (half_three_s_sq hs), mul_one]
  have hright : ‖apex s z w - w‖ = ‖w - z‖ := by
    rw [apex_sub_right, Complex.norm_mul, right_factor_repr,
      factor_norm (neg_half_three_s_sq hs), mul_one]
  constructor
  · rw [dist_eq, dist_eq, norm_sub_rev, hleft, norm_sub_rev]
  · rw [dist_eq, dist_eq, norm_sub_rev, hright, norm_sub_rev]

/-! ### Which sign is outward -/

lemma centroid_sub_endpoint (s : ℝ) (z w : ℂ) :
    centroid s z w - z = (w - z) * ((1 : ℂ) / 2 + (s : ℂ) * I) := by
  unfold centroid
  field_simp
  ring

lemma half_add_s_im (s : ℝ) : ((1 : ℂ) / 2 + (s : ℂ) * I).im = s := by
  rw [ofReal_half]
  simp [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]

/-- Signed height of the centroid off the directed side, as an imaginary part.
Positive means the centroid is to the left of `z → w`. -/
theorem centroid_offset_im (s : ℝ) (z w : ℂ) :
    (conj (w - z) * (centroid s z w - z)).im = normSq (w - z) * s := by
  rw [centroid_sub_endpoint, ← mul_assoc, ← normSq_eq_conj_mul_self, im_ofReal_mul, half_add_s_im]

lemma centroid_strictLeft {s : ℝ} {z w : ℂ} (hs : 0 < s) (hzw : z ≠ w) :
    0 < (conj (w - z) * (centroid s z w - z)).im := by
  rw [centroid_offset_im]
  exact mul_pos (normSq_pos.mpr (sub_ne_zero.mpr hzw.symm)) hs

lemma centroid_strictRight {s : ℝ} {z w : ℂ} (hs : s < 0) (hzw : z ≠ w) :
    (conj (w - z) * (centroid s z w - z)).im < 0 := by
  rw [centroid_offset_im]
  exact mul_neg_of_pos_of_neg (normSq_pos.mpr (sub_ne_zero.mpr hzw.symm)) hs

lemma conj_conj_id (u : ℂ) : conj (conj u) = u := by
  apply Complex.ext <;> simp

/-- The signed area at `A` equals the left-of-side test for the opposite side `B → C`.
Cycling the vertices gives the same value on every side. -/
theorem left_im_cycle (A B C : ℂ) :
    (conj (B - A) * (C - A)).im = (conj (C - B) * (A - B)).im := by
  set u := B - A
  set v := C - A
  have hCB : C - B = v - u := by simp [u, v]
  have hAB : A - B = -u := by simp [u]
  rw [hCB, hAB]
  have key : conj (v - u) * -u = -(conj v * u) + (normSq u : ℂ) := by
    calc
      conj (v - u) * -u = (conj v - conj u) * -u := by rw [map_sub]
      _ = -(conj v * u) + conj u * u := by ring
      _ = -(conj v * u) + (normSq u : ℂ) := by rw [← normSq_eq_conj_mul_self]
  have hconj : conj v * u = conj (conj u * v) := by
    rw [mul_comm]
    conv_lhs => rw [← conj_conj_id u]
    exact (map_mul conj (conj u) v).symm
  rw [key, add_im, ofReal_im, add_zero, neg_im, hconj, conj_im]
  ring

theorem positivelyOriented_vertices_ne {A B C : ℂ} (h : positivelyOriented A B C) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  unfold positivelyOriented at h
  have hBC : (conj (C - B) * (A - B)).im = (conj (B - A) * (C - A)).im :=
    (left_im_cycle A B C).symm
  have hCA : (conj (A - C) * (B - C)).im = (conj (C - B) * (A - B)).im :=
    (left_im_cycle B C A).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hAB
    have : (conj (B - A) * (C - A)).im = 0 := by simp [hAB]
    linarith
  · intro hBC'
    have : (conj (C - B) * (A - B)).im = 0 := by simp [hBC']
    linarith
  · intro hCA'
    have : (conj (A - C) * (B - C)).im = 0 := by simp [hCA']
    linarith

/-- For a positively oriented triangle, each outer centroid lies strictly to the right of its
directed side, while the opposite vertex lies strictly to the left. Right of the boundary is
outside the triangle, so `outerShift` is the outward erection. -/
theorem outer_centroids_lie_outward {A B C : ℂ} (h : positivelyOriented A B C) :
    let s := outerShift
    0 < (conj (C - B) * (A - B)).im ∧
        (conj (C - B) * (centroid s B C - B)).im < 0 ∧
      0 < (conj (A - C) * (B - C)).im ∧
        (conj (A - C) * (centroid s C A - C)).im < 0 ∧
      0 < (conj (B - A) * (C - A)).im ∧
        (conj (B - A) * (centroid s A B - A)).im < 0 := by
  intro s
  have hne := positivelyOriented_vertices_ne h
  have hBC : 0 < (conj (C - B) * (A - B)).im := by
    rw [← left_im_cycle A B C]; exact h
  have hCA : 0 < (conj (A - C) * (B - C)).im := by
    rw [← left_im_cycle B C A]; exact hBC
  refine ⟨hBC, ?_, hCA, ?_, h, ?_⟩
  · simpa [s] using centroid_strictRight outerShift_neg hne.2.1
  · simpa [s] using centroid_strictRight outerShift_neg hne.2.2
  · simpa [s] using centroid_strictRight outerShift_neg hne.1

/-- For a positively oriented triangle, each inner centroid lies strictly to the left of its
directed side, on the same side as the opposite vertex. That is the inward erection. -/
theorem inner_centroids_lie_inward {A B C : ℂ} (h : positivelyOriented A B C) :
    let s := innerShift
    0 < (conj (C - B) * (A - B)).im ∧
        0 < (conj (C - B) * (centroid s B C - B)).im ∧
      0 < (conj (A - C) * (B - C)).im ∧
        0 < (conj (A - C) * (centroid s C A - C)).im ∧
      0 < (conj (B - A) * (C - A)).im ∧
        0 < (conj (B - A) * (centroid s A B - A)).im := by
  intro s
  have hne := positivelyOriented_vertices_ne h
  have hBC : 0 < (conj (C - B) * (A - B)).im := by
    rw [← left_im_cycle A B C]; exact h
  have hCA : 0 < (conj (A - C) * (B - C)).im := by
    rw [← left_im_cycle B C A]; exact hBC
  refine ⟨hBC, ?_, hCA, ?_, h, ?_⟩
  · simpa [s] using centroid_strictLeft innerShift_pos hne.2.1
  · simpa [s] using centroid_strictLeft innerShift_pos hne.2.2
  · simpa [s] using centroid_strictLeft innerShift_pos hne.1

/-! ### A concrete triangle -/

lemma centroid_zero_one (s : ℝ) :
    centroid s 0 1 = (1 : ℂ) / 2 + (s : ℂ) * I := by
  unfold centroid
  field_simp
  ring

lemma centroid_I_zero (s : ℝ) :
    centroid s I 0 = (s : ℂ) + ((1 : ℂ) / 2) * I := by
  unfold centroid
  calc
    (I + 0) / 2 + (s : ℂ) * I * (0 - I)
        = I / 2 + (s : ℂ) * (-(I * I)) := by ring
    _ = I / 2 + (s : ℂ) * (-(-1)) := by rw [I_mul_I]
    _ = (s : ℂ) + ((1 : ℂ) / 2) * I := by ring

lemma zero_one_I_side_re (s : ℝ) :
    (centroid s 0 1 - centroid s I 0).re = 1 / 2 - s := by
  rw [centroid_zero_one, centroid_I_zero, ofReal_half]
  simp [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]

/-- The right isosceles triangle `0`, `1`, `I` is positively oriented, and both of its Napoleon
sides are nonzero. -/
theorem right_isosceles_napoleon_nontrivial :
    positivelyOriented (0 : ℂ) 1 I ∧
      (dist (centroid outerShift (1 : ℂ) I) (centroid outerShift I 0) =
          dist (centroid outerShift I 0) (centroid outerShift 0 1) ∧
        dist (centroid outerShift I 0) (centroid outerShift 0 1) =
          dist (centroid outerShift 0 1) (centroid outerShift (1 : ℂ) I) ∧
        dist (centroid outerShift I 0) (centroid outerShift 0 1) ≠ 0) ∧
      (dist (centroid innerShift (1 : ℂ) I) (centroid innerShift I 0) =
          dist (centroid innerShift I 0) (centroid innerShift 0 1) ∧
        dist (centroid innerShift I 0) (centroid innerShift 0 1) =
          dist (centroid innerShift 0 1) (centroid innerShift (1 : ℂ) I) ∧
        dist (centroid innerShift I 0) (centroid innerShift 0 1) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold positivelyOriented
    simp [sub_zero, one_mul, I_im]
  · refine ⟨(napoleon_outer 0 1 I).1, (napoleon_outer 0 1 I).2, ?_⟩
    rw [Complex.dist_eq, ne_eq, norm_eq_zero]
    intro hzero
    have hdiff : centroid outerShift 0 1 - centroid outerShift I 0 = 0 := by
      rw [← neg_sub, hzero, neg_zero]
    have hr := congrArg re hdiff
    rw [zero_re, zero_one_I_side_re] at hr
    have hpos : 0 < 1 / 2 - outerShift := by
      unfold outerShift
      have : 1 / 2 - (-Real.sqrt 3 / 6) = 1 / 2 + Real.sqrt 3 / 6 := by ring
      rw [this]
      positivity
    linarith
  · refine ⟨(napoleon_inner 0 1 I).1, (napoleon_inner 0 1 I).2, ?_⟩
    rw [Complex.dist_eq, ne_eq, norm_eq_zero]
    intro hzero
    have hdiff : centroid innerShift 0 1 - centroid innerShift I 0 = 0 := by
      rw [← neg_sub, hzero, neg_zero]
    have hr := congrArg re hdiff
    rw [zero_re, zero_one_I_side_re] at hr
    have hlt : Real.sqrt 3 < 3 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)
    have hpos : 0 < 1 / 2 - innerShift := by
      unfold innerShift
      have heq : 1 / 2 - Real.sqrt 3 / 6 = (3 - Real.sqrt 3) / 6 := by ring
      rw [heq]
      exact div_pos (sub_pos.mpr hlt) (by norm_num)
    linarith

end Napoleon
