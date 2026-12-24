import ReciprocalEquilateralGeometry

open ReciprocalEquilateralGeometry

/-- One theorem for the arithmetic, seven equilateral triangles, six folds,
and six crossing groups. Checked with Lean 4.24.0.

The fold clause proves distance scaling. Nested containment and the derivation
of the crossing heights from the folds remain unproved. The final clause
states the analytic premise for the zeta-zero conclusion. -/
theorem reciprocal_equilateral_construction (path : SevenTrianglePath) :
    let foldContacts := (List.finRange 6).map fun g => path.contact g.castSucc.succ
    (squareSides.map (· ^ 2)).sum = 112 ^ 2 ∧
    originatingMeasures = [1, 4, 9, 12] ∧
    reciprocalSequence = [3, 5, 8, 13, 21] ∧
    stationaryCoordinate = 1 / 2 ∧
    goldenRatio + goldenRatio ^ 2 = 1 ∧
    (∀ i : Fin 7,
      let a := onAxis (path.contact i.castSucc)
      let b := onAxis (path.contact i.succ)
      let c := path.arc i (1 / 2)
      0 < planeSqDist a b ∧ planeSqDist a b = planeSqDist a c ∧
        planeSqDist a b = planeSqDist b c) ∧
    (∀ (i : Fin 7) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (OnStationaryHalfLine (path.arc i t) ↔ t = 0 ∨ t = 1)) ∧
    (∀ g : Fin 6, path.arc g.castSucc 1 = path.arc g.succ 0) ∧
    (∀ p q : PlanePoint,
      planeSqDist (foldAcrossContacts foldContacts p) (foldAcrossContacts foldContacts q) =
        goldenRatio ^ 12 * planeSqDist p q) ∧
    ((List.finRange 6).map (fun g =>
      (((transitionTriangles g).1.val + 1, (transitionTriangles g).2.val + 1),
       ((groupedLobe g 0).val + 1, (groupedLobe g 2).val + 2)))) =
      [((1, 2), (1, 4)), ((2, 3), (4, 7)), ((3, 4), (7, 10)),
       ((4, 5), (10, 13)), ((5, 6), (13, 16)), ((6, 7), (16, 19))] ∧
    (∀ heights : Fin 19 → ℝ, CertifiedZetaHeights heights →
      ∀ i : Fin 19,
        let s := criticalPoint (exactZetaHeights 18 i)
        s.re = 1 / 2 ∧ riemannZeta s = 0) := by
  dsimp only
  refine ⟨square_area, equilateral_separations.2.2.2.2.1, reciprocal_fibonacci.1,
    exact_equilibrium.1, golden_ratio_identities.1, path.equilateral, path.axis_contacts,
    path.shared_contact, ?_, site_groups_follow_seven_triangles, ?_⟩
  · intro p q
    rw [contact_folds_scale_distance, List.length_map, List.length_finRange, ← pow_mul]
  · intro heights cert i
    exact certified_exact_zeta_crossing cert i
