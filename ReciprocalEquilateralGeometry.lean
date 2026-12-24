import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.List.Sort
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reciprocal equilateral geometry

Exact certificates for the square, the originating equilateral geometry, the
reciprocal arithmetic, and the wave on the critical half-line.
-/

namespace ReciprocalEquilateralGeometry

section Square

def squareSides : List ℕ :=
  [2, 4, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19, 24, 25, 27, 29, 33, 35, 37, 42, 50]

theorem square_sizes :
    squareSides.length = 21 ∧ squareSides.Nodup := by decide

theorem square_area : (squareSides.map (· ^ 2)).sum = 112 ^ 2 := by decide

theorem square_boundary_sums :
    50 + 35 + 27 = (112 : ℕ) ∧ 50 + 29 + 33 = 112 ∧
    33 + 37 + 42 = 112 ∧ 27 + 19 + 24 + 42 = 112 := by decide

structure AdditiveTriple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

/-- Each summand pair is in increasing order. The sum is determined by the pair. -/
def additiveTriples : List AdditiveTriple :=
  squareSides.flatMap fun a =>
    squareSides.filterMap fun b =>
      if a < b ∧ a + b ∈ squareSides then some ⟨a, b, a + b⟩ else none

def AdditiveTriple.allEven (r : AdditiveTriple) : Bool :=
  r.a % 2 == 0 && r.b % 2 == 0 && r.c % 2 == 0

theorem additive_triples_iff (r : AdditiveTriple) :
    r ∈ additiveTriples ↔ r.a ∈ squareSides ∧ r.b ∈ squareSides ∧
      r.a < r.b ∧ r.c ∈ squareSides ∧ r.a + r.b = r.c := by
  rcases r with ⟨a, b, c⟩
  simp only [additiveTriples, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    split at h
    · case isTrue hxy =>
        cases h
        exact ⟨hx, hy, hxy.1, hxy.2, rfl⟩
    · contradiction
  · rintro ⟨ha, hb, hab, hc, rfl⟩
    exact ⟨a, ha, b, hb, if_pos ⟨hab, hc⟩⟩

theorem additive_triple_counts :
    additiveTriples.length = 56 ∧
    additiveTriples.filter AdditiveTriple.allEven =
      [⟨2, 4, 6⟩, ⟨2, 6, 8⟩, ⟨2, 16, 18⟩, ⟨6, 18, 24⟩,
       ⟨8, 16, 24⟩, ⟨8, 42, 50⟩, ⟨18, 24, 42⟩] ∧
    (additiveTriples.filter (fun r => !r.allEven)).length = 49 ∧
    (additiveTriples.map (fun _ => 2)).sum = 112 ∧
    (additiveTriples.map (fun _ => 3)).sum = 168 := by decide

/-- A cover lists its triples by increasing least entry. At each step the least
uncovered measure is the first entry of its triple. -/
def additivePartitions : ℕ → List ℕ → List (List AdditiveTriple)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, a :: rest =>
      additiveTriples.flatMap fun r =>
        if r.a = a ∧ r.b ∈ rest ∧ r.c ∈ rest then
          (additivePartitions fuel ((rest.erase r.b).erase r.c)).map (r :: ·)
        else []

/-- Membership in the enumeration is equivalent to a canonical cover that
uses at most the supplied number of triples. -/
def IsAdditivePartition : List ℕ → List AdditiveTriple → Prop
  | [], [] => True
  | a :: rest, r :: rows =>
      r ∈ additiveTriples ∧ r.a = a ∧ r.b ∈ rest ∧ r.c ∈ rest ∧
        IsAdditivePartition ((rest.erase r.b).erase r.c) rows
  | _, _ => False

theorem mem_additivePartitions_iff (fuel : ℕ) (sides : List ℕ) (rows : List AdditiveTriple) :
    rows ∈ additivePartitions fuel sides ↔
      IsAdditivePartition sides rows ∧ rows.length ≤ fuel := by
  induction fuel generalizing sides rows with
  | zero =>
    cases sides <;> cases rows <;> simp [additivePartitions, IsAdditivePartition]
  | succ fuel ih =>
    cases sides with
    | nil => cases rows <;> simp [additivePartitions, IsAdditivePartition]
    | cons a rest =>
      cases rows with
      | nil =>
        simp only [additivePartitions, List.mem_flatMap, IsAdditivePartition, false_and,
          iff_false]
        rintro ⟨r, _, hr⟩
        split at hr <;> simp at hr
      | cons r rows =>
        simp only [additivePartitions, List.mem_flatMap, IsAdditivePartition, List.length_cons,
          Nat.succ_le_succ_iff]
        constructor
        · rintro ⟨q, hq, hpart⟩
          split at hpart
          · case isTrue h =>
              obtain ⟨tail, ht, heq⟩ := List.mem_map.mp hpart
              cases heq
              have hh := (ih _ _).mp ht
              exact ⟨⟨hq, h.1, h.2.1, h.2.2, hh.1⟩, hh.2⟩
          · simp at hpart
        · rintro ⟨⟨hr, ha, hb, hc, hrows⟩, hlen⟩
          refine ⟨r, hr, ?_⟩
          rw [if_pos ⟨ha, hb, hc⟩]
          exact List.mem_map.mpr ⟨rows, (ih _ _).mpr ⟨hrows, hlen⟩, rfl⟩

theorem additive_partitions_count :
    (additivePartitions 7 squareSides).length = 14 ∧
    (additivePartitions 7 squareSides).Nodup := by native_decide

def signedRows : List (ℤ × ℤ × ℤ) :=
  [(15, 35, -50), (42, -25, -17), (-33, 37, -4), (-2, -27, 29),
   (-24, 6, 18), (11, -19, 8), (-9, -7, 16)]

theorem signed_partition_certificate :
    signedRows.all (fun (x, y, z) => decide (x + y + z = 0)) = true ∧
    (signedRows.map fun (x, _, _) => x).sum = 0 ∧
    (signedRows.map fun (_, y, _) => y).sum = 0 ∧
    (signedRows.map fun (_, _, z) => z).sum = 0 ∧
    (signedRows.flatMap fun (x, y, z) => [x.natAbs, y.natAbs, z.natAbs]).insertionSort (· ≤ ·)
      = squareSides ∧
    (signedRows.map fun (x, y, z) => x ^ 2 + y ^ 2 + z ^ 2)
      = [3950, 2678, 2474, 1574, 936, 546, 386] ∧
    (signedRows.map fun (x, y, z) => x ^ 2 + y ^ 2 + z ^ 2).sum = 112 ^ 2 := by decide

end Square

section Equilateral

structure LatticePoint where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace LatticePoint

def add (p q : LatticePoint) : LatticePoint := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def scale (k : ℤ) (p : LatticePoint) : LatticePoint := ⟨k * p.x, k * p.y, k * p.z⟩
def div (p : LatticePoint) (k : ℤ) : LatticePoint := ⟨p.x / k, p.y / k, p.z / k⟩

def sqDist (p q : LatticePoint) : ℤ :=
  (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2

end LatticePoint

abbrev vertexA : LatticePoint := ⟨6, 0, 0⟩
abbrev vertexB : LatticePoint := ⟨0, 6, 0⟩
abbrev vertexC : LatticePoint := ⟨0, 0, 6⟩
abbrev midpointAB : LatticePoint := (vertexA.add vertexB).div 2
abbrev midpointBC : LatticePoint := (vertexB.add vertexC).div 2
abbrev midpointCA : LatticePoint := (vertexC.add vertexA).div 2
abbrev origin : LatticePoint := ((vertexA.add vertexB).add vertexC).div 3

def loci : List LatticePoint :=
  [vertexA, vertexB, vertexC, midpointAB, midpointBC, midpointCA, origin]

theorem loci_certificate :
    loci.Nodup ∧
    loci.all (fun p => decide (p.x + p.y + p.z = 6)) = true ∧
    midpointAB.scale 2 = vertexA.add vertexB ∧
    midpointBC.scale 2 = vertexB.add vertexC ∧
    midpointCA.scale 2 = vertexC.add vertexA ∧
    origin.scale 3 = (vertexA.add vertexB).add vertexC := by decide

/-- Pairs of distinct positions, each taken in its original order. -/
def unorderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ unorderedPairs rest

def baseMeasure : ℤ := origin.sqDist midpointAB

def originatingMeasures : List ℤ :=
  [origin.sqDist midpointAB, origin.sqDist vertexA, vertexA.sqDist midpointBC,
   vertexA.sqDist vertexB].map (· / baseMeasure)

theorem equilateral_separations :
    baseMeasure = 6 ∧
    vertexA.sqDist vertexB = 72 ∧ vertexB.sqDist vertexC = 72 ∧
    vertexC.sqDist vertexA = 72 ∧
    originatingMeasures = [1, 4, 9, 12] ∧
    (((unorderedPairs loci).map fun (p, q) => p.sqDist q).insertionSort (· ≤ ·) =
      [6, 6, 6, 18, 18, 18, 18, 18, 18, 18, 18, 18, 24, 24, 24, 54, 54, 54, 72, 72, 72]) := by
  decide

structure LatticeTriangle where
  a : LatticePoint
  b : LatticePoint
  c : LatticePoint
  deriving DecidableEq

namespace LatticeTriangle

/-- A grid point at exact barycentric coordinates ((n-i-j)/n, i/n, j/n).
All calls in the construction have integral coordinates at the chosen scale. -/
def gridPoint (t : LatticeTriangle) (n i j : ℕ) : LatticePoint :=
  (((t.a.scale ((n : ℤ) - i - j)).add (t.b.scale i)).add (t.c.scale j)).div n

/-- The two orientations of the triangular grid inside the parent triangle. -/
def subdivide (t : LatticeTriangle) (n : ℕ) : List LatticeTriangle :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).flatMap fun j =>
      let p := t.gridPoint n
      let up : LatticeTriangle := ⟨p i j, p (i + 1) j, p i (j + 1)⟩
      if i + j + 1 < n then
        [up, ⟨p (i + 1) j, p i (j + 1), p (i + 1) (j + 1)⟩]
      else [up]

def equilateral (t : LatticeTriangle) : Bool :=
  decide (0 < t.a.sqDist t.b ∧ t.a.sqDist t.b = t.b.sqDist t.c ∧
    t.a.sqDist t.b = t.c.sqDist t.a)

end LatticeTriangle

/-- The original vertices are scaled by four to keep every refined vertex integral. -/
def scaledTriangle : LatticeTriangle :=
  ⟨vertexA.scale 4, vertexB.scale 4, vertexC.scale 4⟩

def initialFour : List LatticeTriangle := scaledTriangle.subdivide 2

def triangles21 : List LatticeTriangle :=
  initialFour.flatMap fun t =>
    let atCorner := [t.a, t.b, t.c].any fun p =>
      decide (p = scaledTriangle.a ∨ p = scaledTriangle.b ∨ p = scaledTriangle.c)
    t.subdivide (if atCorner then 2 else 3)

def triangles84 : List LatticeTriangle := triangles21.flatMap fun t => t.subdivide 2

theorem subdivisions_certificate :
    initialFour.length = 4 ∧
    triangles21.length = 21 ∧ triangles21.Nodup ∧
    triangles21.all LatticeTriangle.equilateral = true ∧
    triangles84.length = 84 ∧ triangles84.Nodup ∧
    triangles84.all LatticeTriangle.equilateral = true := by native_decide

/-- The edge length in unit lattice steps, for the aligned grid triangles. -/
private def edgeSteps (t : LatticeTriangle) : ℕ :=
  ((t.a.x - t.b.x).natAbs + (t.a.y - t.b.y).natAbs + (t.a.z - t.b.z).natAbs) / 2

private def pointCode (p : LatticePoint) : ℤ := (p.x * 25 + p.y) * 25 + p.z

/-- Vertex-order-independent unit cells, in one common order for comparison. -/
private def unitCells (ts : List LatticeTriangle) : List (List LatticePoint) :=
  ((ts.flatMap fun t => t.subdivide (edgeSteps t)).map fun t =>
    [t.a, t.b, t.c].mergeSort fun p q => decide (pointCode p ≤ pointCode q)).mergeSort
      fun ps qs =>
        let code := List.foldl (fun acc p => 15625 * acc + pointCode p) 0
        decide (code ps ≤ code qs)

/-- Both subdivisions cover the same 576 elementary cells as the original
triangle, each cell occurring once. -/
theorem subdivisions_cover_the_same_grid :
    (unitCells [scaledTriangle]).length = 576 ∧
    (unitCells [scaledTriangle]).Nodup ∧
    unitCells triangles21 = unitCells [scaledTriangle] ∧
    unitCells triangles84 = unitCells [scaledTriangle] := by native_decide

end Equilateral

section Reciprocal

def measureA : ℤ := origin.sqDist midpointAB / baseMeasure
def measureB : ℤ := origin.sqDist vertexA / baseMeasure
def measureC : ℤ := vertexA.sqDist midpointBC / baseMeasure
def measureD : ℤ := vertexA.sqDist vertexB / baseMeasure

def reciprocalSequence : List ℤ :=
  [measureB - measureA, measureA + measureB, measureC - measureA,
   measureA + measureD, measureC + measureD]

theorem reciprocal_fibonacci :
    reciprocalSequence = [3, 5, 8, 13, 21] ∧
    measureB - measureA = measureD - measureC ∧
    measureA + measureB = measureC - measureB ∧
    measureC - measureA = measureD - measureB ∧
    measureA + measureD = measureB + measureC ∧
    (measureB - measureA) + (measureA + measureB) = measureC - measureA ∧
    (measureA + measureB) + (measureC - measureA) = measureA + measureD ∧
    (measureC - measureA) + (measureA + measureD) = measureC + measureD := by decide

def totalMeasure : ℤ := measureA + measureB + measureC + measureD
def complement (m : ℤ) : ℤ := measureA + measureD - m

theorem reciprocal_pairs :
    [(measureA + measureB, measureC + measureD),
     (measureA + measureC, measureB + measureD),
     (measureA + measureD, measureB + measureC)] = [(5, 21), (10, 16), (13, 13)] ∧
    [complement measureA, complement measureB, complement measureC, complement measureD] =
      [measureD, measureC, measureB, measureA] ∧
    totalMeasure = 26 ∧
    [7 * (measureC - measureA), 7 * (measureB + measureD), 7 * (measureD + measureD)] =
      [56, 112, 168] := by decide

theorem construction_counts :
    56 * 2 = (112 : ℕ) ∧ 56 * 3 = 168 ∧ 168 - 56 = 112 ∧
    9 + 3 * 4 = 21 ∧ 21 * 2 = 42 ∧ 21 * 4 = 84 ∧ 84 * 2 = 168 ∧
    84 / 4 = 21 ∧ 21 / 3 = 7 ∧ 7 / 7 = 1 := by decide

noncomputable def stationaryCoordinate : ℝ :=
  ((measureA + measureD : ℤ) : ℝ) / (totalMeasure : ℝ)

theorem exact_equilibrium :
    stationaryCoordinate = 1 / 2 ∧
    ((measureB + measureC : ℤ) : ℝ) / (totalMeasure : ℝ) = 1 / 2 := by
  have h : (measureA + measureD, measureB + measureC, totalMeasure) = (13, 13, 26) := by
    decide
  have ha : measureA + measureD = 13 := congrArg Prod.fst h
  have hb : measureB + measureC = 13 := congrArg (fun p => p.2.1) h
  have hc : totalMeasure = 26 := congrArg (fun p => p.2.2) h
  norm_num [stationaryCoordinate, ha, hb, hc]

private theorem golden_ratio_exists : ∃ g : ℝ, (0 < g ∧ g < 1) ∧ g + g ^ 2 = 1 := by
  let f : ℝ → ℝ := fun g => g + g ^ 2
  have hc : Continuous f := continuous_id.add (continuous_id.pow 2)
  have hm : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by norm_num [f]
  obtain ⟨g, hg, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn hm
  have hh : g + g ^ 2 = 1 := he
  refine ⟨g, ⟨lt_of_le_of_ne hg.1 ?_, lt_of_le_of_ne hg.2 ?_⟩, hh⟩
  · intro h
    rw [← h] at hh
    norm_num at hh
  · intro h
    rw [h] at hh
    norm_num at hh

/-- The positive reciprocal proportion specified by its defining identity. -/
noncomputable def goldenRatio : ℝ := Classical.choose golden_ratio_exists

theorem golden_ratio_bounds : 0 < goldenRatio ∧ goldenRatio < 1 :=
  (Classical.choose_spec golden_ratio_exists).1

theorem golden_ratio_identities :
    goldenRatio + goldenRatio ^ 2 = 1 ∧
    goldenRatio = 1 / (1 + goldenRatio) ∧
    1 - goldenRatio = goldenRatio ^ 2 := by
  have h := (Classical.choose_spec golden_ratio_exists).2
  change goldenRatio + goldenRatio ^ 2 = 1 at h
  refine ⟨h, ?_, by linarith⟩
  have hne : 1 + goldenRatio ≠ 0 := by linarith [golden_ratio_bounds.1]
  apply (eq_div_iff hne).2
  nlinarith

theorem golden_ratio_unique {g : ℝ} (hg : 0 ≤ g) (h : g + g ^ 2 = 1) :
    g = goldenRatio := by
  have hprod : (g - goldenRatio) * (1 + g + goldenRatio) = 0 := by
    linear_combination h - golden_ratio_identities.1
  have hsum : 1 + g + goldenRatio ≠ 0 := by linarith [golden_ratio_bounds.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum)

/-- Successive ratios are represented by integer pairs. Their update uses
only (a,b) ↦ (b,a+b). -/
theorem fibonacci_ratio_pair_steps :
    let ratios := reciprocalSequence.zip (reciprocalSequence.drop 1)
    ratios = [(3, 5), (5, 8), (8, 13), (13, 21)] ∧
    (ratios.dropLast.map fun (a, b) => (b, a + b)) = ratios.drop 1 := by decide

/-- The finite Fibonacci ratios use the same reciprocal map as the golden proportion. -/
theorem fibonacci_ratios_and_golden_proportion :
    (5 : ℝ) / 8 = 1 / (1 + 3 / 5) ∧
    (8 : ℝ) / 13 = 1 / (1 + 5 / 8) ∧
    (13 : ℝ) / 21 = 1 / (1 + 8 / 13) ∧
    goldenRatio = 1 / (1 + goldenRatio) := by
  exact ⟨by norm_num, by norm_num, by norm_num, golden_ratio_identities.2.1⟩

end Reciprocal

section Wave

abbrev PlanePoint := ℝ × ℝ

noncomputable def onAxis (height : ℝ) : PlanePoint := (stationaryCoordinate, height)

def OnStationaryHalfLine (p : PlanePoint) : Prop :=
  p.1 = stationaryCoordinate ∧ 0 ≤ p.2

/-- The transverse and axial directions in the original coordinate plane
are (1,1,-2) and (1,-1,0), respectively. -/
noncomputable def latticePlaneCoordinates (p : PlanePoint) : ℝ × ℝ × ℝ :=
  let d := p.1 - stationaryCoordinate
  (2 + d + p.2, 2 + d - p.2, 2 - 2 * d)

theorem lattice_plane_coordinate_sum (p : PlanePoint) :
    let a := latticePlaneCoordinates p
    a.1 + a.2.1 + a.2.2 = 6 := by
  simp only [latticePlaneCoordinates]
  ring

/-- Half the squared separation in the original three-coordinate plane. -/
def planeSqDist (p q : PlanePoint) : ℝ := 3 * (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem plane_distance_from_original_coordinates (p q : PlanePoint) :
    let a := latticePlaneCoordinates p
    let b := latticePlaneCoordinates q
    (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2 =
      2 * planeSqDist p q := by
  simp only [latticePlaneCoordinates, planeSqDist]
  ring

noncomputable def reflectInAxis (p : PlanePoint) : PlanePoint :=
  (2 * stationaryCoordinate - p.1, p.2)

open scoped ComplexConjugate in
/-- The same flip in complex coordinates. It changes the real offset from
one half and preserves the imaginary coordinate. -/
theorem reflection_complex_formula (p : PlanePoint) :
    (⟨(reflectInAxis p).1, (reflectInAxis p).2⟩ : ℂ) =
      1 - conj (⟨p.1, p.2⟩ : ℂ) := by
  apply Complex.ext
  · simp only [reflectInAxis, Complex.sub_re, Complex.one_re, Complex.conj_re,
      exact_equilibrium.1]
    ring
  · simp [reflectInAxis]

theorem reflection_fixes_axis (h : ℝ) : reflectInAxis (onAxis h) = onAxis h := by
  apply Prod.ext
  · simp only [reflectInAxis, onAxis]
    ring
  · rfl

/-- The fixed points of the geometric reflection are exactly the stationary line. -/
theorem reflection_fixed_iff (p : PlanePoint) :
    reflectInAxis p = p ↔ p.1 = 1 / 2 := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    change 2 * stationaryCoordinate - p.1 = p.1 at hx
    linarith [exact_equilibrium.1]
  · intro hx
    apply Prod.ext
    · change 2 * stationaryCoordinate - p.1 = p.1
      rw [exact_equilibrium.1, hx]
      norm_num
    · rfl

theorem reflection_involution (p : PlanePoint) : reflectInAxis (reflectInAxis p) = p := by
  apply Prod.ext <;> simp [reflectInAxis]

theorem reflection_preserves_distance (p q : PlanePoint) :
    planeSqDist (reflectInAxis p) (reflectInAxis q) = planeSqDist p q := by
  simp only [planeSqDist, reflectInAxis]
  ring

/-- Reflect, then scale about an axis contact by the exact golden ratio. -/
noncomputable def goldenFold (contact : ℝ) (p : PlanePoint) : PlanePoint :=
  let q := reflectInAxis p
  (stationaryCoordinate + goldenRatio * (q.1 - stationaryCoordinate),
   contact + goldenRatio * (q.2 - contact))

theorem golden_fold_fixes_contact (contact : ℝ) :
    goldenFold contact (onAxis contact) = onAxis contact := by
  unfold goldenFold
  rw [reflection_fixes_axis]
  simp [onAxis]

theorem golden_fold_scales_distance (contact : ℝ) (p q : PlanePoint) :
    planeSqDist (goldenFold contact p) (goldenFold contact q) =
      goldenRatio ^ 2 * planeSqDist p q := by
  simp only [goldenFold, reflectInAxis, planeSqDist]
  ring

/-- Apply the folds in contact order. Each step can use a different contact
on the same stationary half-line. -/
noncomputable def foldAcrossContacts (contacts : List ℝ) (p : PlanePoint) : PlanePoint :=
  contacts.foldl (fun q contact => goldenFold contact q) p

theorem contact_folds_scale_distance (contacts : List ℝ) (p q : PlanePoint) :
    planeSqDist (foldAcrossContacts contacts p) (foldAcrossContacts contacts q) =
      (goldenRatio ^ 2) ^ contacts.length * planeSqDist p q := by
  induction contacts generalizing p q with
  | nil => simp [foldAcrossContacts]
  | cons contact rest ih =>
    change planeSqDist (foldAcrossContacts rest (goldenFold contact p))
      (foldAcrossContacts rest (goldenFold contact q)) = _
    rw [ih, golden_fold_scales_distance, List.length_cons, pow_succ]
    ring

/-- Index zero is the right-hand lobe. Successive lobes alternate. -/
def lobeSign (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

theorem lobe_sign_sq (i : ℕ) : lobeSign i ^ 2 = 1 := by
  unfold lobeSign
  split <;> norm_num

theorem lobe_sign_alternates (i : ℕ) : lobeSign (i + 1) = -lobeSign i := by
  unfold lobeSign
  split <;> split <;> norm_num <;> omega

noncomputable def equilateralApex (i : ℕ) (lo hi : ℝ) : PlanePoint :=
  (stationaryCoordinate + lobeSign i * (1 / 2) * |hi - lo|, (lo + hi) / 2)

/-- In the original plane coordinates, equality of all three sides forces
the apex to be a half-gap from the axis and halfway between the contacts. -/
theorem equilateral_apex_coordinates {a b : ℝ} {p : PlanePoint} (hab : a ≠ b)
    (ha : planeSqDist (onAxis a) (onAxis b) = planeSqDist (onAxis a) p)
    (hb : planeSqDist (onAxis a) (onAxis b) = planeSqDist (onAxis b) p) :
    p.2 = (a + b) / 2 ∧ 2 * |p.1 - stationaryCoordinate| = |b - a| := by
  have ha' : (a - b) ^ 2 = 3 * (stationaryCoordinate - p.1) ^ 2 + (a - p.2) ^ 2 := by
    simpa [planeSqDist, onAxis] using ha
  have hb' : (a - b) ^ 2 = 3 * (stationaryCoordinate - p.1) ^ 2 + (b - p.2) ^ 2 := by
    simpa [planeSqDist, onAxis] using hb
  have heq : (a - p.2) ^ 2 = (b - p.2) ^ 2 := by linarith
  have hprod : (a - b) * (a + b - 2 * p.2) = 0 := by
    calc
      _ = (a - p.2) ^ 2 - (b - p.2) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have hmid : p.2 = (a + b) / 2 := by
    have h := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
    linarith
  have hx : (2 * (p.1 - stationaryCoordinate)) ^ 2 = (b - a) ^ 2 := by
    rw [hmid] at ha'
    linear_combination -4 * ha' / 3
  have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp hx
  simpa [abs_mul] using And.intro hmid h

theorem wave_triangle_equilateral (i : ℕ) (lo hi : ℝ) (h : lo ≠ hi) :
    0 < planeSqDist (onAxis lo) (onAxis hi) ∧
    planeSqDist (onAxis lo) (onAxis hi) =
      planeSqDist (onAxis lo) (equilateralApex i lo hi) ∧
    planeSqDist (onAxis lo) (onAxis hi) =
      planeSqDist (onAxis hi) (equilateralApex i lo hi) := by
  have hs : lobeSign i ^ 2 = 1 := lobe_sign_sq i
  have hx : (lobeSign i * (1 / 2) * |hi - lo|) ^ 2 = 1 / 4 * (hi - lo) ^ 2 := by
    rw [mul_pow, mul_pow, hs, sq_abs]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [planeSqDist, onAxis] using sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  · simp only [planeSqDist, onAxis, equilateralApex]
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add,
      sub_add_cancel_left, neg_sq, hx]
    ring
  · simp only [planeSqDist, onAxis, equilateralApex]
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add,
      sub_add_cancel_left, neg_sq, hx]
    ring

/-- Eight axis contacts specify the seven equilateral triangles in path order.
Each pair of consecutive contacts gives one complete side of its triangle. -/
structure SevenTrianglePath where
  contact : Fin 8 → ℝ
  onHalfLine : ∀ i, 0 ≤ contact i
  distinctNeighbors : ∀ i : Fin 7, contact i.castSucc ≠ contact i.succ

/-- Every ordinate on the stationary half-line can start a seven-triangle path. -/
theorem SevenTrianglePath.first_contact_iff (h : ℝ) :
    (∃ path : SevenTrianglePath, path.contact 0 = h) ↔ 0 ≤ h := by
  constructor
  · rintro ⟨path, hpath⟩
    rw [← hpath]
    exact path.onHalfLine 0
  · intro hh
    let path : SevenTrianglePath :=
      { contact := fun j => h + (j.val : ℝ)
        onHalfLine := fun j => add_nonneg hh (Nat.cast_nonneg j.val)
        distinctNeighbors := by
          intro i heq
          change h + (i.val : ℝ) = h + ((i.val + 1 : ℕ) : ℝ) at heq
          push_cast at heq
          linarith }
    exact ⟨path, by simp [path]⟩

/-- The filled triangle consists of the convex combinations of its vertices. -/
def filledTriangle (a b c : PlanePoint) : Set PlanePoint :=
  {p | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    p.1 = u * a.1 + v * b.1 + w * c.1 ∧
    p.2 = u * a.2 + v * b.2 + w * c.2}

/-- The filled equilateral triangle on the axis segment from a to b. -/
noncomputable def axisTriangle (i : ℕ) (a b : ℝ) : Set PlanePoint :=
  filledTriangle (onAxis a) (onAxis b) (equilateralApex i a b)

/-- Consecutive equilateral triangles on alternating sides meet exactly at
their common endpoint when that endpoint lies between the two outer contacts. -/
theorem adjacent_equilateral_triangles_meet_at_contact (i : ℕ) {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hbetween : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    axisTriangle i a b ∩ axisTriangle (i + 1) b c = {onAxis b} := by
  have apexSide (j : ℕ) {x y : ℝ} (h : x ≠ y) :
      0 < lobeSign j * ((equilateralApex j x y).1 - stationaryCoordinate) := by
    have hp : 0 < (1 / 2 : ℝ) * |y - x| :=
      mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr h.symm))
    change 0 < lobeSign j *
      (stationaryCoordinate + lobeSign j * (1 / 2) * |y - x| - stationaryCoordinate)
    convert hp using 1
    calc
      _ = lobeSign j ^ 2 * ((1 / 2 : ℝ) * |y - x|) := by ring
      _ = _ := by rw [lobe_sign_sq, one_mul]
  have xDisplacement (p apex : PlanePoint) {u v w : ℝ} (hsum : u + v + w = 1)
      (hx : p.1 = u * stationaryCoordinate + v * stationaryCoordinate + w * apex.1) :
      p.1 - stationaryCoordinate = w * (apex.1 - stationaryCoordinate) := by
    rw [hx]
    calc
      _ = (u + v + w - 1) * stationaryCoordinate + w * (apex.1 - stationaryCoordinate) := by ring
      _ = _ := by simp [hsum]
  ext p
  constructor
  · rintro ⟨⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩,
      ⟨u', v', w', hu', hv', hw', hsum', hx', hy'⟩⟩
    have hl : p.1 - stationaryCoordinate =
        w * ((equilateralApex i a b).1 - stationaryCoordinate) :=
      xDisplacement p _ hsum hx
    have hr : p.1 - stationaryCoordinate =
        w' * ((equilateralApex (i + 1) b c).1 - stationaryCoordinate) :=
      xDisplacement p _ hsum' hx'
    have hlx : lobeSign i * (p.1 - stationaryCoordinate) =
        w * (lobeSign i * ((equilateralApex i a b).1 - stationaryCoordinate)) := by
      rw [hl]
      ring
    have hrx : lobeSign (i + 1) * (p.1 - stationaryCoordinate) =
        w' * (lobeSign (i + 1) * ((equilateralApex (i + 1) b c).1 - stationaryCoordinate)) := by
      rw [hr]
      ring
    have hln : 0 ≤ lobeSign i * (p.1 - stationaryCoordinate) := by
      rw [hlx]
      exact mul_nonneg hw (apexSide i hab).le
    have hrn : 0 ≤ lobeSign (i + 1) * (p.1 - stationaryCoordinate) := by
      rw [hrx]
      exact mul_nonneg hw' (apexSide (i + 1) hbc).le
    rw [lobe_sign_alternates, neg_mul] at hrn
    have hz : lobeSign i * (p.1 - stationaryCoordinate) = 0 := by linarith
    have hsign : lobeSign i ≠ 0 := by
      intro h
      have hs := lobe_sign_sq i
      rw [h] at hs
      norm_num at hs
    have hpx : p.1 = stationaryCoordinate :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hsign)
    rw [hpx, sub_self, mul_zero] at hlx hrx
    have hwz : w = 0 :=
      (mul_eq_zero.mp hlx.symm).resolve_right (apexSide i hab).ne'
    have hwz' : w' = 0 :=
      (mul_eq_zero.mp hrx.symm).resolve_right (apexSide (i + 1) hbc).ne'
    simp only [onAxis, hwz, hwz', zero_mul, add_zero] at hy hy' hsum hsum'
    have hya : p.2 = b + u * (a - b) := by
      rw [hy]
      linear_combination b * hsum
    have hyc : p.2 = b + v' * (c - b) := by
      rw [hy']
      linear_combination b * hsum'
    have hpy : p.2 = b := by
      rcases hbetween with ⟨hab', hbc'⟩ | ⟨hcb', hba'⟩
      · have hl' := mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr hab')
        have hr' := mul_nonneg hv' (sub_nonneg.mpr hbc')
        linarith
      · have hl' := mul_nonneg hu (sub_nonneg.mpr hba')
        have hr' := mul_nonpos_of_nonneg_of_nonpos hv' (sub_nonpos.mpr hcb')
        linarith
    exact Set.mem_singleton_iff.mpr (Prod.ext hpx hpy)
  · intro hp
    have he := Set.mem_singleton_iff.mp hp
    subst p
    constructor
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
        by simp, by simp⟩
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
        by simp, by simp⟩

theorem SevenTrianglePath.filled_triangles_meet_at_contact (path : SevenTrianglePath)
    (g : Fin 6)
    (hbetween :
      let a := path.contact g.castSucc.castSucc
      let b := path.contact g.castSucc.succ
      let c := path.contact g.succ.succ
      (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    axisTriangle g.val (path.contact g.castSucc.castSucc) (path.contact g.castSucc.succ) ∩
      axisTriangle (g.val + 1) (path.contact g.succ.castSucc) (path.contact g.succ.succ) =
      {onAxis (path.contact g.castSucc.succ)} :=
  adjacent_equilateral_triangles_meet_at_contact g.val (path.distinctNeighbors g.castSucc)
    (path.distinctNeighbors g.succ) hbetween

theorem reflect_axis_triangle (i : ℕ) (a b : ℝ) :
    reflectInAxis '' axisTriangle i a b = axisTriangle (i + 1) a b := by
  have ha : reflectInAxis (equilateralApex i a b) = equilateralApex (i + 1) a b := by
    apply Prod.ext
    · simp only [reflectInAxis, equilateralApex, lobe_sign_alternates]
      ring
    · rfl
  have forward (p : PlanePoint) (hp : p ∈ axisTriangle i a b) :
      reflectInAxis p ∈ axisTriangle (i + 1) a b := by
    obtain ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩ := hp
    refine ⟨u, v, w, hu, hv, hw, hsum, ?_, ?_⟩
    · rw [← ha]
      simp only [reflectInAxis, onAxis] at hx ⊢
      linear_combination -hx - 2 * stationaryCoordinate * hsum
    · rw [← ha]
      exact hy
  have backward (p : PlanePoint) (hp : p ∈ axisTriangle (i + 1) a b) :
      reflectInAxis p ∈ axisTriangle i a b := by
    have ha' : reflectInAxis (equilateralApex (i + 1) a b) = equilateralApex i a b := by
      rw [← ha, reflection_involution]
    obtain ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩ := hp
    refine ⟨u, v, w, hu, hv, hw, hsum, ?_, ?_⟩
    · rw [← ha']
      simp only [reflectInAxis, onAxis] at hx ⊢
      linear_combination -hx - 2 * stationaryCoordinate * hsum
    · rw [← ha']
      exact hy
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact forward q hq
  · intro hp
    exact ⟨reflectInAxis p, backward p hp, reflection_involution p⟩

/-- Reflect all seven triangles in place. Each triangle keeps its index
and both contacts while its filled region moves to the opposite side. -/
theorem SevenTrianglePath.flip_preserves_order (path : SevenTrianglePath) (i : Fin 7) :
    let a := path.contact i.castSucc
    let b := path.contact i.succ
    reflectInAxis '' axisTriangle i.val a b = axisTriangle (i.val + 1) a b ∧
    reflectInAxis (onAxis a) = onAxis a ∧ reflectInAxis (onAxis b) = onAxis b :=
  ⟨reflect_axis_triangle _ _ _, reflection_fixes_axis _, reflection_fixes_axis _⟩

/-- A side length measured along the stationary axis in the existing plane metric. -/
noncomputable def SevenTrianglePath.sideLength (path : SevenTrianglePath) (i : Fin 7) : ℝ :=
  |path.contact i.succ - path.contact i.castSucc|

/-- Starting at ordinate zero, concatenate sides of the original seven lengths cyclically. -/
noncomputable def SevenTrianglePath.crossingHeight (path : SevenTrianglePath) : ℕ → ℝ
  | 0 => 0
  | n + 1 => path.crossingHeight n + path.sideLength ⟨n % 7, Nat.mod_lt _ (by decide)⟩

theorem SevenTrianglePath.crossing_height_zero (path : SevenTrianglePath) :
    path.crossingHeight 0 = 0 := rfl

theorem SevenTrianglePath.crossing_starts_at_origin (path : SevenTrianglePath) :
    latticePlaneCoordinates (onAxis (path.crossingHeight 0)) = (2, 2, 2) := by
  simp [latticePlaneCoordinates, onAxis, path.crossing_height_zero]

theorem SevenTrianglePath.crossing_height_step (path : SevenTrianglePath) (n : ℕ) :
    path.crossingHeight n < path.crossingHeight (n + 1) := by
  rw [crossingHeight]
  exact lt_add_of_pos_right _ (abs_pos.mpr (sub_ne_zero.mpr (path.distinctNeighbors _).symm))

theorem SevenTrianglePath.crossing_height_seven (path : SevenTrianglePath) :
    path.crossingHeight 7 = ∑ i : Fin 7, path.sideLength i := by
  simp [crossingHeight, Fin.sum_univ_succ, add_assoc]

theorem SevenTrianglePath.crossing_height_next_block (path : SevenTrianglePath) (n : ℕ) :
    path.crossingHeight (n + 7) = path.crossingHeight n + path.crossingHeight 7 := by
  induction n with
  | zero => simp [crossingHeight]
  | succ n ih =>
    rw [show n + 1 + 7 = (n + 7) + 1 by omega]
    change path.crossingHeight (n + 7) +
      path.sideLength ⟨(n + 7) % 7, Nat.mod_lt _ (by decide)⟩ =
      path.crossingHeight n + path.sideLength ⟨n % 7, Nat.mod_lt _ (by decide)⟩ +
        path.crossingHeight 7
    rw [ih]
    have hindex : (⟨(n + 7) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) =
        ⟨n % 7, Nat.mod_lt _ (by decide)⟩ := Fin.ext (by change (n + 7) % 7 = n % 7; omega)
    rw [hindex]
    ring

theorem SevenTrianglePath.crossing_height_next_cycle (path : SevenTrianglePath) (n : ℕ) :
    path.crossingHeight (n + 14) = path.crossingHeight n + 2 * path.crossingHeight 7 := by
  rw [show n + 14 = (n + 7) + 7 by omega, crossing_height_next_block, crossing_height_next_block]
  ring

/-- The repeated apex alternates sides while preserving the side length of each copy. -/
noncomputable def SevenTrianglePath.crossingApex (path : SevenTrianglePath) (n : ℕ) : PlanePoint :=
  equilateralApex n (path.crossingHeight n) (path.crossingHeight (n + 1))

theorem SevenTrianglePath.crossing_triangle (path : SevenTrianglePath) (n : ℕ) :
    let a := onAxis (path.crossingHeight n)
    let b := onAxis (path.crossingHeight (n + 1))
    let c := path.crossingApex n
    planeSqDist a b = path.sideLength ⟨n % 7, Nat.mod_lt _ (by decide)⟩ ^ 2 ∧
      planeSqDist a b = planeSqDist a c ∧ planeSqDist a b = planeSqDist b c := by
  have h := (path.crossing_height_step n).ne
  obtain ⟨_, h₁, h₂⟩ := wave_triangle_equilateral n _ _ h
  refine ⟨?_, h₁, h₂⟩
  simp only [onAxis, planeSqDist, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    zero_add]
  rw [crossingHeight]
  ring

/-- The next block reflects each apex and advances it by the length of the first block. -/
theorem SevenTrianglePath.crossing_apex_next_block (path : SevenTrianglePath) (n : ℕ) :
    path.crossingApex (n + 7) =
      ((reflectInAxis (path.crossingApex n)).1, (path.crossingApex n).2 + path.crossingHeight 7) := by
  have hs : lobeSign (n + 7) = -lobeSign n := by
    unfold lobeSign
    split <;> split <;> norm_num <;> omega
  have hnext := path.crossing_height_next_block (n + 1)
  rw [show n + 1 + 7 = n + 7 + 1 by omega] at hnext
  apply Prod.ext
  · simp only [crossingApex, equilateralApex, reflectInAxis, hs,
      path.crossing_height_next_block n, hnext, add_sub_add_right_eq_sub]
    ring
  · simp only [crossingApex, equilateralApex, path.crossing_height_next_block n, hnext]
    ring

private theorem image_filled_triangle_reflect_shift (offset : ℝ) (a b c : PlanePoint) :
    let f := fun p : PlanePoint => ((reflectInAxis p).1, p.2 + offset)
    f '' filledTriangle a b c = filledTriangle (f a) (f b) (f c) := by
  let f := fun p : PlanePoint => ((reflectInAxis p).1, p.2 + offset)
  have hmem (p : PlanePoint) : p ∈ filledTriangle a b c ↔
      f p ∈ filledTriangle (f a) (f b) (f c) := by
    simp only [filledTriangle, Set.mem_setOf_eq, f, reflectInAxis]
    constructor <;> rintro ⟨u, v, w, hu, hv, hw, hsum, hx, hy⟩ <;>
      refine ⟨u, v, w, hu, hv, hw, hsum, ?_, ?_⟩
    · linear_combination -hx - 2 * stationaryCoordinate * hsum
    · linear_combination hy - offset * hsum
    · linear_combination -hx - 2 * stationaryCoordinate * hsum
    · linear_combination hy + offset * hsum
  change f '' filledTriangle a b c = filledTriangle (f a) (f b) (f c)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hmem p).mp hp
  · intro hq
    let p : PlanePoint := ((reflectInAxis q).1, q.2 - offset)
    have hpq : f p = q := by
      apply Prod.ext <;> simp [f, p, reflectInAxis]
    exact ⟨p, (hmem p).mpr (hpq ▸ hq), hpq⟩

/-- The full filled triangle in the next block is the reflected and translated copy. -/
theorem SevenTrianglePath.crossing_triangle_next_block (path : SevenTrianglePath) (n : ℕ) :
    (fun p : PlanePoint => ((reflectInAxis p).1, p.2 + path.crossingHeight 7)) ''
      axisTriangle n (path.crossingHeight n) (path.crossingHeight (n + 1)) =
      axisTriangle (n + 7) (path.crossingHeight (n + 7)) (path.crossingHeight (n + 7 + 1)) := by
  have hnext := path.crossing_height_next_block (n + 1)
  rw [show n + 1 + 7 = n + 7 + 1 by omega] at hnext
  change _ '' filledTriangle (onAxis _) (onAxis _) (path.crossingApex n) =
    filledTriangle (onAxis _) (onAxis _) (path.crossingApex (n + 7))
  rw [image_filled_triangle_reflect_shift, path.crossing_apex_next_block,
    path.crossing_height_next_block n, hnext]
  have haxis (h : ℝ) : (reflectInAxis (stationaryCoordinate, h)).1 = stationaryCoordinate :=
    congrArg Prod.fst (reflection_fixes_axis h)
  simp only [onAxis, haxis]

/-- The transverse displacements cancel for any number of complete fourteen-triangle cycles. -/
theorem SevenTrianglePath.crossing_cycle_balance (path : SevenTrianglePath) (cycles : ℕ) :
    (∑ k ∈ Finset.range cycles, ∑ i : Fin 7,
      (((path.crossingApex (14 * k + i.val)).1 - stationaryCoordinate) +
       ((path.crossingApex (14 * k + i.val + 7)).1 - stationaryCoordinate))) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro i _
  rw [path.crossing_apex_next_block]
  simp only [reflectInAxis]
  ring

/-- The crossing contacts are fixed by the same reflection that exchanges the apexes. -/
theorem SevenTrianglePath.crossing_fixed (path : SevenTrianglePath) (n : ℕ) :
    reflectInAxis (onAxis (path.crossingHeight n)) = onAxis (path.crossingHeight n) :=
  reflection_fixes_axis _

end Wave

section Zeta

/-- Exact complex point at the reciprocal equilibrium. -/
noncomputable def criticalPoint (height : ℝ) : ℂ := ⟨stationaryCoordinate, height⟩

theorem critical_point_real_part (height : ℝ) : (criticalPoint height).re = 1 / 2 :=
  exact_equilibrium.1

private theorem critical_point_ne_zero (height : ℝ) : criticalPoint height ≠ 0 := by
  intro h
  have hre := critical_point_real_part height
  rw [h, Complex.zero_re] at hre
  norm_num at hre

/-- The complex reciprocal coordinate of a point (s). -/
noncomputable def reciprocalCoordinate (s : ℂ) : ℂ := (s - 1) / s

theorem reciprocal_coordinate_inversion (s : ℂ) :
    reciprocalCoordinate (1 - s) = (reciprocalCoordinate s)⁻¹ := by
  rw [reciprocalCoordinate, reciprocalCoordinate, inv_div]
  rw [show (1 - s - 1) = -s by ring, show (1 - s) = -(s - 1) by ring, neg_div_neg_eq]

theorem reciprocal_coordinate_unit_iff {s : ℂ} (hs : s ≠ 0) :
    ‖reciprocalCoordinate s‖ ^ 2 = 1 ↔ s.re = 1 / 2 := by
  have hn : Complex.normSq s ≠ 0 := by simpa [Complex.normSq_eq_zero] using hs
  rw [reciprocalCoordinate, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
    div_eq_iff hn, one_mul, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  constructor <;> intro h <;> nlinarith

private theorem one_sub_reciprocal_coordinate {s : ℂ} (hs : s ≠ 0) :
    1 - reciprocalCoordinate s = s⁻¹ := by
  unfold reciprocalCoordinate
  field_simp
  ring

theorem reciprocal_coordinate_gap {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    b - a = (reciprocalCoordinate b - reciprocalCoordinate a) /
      ((1 - reciprocalCoordinate b) * (1 - reciprocalCoordinate a)) := by
  rw [one_sub_reciprocal_coordinate ha, one_sub_reciprocal_coordinate hb]
  unfold reciprocalCoordinate
  field_simp
  ring

theorem reciprocal_coordinate_squared_gap {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖b - a‖ ^ 2 = ‖reciprocalCoordinate b - reciprocalCoordinate a‖ ^ 2 /
      (‖1 - reciprocalCoordinate b‖ ^ 2 * ‖1 - reciprocalCoordinate a‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, reciprocal_coordinate_gap ha hb, Complex.normSq_div,
    Complex.normSq_mul]
  simp only [Complex.normSq_eq_norm_sq]

theorem SevenTrianglePath.crossing_critical_point (path : SevenTrianglePath) (n : ℕ) :
    let s := criticalPoint (path.crossingHeight n)
    s.re = 1 / 2 ∧ ‖reciprocalCoordinate s‖ ^ 2 = 1 := by
  have hre := critical_point_real_part (path.crossingHeight n)
  exact ⟨hre, (reciprocal_coordinate_unit_iff (critical_point_ne_zero _)).mpr hre⟩

/-- At the crossing vertices the complex distance is the side length in the axis metric. -/
theorem SevenTrianglePath.crossing_side_squared (path : SevenTrianglePath) (n : ℕ) :
    let a := criticalPoint (path.crossingHeight n)
    let b := criticalPoint (path.crossingHeight (n + 1))
    let x := reciprocalCoordinate a
    let y := reciprocalCoordinate b
    path.sideLength ⟨n % 7, Nat.mod_lt _ (by decide)⟩ ^ 2 =
      ‖y - x‖ ^ 2 / (‖1 - y‖ ^ 2 * ‖1 - x‖ ^ 2) := by
  dsimp only
  rw [← reciprocal_coordinate_squared_gap (critical_point_ne_zero _) (critical_point_ne_zero _),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, critical_point_real_part, critical_point_real_part]
  change _ = (1 / 2 - 1 / 2 : ℝ) * (1 / 2 - 1 / 2) +
    (path.crossingHeight (n + 1) - path.crossingHeight n) *
      (path.crossingHeight (n + 1) - path.crossingHeight n)
  rw [show path.crossingHeight (n + 1) = path.crossingHeight n +
    path.sideLength ⟨n % 7, Nat.mod_lt _ (by decide)⟩ from rfl]
  ring

open scoped ComplexConjugate in
private theorem riemann_zeta_conj_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  let domain : Set ℂ := {1}ᶜ
  have hZeta : AnalyticOnNhd ℂ riemannZeta domain :=
    DifferentiableOn.analyticOnNhd
      (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hConj : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) domain := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro z hz
    have hcz : conj z ≠ 1 := fun h => hz ((starRingEnd ℂ).injective (h.trans (map_one _).symm))
    simpa [Function.comp_def] using
      (differentiableAt_riemannZeta hcz).conj_conj.differentiableWithinAt (s := domain)
  have hSeries (z : ℂ) (hz : 1 < z.re) : conj (riemannZeta (conj z)) = riemannZeta z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rwa [Complex.conj_re]), Complex.conj_tsum,
      zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    refine tsum_congr fun n => ?_
    rw [map_div₀, map_one, ← Complex.conj_cpow]
    · simp
    · rw [← Nat.cast_succ, Complex.natCast_arg]
      exact Real.pi_pos.ne
  have hEq : Set.EqOn (fun z => conj (riemannZeta (conj z))) riemannZeta domain :=
    hConj.eqOn_of_preconnected_of_eventuallyEq hZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by norm_num [domain] : (2 : ℂ) ∈ domain)
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)) hSeries)
  simpa using congrArg (starRingEnd ℂ) (hEq hs)

private theorem completed_zeta_zero_iff {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  simp [Complex.Gammaℝ_ne_zero_of_re_pos hs]

open scoped ComplexConjugate in
/-- The construction's reflection preserves zeta zeros in the open critical strip. -/
theorem riemann_zeta_reflection_zero_iff (p : PlanePoint) (h₀ : 0 < p.1) (h₁ : p.1 < 1) :
    riemannZeta ⟨(reflectInAxis p).1, (reflectInAxis p).2⟩ = 0 ↔ riemannZeta ⟨p.1, p.2⟩ = 0 := by
  let s : ℂ := ⟨p.1, p.2⟩
  have hs : s ≠ 1 := fun h => h₁.ne (congrArg Complex.re h)
  have hReflect : 0 < (1 - conj s).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    exact sub_pos.mpr h₁
  rw [reflection_complex_formula, ← completed_zeta_zero_iff hReflect,
    completedRiemannZeta_one_sub, completed_zeta_zero_iff (show 0 < (conj s).re by simpa using h₀),
    riemann_zeta_conj_of_ne_one hs, map_eq_zero_iff _ (starRingEnd ℂ).injective]

/-- The condition still needed for RH is that every nontrivial zero is fixed
individually by the geometric reflection. -/
theorem riemann_hypothesis_iff_zeros_fixed :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → reflectInAxis (s.re, s.im) = (s.re, s.im) := by
  simp only [RiemannHypothesis, reflection_fixed_iff]

def PositiveNontrivialZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0

/-- The next ordinate is specified by the infimum of exact zero heights above
the preceding one. The certification predicate below supplies attainment
and excludes omitted lower ordinates. -/
noncomputable def nextZetaOrdinate (after : ℝ) : ℝ :=
  sInf { h : ℝ | after < h ∧ ∃ s : ℂ, PositiveNontrivialZero s ∧ s.im = h }

/-- Zero-based exact ordinates. No decimal data enter this definition. -/
noncomputable def exactZetaOrdinate : ℕ → ℝ
  | 0 => nextZetaOrdinate 0
  | k + 1 => nextZetaOrdinate (exactZetaOrdinate k)

noncomputable def exactZetaHeights (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  exactZetaOrdinate i.val

/-- Analytic certificate for an initial segment, ordered by distinct
positive ordinates, whose representatives lie on the critical line. -/
structure CertifiedZetaHeights {n : ℕ} (height : Fin (n + 1) → ℝ) : Prop where
  increasing : StrictMono height
  positive : ∀ i, 0 < height i
  zero : ∀ i, riemannZeta (criticalPoint (height i)) = 0
  exhaustive : ∀ s : ℂ, PositiveNontrivialZero s → s.im ≤ height (Fin.last n) →
    ∃ i, s.im = height i

theorem CertifiedZetaHeights.positiveNontrivial {n : ℕ}
    {height : Fin (n + 1) → ℝ} (cert : CertifiedZetaHeights height) (i : Fin (n + 1)) :
    PositiveNontrivialZero (criticalPoint (height i)) := by
  refine ⟨?_, ?_, cert.positive i, cert.zero i⟩ <;>
    rw [critical_point_real_part] <;> norm_num

/-- An analytic certificate identifies each height with the exact infimum
definition, starting at zero and proceeding to successive distinct heights. -/
theorem CertifiedZetaHeights.eq_exact {n : ℕ} {height : Fin (n + 1) → ℝ}
    (cert : CertifiedZetaHeights height) (i : Fin (n + 1)) :
    height i = exactZetaHeights n i := by
  obtain ⟨k, hk⟩ := i
  change height ⟨k, hk⟩ = exactZetaOrdinate k
  induction k with
  | zero =>
    have hmem : height ⟨0, hk⟩ ∈
        {h : ℝ | 0 < h ∧ ∃ s : ℂ, PositiveNontrivialZero s ∧ s.im = h} :=
      ⟨cert.positive _, criticalPoint (height ⟨0, hk⟩), cert.positiveNontrivial _, rfl⟩
    apply le_antisymm
    · apply le_csInf ⟨_, hmem⟩
      rintro x ⟨_, s, hs, rfl⟩
      by_contra! hlt
      have htop : s.im ≤ height (Fin.last n) :=
        hlt.le.trans (cert.increasing.monotone (Fin.zero_le _))
      obtain ⟨j, hj⟩ := cert.exhaustive s hs htop
      rw [hj] at hlt
      exact (not_lt_of_ge (cert.increasing.monotone (Fin.zero_le j))) hlt
    · exact csInf_le ⟨0, fun _ hx => hx.1.le⟩ hmem
  | succ k ih =>
    let prev : Fin (n + 1) := ⟨k, by omega⟩
    let curr : Fin (n + 1) := ⟨k + 1, hk⟩
    have hprev : height prev = exactZetaOrdinate k := ih prev.isLt
    change height curr = nextZetaOrdinate (exactZetaOrdinate k)
    rw [← hprev]
    have hmem : height curr ∈
        {h : ℝ | height prev < h ∧ ∃ s : ℂ, PositiveNontrivialZero s ∧ s.im = h} :=
      ⟨cert.increasing (show prev < curr from Nat.lt_succ_self k),
        criticalPoint (height curr), cert.positiveNontrivial curr, rfl⟩
    apply le_antisymm
    · apply le_csInf ⟨_, hmem⟩
      rintro x ⟨hlo, s, hs, rfl⟩
      by_contra! hlt
      have htop : s.im ≤ height (Fin.last n) :=
        hlt.le.trans (cert.increasing.monotone (Fin.le_last curr))
      obtain ⟨j, hj⟩ := cert.exhaustive s hs htop
      rw [hj] at hlo hlt
      have hleft : prev < j := cert.increasing.lt_iff_lt.mp hlo
      have hright : j < curr := cert.increasing.lt_iff_lt.mp hlt
      change k < j.val at hleft
      change j.val < k + 1 at hright
      omega
    · exact csInf_le ⟨height prev, fun _ hx => hx.1.le⟩ hmem

theorem certified_exact_zeta_crossing {n : ℕ} {height : Fin (n + 1) → ℝ}
    (cert : CertifiedZetaHeights height) (i : Fin (n + 1)) :
    (criticalPoint (exactZetaHeights n i)).re = 1 / 2 ∧
    riemannZeta (criticalPoint (exactZetaHeights n i)) = 0 := by
  refine ⟨critical_point_real_part _, ?_⟩
  rw [← cert.eq_exact i]
  exact cert.zero i

section ReciprocalSeries

open Complex

/-- Zero-based indexing of the even positive integers (2,4,6,ldots). -/
def evenBase (n : ℕ) : ℝ := 2 * (n + 1)

private theorem even_base_one_le (n : ℕ) : 1 ≤ evenBase n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold evenBase
  linarith

/-- The reciprocal ratios (2/3,4/5,6/7,ldots). -/
noncomputable def reciprocalRatio (n : ℕ) : ℝ := evenBase n / (evenBase n + 1)

theorem reciprocal_ratio_complement (n : ℕ) :
    1 - reciprocalRatio n = 1 / (evenBase n + 1) ∧
      (1 - reciprocalRatio n) / reciprocalRatio n = 1 / evenBase n := by
  have h := even_base_one_le n
  have ha : evenBase n ≠ 0 := by linarith
  have hb : evenBase n + 1 ≠ 0 := by linarith
  constructor <;> unfold reciprocalRatio <;> field_simp <;> ring

/-- One paired term of the reciprocal form of the eta series. -/
noncomputable def reciprocalZetaTerm (n : ℕ) (s : ℂ) : ℂ :=
  (((1 - reciprocalRatio n) / reciprocalRatio n : ℝ) : ℂ) ^ s *
    (1 - (reciprocalRatio n : ℂ) ^ s)

theorem reciprocal_zeta_term_eq (n : ℕ) (s : ℂ) :
    reciprocalZetaTerm n s = (evenBase n : ℂ) ^ (-s) - ((evenBase n + 1 : ℝ) : ℂ) ^ (-s) := by
  have ha : 0 < evenBase n := zero_lt_one.trans_le (even_base_one_le n)
  have hb : 0 < evenBase n + 1 := by positivity
  have hmul : (1 / evenBase n) * reciprocalRatio n = 1 / (evenBase n + 1) := by
    unfold reciprocalRatio
    field_simp
  rw [reciprocalZetaTerm, (reciprocal_ratio_complement n).2, mul_sub, mul_one,
    ← mul_cpow_ofReal_nonneg (by positivity) (by unfold reciprocalRatio; positivity),
    ← ofReal_mul, hmul]
  simp only [ofReal_div, ofReal_one]
  rw [one_div, one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne),
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hb.le]; exact Real.pi_pos.ne),
    cpow_neg, cpow_neg]

/-- A mean-value estimate supplies a summable bound in every closed right half-plane
strictly to the right of zero, on bounded sets of exponents. -/
private theorem reciprocal_zeta_term_bound (n : ℕ) (s : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hσ : δ ≤ s.re) : ‖reciprocalZetaTerm n s‖ ≤ ‖s‖ * evenBase n ^ (-δ - 1) := by
  let a := evenBase n
  have ha : 1 ≤ a := even_base_one_le n
  have hpos (t : ℝ) (ht : a ≤ t) : 0 < t := zero_lt_one.trans_le (ha.trans ht)
  have hs : (-s : ℂ) ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hσ; linarith)
  have hderiv : ∀ t ∈ Set.Icc a (a + 1), HasDerivWithinAt
      (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc a (a + 1)) t :=
    fun t ht => (hasDerivAt_ofReal_cpow_const (hpos t ht.1).ne' hs).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Set.Ico a (a + 1)) :
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-δ - 1) := by
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (hpos t ht.1)]
    simp only [sub_re, neg_re, one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le (ha.trans ht.1) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) ht.1 (by linarith))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1)
    ⟨by linarith, le_rfl⟩
  rw [reciprocal_zeta_term_eq, norm_sub_rev]
  simpa [a] using h

private theorem summable_even_base {p : ℝ} (hp : p < -1) :
    Summable (fun n => evenBase n ^ p) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * (n + 1)) := by
    intro x y h
    change 2 * (x + 1) = 2 * (y + 1) at h
    omega
  simpa [Function.comp_def, evenBase, Nat.cast_mul, Nat.cast_add] using
    (Real.summable_nat_rpow.mpr hp).comp_injective hinj

theorem summable_reciprocal_zeta_term {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => reciprocalZetaTerm n s) :=
  ((summable_even_base (show -s.re - 1 < -1 by linarith)).mul_left ‖s‖).of_norm_bounded
    (fun n => reciprocal_zeta_term_bound n s hs le_rfl)

/-- The reciprocal eta series is holomorphic where the paired terms converge. -/
private theorem differentiable_reciprocal_zeta_sum {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w => ∑' n, reciprocalZetaTerm n w) s := by
  let δ := s.re / 2
  let B := ‖s‖ + 1
  let U := {w : ℂ | δ < w.re ∧ ‖w‖ < B}
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by dsimp [δ]; linarith, by dsimp [B]; linarith⟩
  refine (differentiableOn_tsum_of_summable_norm
    ((summable_even_base (show -δ - 1 < -1 by linarith)).mul_left B) ?_ hU ?_).differentiableAt
    (hU.mem_nhds hsU)
  · intro n
    change DifferentiableOn ℂ (fun w => reciprocalZetaTerm n w) U
    rw [funext (reciprocal_zeta_term_eq n)]
    refine (Differentiable.const_cpow (differentiable_id.neg) (.inl ?_)).differentiableOn.sub
      (Differentiable.const_cpow (differentiable_id.neg) (.inl ?_)).differentiableOn
    · exact ofReal_ne_zero.mpr (zero_lt_one.trans_le (even_base_one_le n)).ne'
    · exact ofReal_ne_zero.mpr (show 0 < evenBase n + 1 by linarith [even_base_one_le n]).ne'
  · intro n w hw
    exact (reciprocal_zeta_term_bound n w hδ hw.1.le).trans
      (mul_le_mul_of_nonneg_right hw.2.le (Real.rpow_nonneg (by linarith [even_base_one_le n]) _))

private theorem reciprocal_zeta_series_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = 1 - ∑' n, reciprocalZetaTerm n s := by
  let f (n : ℕ) := (n + 1 : ℂ) ^ (-s)
  have hζ : riemannZeta s = ∑' n, f n := by
    simpa [f, cpow_neg, one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hf : Summable f := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
    simpa [f, Function.comp_def, Nat.cast_succ, cpow_neg, one_div] using h
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    hf.comp_injective (by intro x y h; change 2 * x = 2 * y at h; omega)
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) :=
    hf.comp_injective (by intro x y h; change 2 * x + 1 = 2 * y + 1 at h; omega)
  have htail : Summable (fun n : ℕ => f (2 * (n + 1))) :=
    he.comp_injective Nat.succ_injective
  have hsplit : (∑' n, f (2 * n)) + (∑' n, f (2 * n + 1)) = riemannZeta s := by
    rw [hζ, tsum_even_add_odd he ho]
  have hshift : (∑' n : ℕ, f (2 * n)) = 1 + (∑' n : ℕ, f (2 * (n + 1))) := by
    simpa [f] using he.tsum_eq_zero_add
  have heven : (∑' n : ℕ, f (2 * n + 1)) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hζ, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hn : (2 : ℂ) * (n + 1 : ℕ) = ((2 * n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    change (((2 * n + 1 : ℕ) : ℂ) + 1) ^ (-s) = (2 : ℂ) ^ (-s) * ((n : ℂ) + 1) ^ (-s)
    rw [← hn]
    simpa only [Nat.cast_ofNat, Nat.cast_succ] using
      (natCast_mul_natCast_cpow 2 (n + 1) (-s))
  have hpair (n : ℕ) : reciprocalZetaTerm n s = f (2 * n + 1) - f (2 * (n + 1)) := by
    rw [reciprocal_zeta_term_eq]
    simp only [evenBase, f, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_natCast, ofReal_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    congr 2
    ring
  simp_rw [hpair]
  rw [ho.tsum_sub htail, cpow_sub _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one, div_eq_mul_inv,
    ← cpow_neg, heven]
  rw [heven] at hsplit
  linear_combination -hsplit + hshift

/-- The pole-cleared zeta function used to apply analytic continuation across (s=1). -/
private noncomputable def poleClearedZeta (s : ℂ) : ℂ :=
  (s - 1) * (riemannZeta s - 1 / (s - 1) / Gammaℝ s) + (Gammaℝ s)⁻¹

private theorem pole_cleared_zeta_eq {s : ℂ} (hs : s ≠ 1) :
    poleClearedZeta s = (s - 1) * riemannZeta s := by
  have hcancel : (s - 1) * (1 / (s - 1) / Gammaℝ s) = (Gammaℝ s)⁻¹ := by
    rw [← mul_div_assoc, mul_one_div_cancel (sub_ne_zero.mpr hs), one_div]
  rw [poleClearedZeta, mul_sub, hcancel, sub_add_cancel]

private theorem differentiable_pole_cleared_zeta : Differentiable ℂ poleClearedZeta := by
  have hsub : Differentiable ℂ (fun s : ℂ => riemannZeta s - 1 / (s - 1) / Gammaℝ s) := by
    intro s
    by_cases hs : s = 1
    · subst s
      simpa only [HurwitzZeta.hurwitzZeta_zero] using
        HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div (0 : UnitAddCircle)
    · have hrecip : DifferentiableAt ℂ (fun z : ℂ => 1 / (z - 1)) s := by
        simpa only [one_div] using (differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs)
      simpa only [div_eq_mul_inv, one_mul] using
        (differentiableAt_riemannZeta hs).sub
          (hrecip.mul (differentiable_Gammaℝ_inv.differentiableAt (x := s)))
  exact ((differentiable_id.sub_const _).mul hsub).add differentiable_Gammaℝ_inv

/-- The reciprocal progression gives the paired eta identity on the positive
half-plane, away from the pole of zeta. -/
theorem reciprocal_zeta_series {s : ℂ} (h₀ : 0 < s.re) (hs : s ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = 1 - ∑' n, reciprocalZetaTerm n s := by
  let U := {z : ℂ | 0 < z.re}
  let factor := fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)
  let left := fun z : ℂ => factor z * poleClearedZeta z
  let right := fun z : ℂ => (z - 1) * (1 - ∑' n, reciprocalZetaTerm n z)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage reCLM.toLinearMap).isPreconnected
  have hfactor : Differentiable ℂ factor :=
    ((differentiable_id.const_sub 1).const_cpow (.inl (by norm_num))).const_sub 1
  have hl : AnalyticOnNhd ℂ left U :=
    (hfactor.mul differentiable_pole_cleared_zeta).differentiableOn.analyticOnNhd hU
  have hr : AnalyticOnNhd ℂ right U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    exact ((differentiableAt_id.sub_const 1).mul
      ((differentiable_reciprocal_zeta_sum hz).const_sub 1)).differentiableWithinAt
  have hagree : left =ᶠ[nhds (2 : ℂ)] right := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    have hz1 : z ≠ 1 := fun h => by simp [h] at hz
    dsimp [left, right, factor]
    rw [pole_cleared_zeta_eq hz1, mul_left_comm, reciprocal_zeta_series_of_one_lt_re hz]
  have he := hl.eqOn_of_preconnected_of_eventuallyEq hr hconn
    (by norm_num [U] : (2 : ℂ) ∈ U) hagree (show s ∈ U from h₀)
  dsimp [left, right, factor] at he
  rw [pole_cleared_zeta_eq hs, mul_left_comm] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs) he

/-- In the open critical strip the reciprocal series sums to one exactly at
the zeros of zeta. -/
theorem zeta_zero_iff_reciprocal_sum_one {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    riemannZeta s = 0 ↔ (∑' n, reciprocalZetaTerm n s) = 1 := by
  have hs : s ≠ 1 := fun h => h₁.ne (congrArg Complex.re h)
  have hfactor : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      norm_cpow_eq_rpow_re_of_pos (by norm_num), sub_re, one_re] at hn
    exact (Real.one_lt_rpow (by norm_num) (sub_pos.mpr h₁)).ne hn
  constructor
  · intro hz
    have h := reciprocal_zeta_series h₀ hs
    rw [hz, mul_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro he
    have h := reciprocal_zeta_series h₀ hs
    rw [he, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left hfactor

/-- The exact analytic equation evaluated at a crossing generated by the seven lengths. -/
theorem SevenTrianglePath.crossing_zeta_zero_iff (path : SevenTrianglePath) (n : ℕ) :
    let s := criticalPoint (path.crossingHeight n)
    riemannZeta s = 0 ↔ (∑' k, reciprocalZetaTerm k s) = 1 := by
  apply zeta_zero_iff_reciprocal_sum_one <;> rw [critical_point_real_part] <;> norm_num

end ReciprocalSeries

end Zeta

/-- The manuscript's construction starts with the equilateral vertices.
Their derived center and midpoints give the radii, the four normalized
measures, the reciprocal ratios, and the stationary half-line. -/
theorem reciprocal_equilateral_construction (path : SevenTrianglePath) :
    (squareSides.map (· ^ 2)).sum = 112 ^ 2 ∧
    vertexA.sqDist vertexB = 72 ∧ vertexB.sqDist vertexC = 72 ∧
    vertexC.sqDist vertexA = 72 ∧
    origin.scale 3 = (vertexA.add vertexB).add vertexC ∧
    [vertexA, vertexB, vertexC].all (fun p => decide (origin.sqDist p = 24)) = true ∧
    [midpointAB, midpointBC, midpointCA].all
      (fun p => decide (origin.sqDist p = baseMeasure)) = true ∧
    baseMeasure = 6 ∧ originatingMeasures = [1, 4, 9, 12] ∧
    reciprocalSequence = [3, 5, 8, 13, 21] ∧ totalMeasure = 26 ∧
    stationaryCoordinate = 1 / 2 ∧
    goldenRatio + goldenRatio ^ 2 = 1 ∧ goldenRatio = 1 / (1 + goldenRatio) ∧
    (∀ i : Fin 7,
      let a := path.contact i.castSucc
      let b := path.contact i.succ
      let apex := equilateralApex i.val a b
      0 < planeSqDist (onAxis a) (onAxis b) ∧
      planeSqDist (onAxis a) (onAxis b) = planeSqDist (onAxis a) apex ∧
      planeSqDist (onAxis a) (onAxis b) = planeSqDist (onAxis b) apex ∧
      reflectInAxis '' axisTriangle i.val a b = axisTriangle (i.val + 1) a b) := by
  refine ⟨square_area, by decide, by decide, by decide, by decide, by decide, by decide,
    equilateral_separations.1, equilateral_separations.2.2.2.2.1,
    reciprocal_fibonacci.1, reciprocal_pairs.2.2.1, exact_equilibrium.1,
    golden_ratio_identities.1, golden_ratio_identities.2.1, ?_⟩
  intro i
  obtain ⟨h₁, h₂, h₃⟩ := wave_triangle_equilateral i.val _ _ (path.distinctNeighbors i)
  exact ⟨h₁, h₂, h₃, reflect_axis_triangle _ _ _⟩

end ReciprocalEquilateralGeometry
