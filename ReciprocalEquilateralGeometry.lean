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

/-- Coordinates are measured from the upper left of the figure. -/
structure SquareTile where
  x : ℕ
  y : ℕ
  side : ℕ
  deriving DecidableEq

def squareTiles : List SquareTile :=
  [⟨0, 0, 50⟩, ⟨50, 0, 35⟩, ⟨85, 0, 27⟩, ⟨85, 27, 8⟩, ⟨93, 27, 19⟩,
   ⟨50, 35, 15⟩, ⟨65, 35, 17⟩, ⟨82, 35, 11⟩, ⟨82, 46, 6⟩, ⟨88, 46, 24⟩,
   ⟨0, 50, 29⟩, ⟨29, 50, 25⟩, ⟨54, 50, 9⟩, ⟨63, 50, 2⟩, ⟨63, 52, 7⟩,
   ⟨70, 52, 18⟩, ⟨54, 59, 16⟩, ⟨29, 75, 4⟩, ⟨33, 75, 37⟩,
   ⟨0, 79, 33⟩, ⟨70, 70, 42⟩]

def squareSides : List ℕ :=
  [2, 4, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19, 24, 25, 27, 29, 33, 35, 37, 42, 50]

theorem square_sizes :
    (squareTiles.map SquareTile.side).insertionSort (· ≤ ·) = squareSides ∧
    squareSides.length = 21 ∧ squareSides.Nodup := by decide

theorem square_area : (squareSides.map (· ^ 2)).sum = 112 ^ 2 := by decide

theorem square_boundary_sums :
    50 + 35 + 27 = (112 : ℕ) ∧ 50 + 29 + 33 = 112 ∧
    33 + 37 + 42 = 112 ∧ 27 + 19 + 24 + 42 = 112 := by decide

theorem square_tiles_in_bounds :
    squareTiles.all (fun s => decide (0 < s.side ∧ s.x + s.side ≤ 112 ∧ s.y + s.side ≤ 112))
      = true := by decide

theorem square_tiles_disjoint_interiors :
    squareTiles.Pairwise (fun a b =>
      a.x + a.side ≤ b.x ∨ b.x + b.side ≤ a.x ∨
      a.y + a.side ≤ b.y ∨ b.y + b.side ≤ a.y) := by
  decide

def SquareTile.coversCell (s : SquareTile) (x y : ℕ) : Bool :=
  decide (s.x ≤ x ∧ x < s.x + s.side ∧ s.y ≤ y ∧ y < s.y + s.side)

theorem square_tiles_cover_each_cell_once (x y : Fin 112) :
    (squareTiles.filter fun s => s.coversCell x.val y.val).length = 1 := by
  have h : (List.range 112).all (fun a => (List.range 112).all fun b =>
      decide ((squareTiles.filter fun s => s.coversCell a b).length = 1)) = true := by
    native_decide
  have hx := List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt)
  exact of_decide_eq_true (List.all_eq_true.mp hx y.val (List.mem_range.mpr y.isLt))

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
abbrev midpointAB : LatticePoint := ⟨3, 3, 0⟩
abbrev midpointBC : LatticePoint := ⟨0, 3, 3⟩
abbrev midpointCA : LatticePoint := ⟨3, 0, 3⟩
abbrev origin : LatticePoint := ⟨2, 2, 2⟩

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

theorem corner_and_concentric_circles :
    let corners : List (LatticePoint × List LatticePoint) :=
      [(⟨4, 1, 1⟩, [vertexA, origin, midpointAB, midpointCA]),
       (⟨1, 4, 1⟩, [vertexB, origin, midpointAB, midpointBC]),
       (⟨1, 1, 4⟩, [vertexC, origin, midpointBC, midpointCA])]
    corners.all (fun (q, ps) => ps.all fun p => decide (q.sqDist p = 6)) = true ∧
    [midpointAB, midpointBC, midpointCA].all (fun p => decide (origin.sqDist p = 6)) =
      true ∧
    [vertexA, vertexB, vertexC].all (fun p => decide (origin.sqDist p = 24)) = true := by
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

def centroidNumerator (t : LatticeTriangle) : LatticePoint := (t.a.add t.b).add t.c

/-- Circle keys record three times the center and 36 times the squared radius. -/
def circleKeys (t : LatticeTriangle) : List (LatticePoint × ℤ) :=
  let c := t.centroidNumerator
  [(c, (c.scale 2).sqDist (t.a.scale 6)),
   (c, (c.scale 2).sqDist ((t.a.add t.b).scale 3))]

def circleRadiiAgree (t : LatticeTriangle) : Bool :=
  let c := t.centroidNumerator.scale 2
  let outer p := c.sqDist (p.scale 6)
  let inner p q := c.sqDist ((p.add q).scale 3)
  decide (0 < inner t.a t.b ∧ outer t.a = outer t.b ∧ outer t.a = outer t.c ∧
    inner t.a t.b = inner t.b t.c ∧ inner t.a t.b = inner t.c t.a ∧
    outer t.a = 4 * inner t.a t.b)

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

theorem subdivision_circles_certificate :
    triangles84.all LatticeTriangle.circleRadiiAgree = true ∧
    (triangles84.flatMap LatticeTriangle.circleKeys).length = 168 ∧
    (triangles84.flatMap LatticeTriangle.circleKeys).Nodup := by native_decide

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

noncomputable def goldenRatio : ℝ := (Real.sqrt 5 - 1) / 2

theorem golden_ratio_bounds : 0 < goldenRatio ∧ goldenRatio < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  constructor
  · unfold goldenRatio
    by_contra! hn'
    nlinarith [sq_nonneg (Real.sqrt 5 - 1)]
  · unfold goldenRatio
    by_contra! hn'
    nlinarith [sq_nonneg (Real.sqrt 5 - 3)]

theorem golden_ratio_identities :
    goldenRatio + goldenRatio ^ 2 = 1 ∧
    goldenRatio = 1 / (1 + goldenRatio) ∧
    1 - goldenRatio = goldenRatio ^ 2 := by
  have h : goldenRatio + goldenRatio ^ 2 = 1 := by
    unfold goldenRatio
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  refine ⟨h, ?_, by linarith⟩
  have hne : 1 + goldenRatio ≠ 0 := by linarith [golden_ratio_bounds.1]
  apply (eq_div_iff hne).2
  nlinarith

end Reciprocal

section Wave

abbrev PlanePoint := ℝ × ℝ

noncomputable def onAxis (height : ℝ) : PlanePoint := (stationaryCoordinate, height)

def OnStationaryHalfLine (p : PlanePoint) : Prop :=
  p.1 = stationaryCoordinate ∧ 0 ≤ p.2

def planeSqDist (p q : PlanePoint) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

noncomputable def reflectInAxis (p : PlanePoint) : PlanePoint :=
  (2 * stationaryCoordinate - p.1, p.2)

theorem reflection_fixes_axis (h : ℝ) : reflectInAxis (onAxis h) = onAxis h := by
  apply Prod.ext
  · simp only [reflectInAxis, onAxis]
    ring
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
  (stationaryCoordinate + lobeSign i * (Real.sqrt 3 / 2) * (hi - lo), (lo + hi) / 2)

theorem wave_triangle_equilateral (i : ℕ) (lo hi : ℝ) (h : lo < hi) :
    0 < planeSqDist (onAxis lo) (onAxis hi) ∧
    planeSqDist (onAxis lo) (onAxis hi) =
      planeSqDist (onAxis lo) (equilateralApex i lo hi) ∧
    planeSqDist (onAxis lo) (onAxis hi) =
      planeSqDist (onAxis hi) (equilateralApex i lo hi) := by
  have hs : lobeSign i ^ 2 = 1 := lobe_sign_sq i
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx : (lobeSign i * (Real.sqrt 3 / 2) * (hi - lo)) ^ 2 =
      3 / 4 * (hi - lo) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, hs, hr]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [planeSqDist, onAxis] using sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)
  · simp only [planeSqDist, onAxis, equilateralApex]
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      sub_add_cancel_left, neg_sq, hx]
    ring
  · simp only [planeSqDist, onAxis, equilateralApex]
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
      sub_add_cancel_left, neg_sq, hx]
    ring

/-- An exact parabolic interpolation through the contacts and the equilateral
apex. Only parameters in [0,1] describe a lobe of the wave. -/
noncomputable def waveArc (i : ℕ) (lo hi t : ℝ) : PlanePoint :=
  (stationaryCoordinate + lobeSign i * (Real.sqrt 3 / 2) * (hi - lo) * (4 * t * (1 - t)),
   lo + (hi - lo) * t)

theorem wave_arc_contacts (i : ℕ) (lo hi : ℝ) :
    waveArc i lo hi 0 = onAxis lo ∧ waveArc i lo hi 1 = onAxis hi ∧
    waveArc i lo hi (1 / 2) = equilateralApex i lo hi := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Prod.ext <;> simp only [waveArc, onAxis, equilateralApex] <;> ring

theorem wave_arc_height_bounds (i : ℕ) {lo hi t : ℝ} (h : lo ≤ hi)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    lo ≤ (waveArc i lo hi t).2 ∧ (waveArc i lo hi t).2 ≤ hi := by
  change lo ≤ lo + (hi - lo) * t ∧ lo + (hi - lo) * t ≤ hi
  have hd : 0 ≤ hi - lo := sub_nonneg.mpr h
  constructor
  · linarith [mul_nonneg hd h0]
  · linarith [mul_nonneg hd (sub_nonneg.mpr h1)]

theorem wave_arc_interior_side (i : ℕ) {lo hi t : ℝ}
    (h : lo < hi) (h0 : 0 < t) (h1 : t < 1) :
    0 < lobeSign i * ((waveArc i lo hi t).1 - stationaryCoordinate) := by
  have hfactor : 0 < (Real.sqrt 3 / 2) * (hi - lo) * (4 * t * (1 - t)) :=
    mul_pos (mul_pos (div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)) (sub_pos.2 h))
      (mul_pos (mul_pos (by norm_num) h0) (sub_pos.2 h1))
  change 0 < lobeSign i *
    (stationaryCoordinate + lobeSign i * (Real.sqrt 3 / 2) * (hi - lo) *
      (4 * t * (1 - t)) - stationaryCoordinate)
  convert hfactor using 1
  calc
    _ = lobeSign i ^ 2 * ((Real.sqrt 3 / 2) * (hi - lo) * (4 * t * (1 - t))) := by ring
    _ = _ := by rw [lobe_sign_sq, one_mul]

theorem wave_arc_crosses_only_at_contacts (i : ℕ) {lo hi t : ℝ}
    (h : lo < hi) (hlo : 0 ≤ lo) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    OnStationaryHalfLine (waveArc i lo hi t) ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro haxis
    by_contra! he
    have hp := wave_arc_interior_side i h (lt_of_le_of_ne h0 (Ne.symm he.1))
      (lt_of_le_of_ne h1 he.2)
    rw [haxis.1, sub_self, mul_zero] at hp
    exact (lt_irrefl 0) hp
  · rintro (rfl | rfl)
    · rw [(wave_arc_contacts i lo hi).1]
      exact ⟨rfl, hlo⟩
    · rw [(wave_arc_contacts i lo hi).2.1]
      exact ⟨rfl, hlo.trans h.le⟩

/-- A lobe joins consecutive crossings of any strictly increasing height list. -/
noncomputable def waveLobe {n : ℕ} (height : Fin (n + 1) → ℝ) (i : Fin n) (t : ℝ) :
    PlanePoint :=
  waveArc i.val (height i.castSucc) (height i.succ) t

theorem wave_lobe_contacts {n : ℕ} (height : Fin (n + 1) → ℝ) (i : Fin n) :
    waveLobe height i 0 = onAxis (height i.castSucc) ∧
    waveLobe height i 1 = onAxis (height i.succ) := by
  have h := wave_arc_contacts i.val (height i.castSucc) (height i.succ)
  exact ⟨h.1, h.2.1⟩

theorem adjacent_lobes_share_contact {n : ℕ} (height : Fin (n + 2) → ℝ) (i : Fin n) :
    waveLobe height i.castSucc 1 = waveLobe height i.succ 0 := by
  rw [(wave_lobe_contacts height i.castSucc).2, (wave_lobe_contacts height i.succ).1]
  rfl

/-- Each displayed group contains three intervals, sharing its last contact
with the next group. Lean indices start at 0, whereas figure labels start at 1. -/
def groupedLobe (group : Fin 6) (within : Fin 3) : Fin 18 :=
  ⟨3 * group.val + within.val, by omega⟩

theorem six_groups_cover_nineteen_crossings :
    ((List.finRange 6).flatMap fun g => (List.finRange 3).map fun j => (groupedLobe g j).val) =
      List.range 18 ∧
    ((List.finRange 6).map fun g =>
      ((groupedLobe g 0).val + 1, (groupedLobe g 2).val + 2)) =
      [(1, 4), (4, 7), (7, 10), (10, 13), (13, 16), (16, 19)] := by decide

end Wave

section Zeta

/-- Exact complex point at the reciprocal equilibrium. -/
noncomputable def criticalPoint (height : ℝ) : ℂ := ⟨stationaryCoordinate, height⟩

theorem critical_point_real_part (height : ℝ) : (criticalPoint height).re = 1 / 2 :=
  exact_equilibrium.1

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

/-- The theorem applied to the manuscript's ten contacts and the site's
nineteen contacts uses the same exact sequence of zeta ordinates. -/
theorem certified_wave_contacts {n : ℕ} {height : Fin (n + 1) → ℝ}
    (cert : CertifiedZetaHeights height) (i : Fin n) :
    let lo := exactZetaHeights n i.castSucc
    let hi := exactZetaHeights n i.succ
    waveLobe (exactZetaHeights n) i 0 = onAxis lo ∧
    waveLobe (exactZetaHeights n) i 1 = onAxis hi ∧
    PositiveNontrivialZero (criticalPoint lo) ∧
    PositiveNontrivialZero (criticalPoint hi) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (OnStationaryHalfLine (waveLobe (exactZetaHeights n) i t) ↔ t = 0 ∨ t = 1)) := by
  have heq : height = exactZetaHeights n := funext cert.eq_exact
  rw [← heq]
  have h := wave_lobe_contacts height i
  refine ⟨h.1, h.2, cert.positiveNontrivial _, cert.positiveNontrivial _, ?_⟩
  intro t h0 h1
  exact wave_arc_crosses_only_at_contacts i.val
    (cert.increasing (show i.castSucc < i.succ from Nat.lt_succ_self _))
    (cert.positive _).le h0 h1

noncomputable def manuscriptLobe (i : Fin 9) (t : ℝ) : PlanePoint :=
  waveLobe (exactZetaHeights 9) i t

noncomputable def siteLobe (g : Fin 6) (j : Fin 3) (t : ℝ) : PlanePoint :=
  waveLobe (exactZetaHeights 18) (groupedLobe g j) t

theorem certified_exact_zeta_crossing {n : ℕ} {height : Fin (n + 1) → ℝ}
    (cert : CertifiedZetaHeights height) (i : Fin (n + 1)) :
    (criticalPoint (exactZetaHeights n i)).re = 1 / 2 ∧
    riemannZeta (criticalPoint (exactZetaHeights n i)) = 0 := by
  refine ⟨critical_point_real_part _, ?_⟩
  rw [← cert.eq_exact i]
  exact cert.zero i

end Zeta

end ReciprocalEquilateralGeometry
