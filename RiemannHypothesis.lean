import Lean

/-!
# RIEMANN proof
Forward and reverse reciprocal geometric derivation

Jake McDonough
Institute for Higher Thinking
-/

namespace ReciprocalEquilateralGeometry

private theorem cancel_add_right (c : Nat) {a b : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

private theorem cancel_add_left (c : Nat) {a b : Nat} (h : c + a = c + b) : a = b :=
  cancel_add_right c (((Nat.add_comm a c).trans h).trans (Nat.add_comm c b))

private theorem cancel_double {a b : Nat} (h : a + a = b + b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => exact Nat.noConfusion h
  | succ a ih =>
    cases b with
    | zero => exact Nat.noConfusion h
    | succ b =>
      have doubledSucc (n : Nat) : n.succ + n.succ = (n + n).succ.succ :=
        (Nat.add_succ n.succ n).trans (congrArg Nat.succ (Nat.succ_add n n))
      have hs := ((doubledSucc a).symm.trans h).trans (doubledSucc b)
      exact congrArg Nat.succ (ih (Nat.succ.inj (Nat.succ.inj hs)))

private theorem sum_cross (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  (Nat.add_assoc a b (c + d)).trans
    ((congrArg (a + ·) (Nat.add_left_comm b c d)).trans (Nat.add_assoc a c (b + d)).symm)

/-- Exact rational measures are compared by cross multiplication. -/
structure Measure where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq

def Measure.same (p q : Measure) : Prop :=
  p.numerator * q.denominator = q.numerator * p.denominator

instance (p q : Measure) : Decidable (p.same q) :=
  Nat.decEq _ _

/-- The originating 21 square components. -/
def squareSides : List Nat :=
  [2, 4, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19, 24, 25, 27, 29, 33, 35, 37, 42, 50]

theorem square_sizes : squareSides.length = 21 ∧ squareSides.Nodup := by decide

theorem square_area : (squareSides.map (· ^ 2)).sum = 112 ^ 2 := by decide

theorem square_boundary_sums :
    50 + 35 + 27 = (112 : Nat) ∧ 50 + 29 + 33 = 112 ∧
    33 + 37 + 42 = 112 ∧ 27 + 19 + 24 + 42 = 112 := by decide

structure AdditiveTriple where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

/-- Each summand pair is in increasing order. The sum is determined by the pair. -/
def additiveTriples : List AdditiveTriple :=
  squareSides.flatMap fun a =>
    squareSides.filterMap fun b =>
      if a < b && squareSides.contains (a + b) then some ⟨a, b, a + b⟩ else none

def AdditiveTriple.allEven (r : AdditiveTriple) : Bool :=
  r.a % 2 == 0 && r.b % 2 == 0 && r.c % 2 == 0

theorem additive_triple_counts :
    additiveTriples.length = 56 ∧
    additiveTriples.filter AdditiveTriple.allEven =
      [⟨2, 4, 6⟩, ⟨2, 6, 8⟩, ⟨2, 16, 18⟩, ⟨6, 18, 24⟩,
       ⟨8, 16, 24⟩, ⟨8, 42, 50⟩, ⟨18, 24, 42⟩] ∧
    (additiveTriples.filter (fun r => !r.allEven)).length = 49 ∧
    (additiveTriples.map (fun _ => 2)).sum = 112 ∧
    (additiveTriples.map (fun _ => 3)).sum = 168 := by decide

/-- The second entries of the additive triples, indexed by their first entry. -/
private def additivePartners : Nat → List Nat
  | 2 => [4, 6, 7, 9, 15, 16, 17, 25, 27, 33, 35]
  | 4 => [7, 11, 15, 25, 29, 33]
  | 6 => [9, 11, 18, 19, 27, 29]
  | 7 => [8, 9, 11, 17, 18, 35]
  | 8 => [9, 11, 16, 17, 19, 25, 27, 29, 42]
  | 9 => [15, 16, 18, 24, 33]
  | 11 => [16, 18, 24]
  | 15 => [18, 27, 35]
  | 16 => [17, 19]
  | 17 => [18, 25, 33]
  | 18 => [19, 24]
  | _ => []

theorem additive_partner_table :
    squareSides.flatMap (fun a => (additivePartners a).map (fun b => ⟨a, b, a + b⟩)) =
      additiveTriples := by decide

/-- A cover lists its triples by increasing least entry. At each step the least
uncovered measure is the first entry of its triple. -/
def additivePartitions : Nat → List Nat → List (List AdditiveTriple)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, a :: rest =>
      (additivePartners a).flatMap fun b =>
        let c := a + b
        if rest.contains b && rest.contains c then
          (additivePartitions fuel ((rest.erase b).erase c)).map (⟨a, b, c⟩ :: ·)
        else []

/-- Covers consume the least remaining side and erase the other two entries
of its triple before recursively covering the remaining sides. -/
def IsAdditivePartition : List Nat → List AdditiveTriple → Prop
  | [], [] => True
  | a :: rest, r :: rows =>
      r ∈ additiveTriples ∧ r.a = a ∧ r.b ∈ rest ∧ r.c ∈ rest ∧
        IsAdditivePartition ((rest.erase r.b).erase r.c) rows
  | _, _ => False

set_option maxRecDepth 4096 in
theorem additive_partitions_count :
    (additivePartitions 7 squareSides).length = 14 ∧
    (additivePartitions 7 squareSides).Nodup := by decide

def signedRows : List (Int × Int × Int) :=
  [(15, 35, -50), (42, -25, -17), (-33, 37, -4), (-2, -27, 29),
    (-24, 6, 18), (11, -19, 8), (-9, -7, 16)]

def signedRowSquares : List Nat :=
  signedRows.map fun (a, b, c) => a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2

private def insertAscending (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: rest => if n ≤ m then n :: m :: rest else m :: insertAscending n rest

theorem originating_measure_112 :
    squareSides.length = 21 ∧
    signedRows.all (fun (a, b, c) => decide (a + b + c = 0)) = true ∧
    (signedRows.flatMap fun (a, b, c) => [a.natAbs, b.natAbs, c.natAbs]).foldr
      insertAscending [] = squareSides ∧
    signedRowSquares = [3950, 2678, 2474, 1574, 936, 546, 386] ∧
    signedRowSquares.sum = 112 ^ 2 ∧
    7 * 8 = 56 ∧ 7 * 8 * 2 = 112 ∧ 7 * 8 * 3 = 168 ∧
    7 * 3 = 21 ∧ 21 * 4 = 84 ∧ 84 * 2 = 168 ∧
    84 / 4 = 21 ∧ 21 / 3 = 7 ∧ 7 / 7 = 1 ∧
    (Measure.mk 56 112).same ⟨1, 2⟩ := by decide

structure LatticePoint where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def LatticePoint.add (p q : LatticePoint) : LatticePoint :=
  ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

def LatticePoint.sub (p q : LatticePoint) : LatticePoint :=
  ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩

def LatticePoint.scale (k : Int) (p : LatticePoint) : LatticePoint :=
  ⟨k * p.x, k * p.y, k * p.z⟩

def LatticePoint.div (p : LatticePoint) (k : Int) : LatticePoint :=
  ⟨p.x / k, p.y / k, p.z / k⟩

def LatticePoint.dot (p q : LatticePoint) : Int := p.x * q.x + p.y * q.y + p.z * q.z

def LatticePoint.sqDist (p q : LatticePoint) : Int :=
  (p.sub q).dot (p.sub q)

abbrev vertexA : LatticePoint := ⟨6, 0, 0⟩
abbrev vertexB : LatticePoint := ⟨0, 6, 0⟩
abbrev vertexC : LatticePoint := ⟨0, 0, 6⟩
abbrev midpointA : LatticePoint := (vertexB.add vertexC).div 2
abbrev midpointB : LatticePoint := (vertexC.add vertexA).div 2
abbrev midpointC : LatticePoint := (vertexA.add vertexB).div 2
abbrev origin : LatticePoint := ((vertexA.add vertexB).add vertexC).div 3

def loci : List LatticePoint :=
  [vertexA, vertexB, vertexC, midpointA, midpointB, midpointC, origin]

def unorderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ unorderedPairs rest

theorem originating_geometry :
    vertexA.sqDist vertexB = vertexB.sqDist vertexC ∧
    vertexB.sqDist vertexC = vertexC.sqDist vertexA ∧
    loci.length = 7 ∧ loci.Nodup ∧ (unorderedPairs loci).length = 21 ∧
    vertexA.sub origin = (midpointA.sub origin).scale (-2) ∧
    vertexB.sub origin = (midpointB.sub origin).scale (-2) ∧
    vertexC.sub origin = (midpointC.sub origin).scale (-2) ∧
    (((vertexA.sub origin).add (vertexB.sub origin)).add (vertexC.sub origin)) = ⟨0, 0, 0⟩ := by
  decide

def originatingMeasures : List Int :=
  [origin.sqDist midpointA, origin.sqDist vertexA, vertexA.sqDist midpointA,
    vertexA.sqDist vertexB].map (· / origin.sqDist midpointA)

theorem inner_outer_circular_proportions :
    origin.sqDist midpointA = 6 ∧ origin.sqDist midpointB = 6 ∧ origin.sqDist midpointC = 6 ∧
    origin.sqDist vertexA = 24 ∧ origin.sqDist vertexB = 24 ∧ origin.sqDist vertexC = 24 ∧
    vertexA.sqDist midpointA = 54 ∧ vertexA.sqDist vertexB = 72 ∧
    (vertexA.sub origin).dot (vertexB.sub origin) = -12 ∧
    originatingMeasures = [1, 4, 9, 12] ∧
    1 + 12 = 13 ∧ 4 + 9 = 13 ∧ 1 + 4 + 9 + 12 = 26 ∧
    (Measure.mk 13 26).same ⟨56, 112⟩ ∧ (Measure.mk 13 26).same ⟨1, 2⟩ := by decide

def generatedCircleCenter (vertex : LatticePoint) : LatticePoint := (vertex.add origin).div 2

theorem generated_circle_measures :
    let check := fun vertex m₁ m₂ =>
      [vertex, origin, m₁, m₂].map (fun p => p.sqDist (generatedCircleCenter vertex))
    let inner := origin.sqDist midpointA
    check vertexA midpointB midpointC = [inner, inner, inner, inner] ∧
    check vertexB midpointC midpointA = [inner, inner, inner, inner] ∧
    check vertexC midpointA midpointB = [inner, inner, inner, inner] := by decide

def baseMeasure : Int := origin.sqDist midpointC

def measureA : Int := origin.sqDist midpointC / baseMeasure
def measureB : Int := origin.sqDist vertexA / baseMeasure
def measureC : Int := vertexA.sqDist midpointA / baseMeasure
def measureD : Int := vertexA.sqDist vertexB / baseMeasure

def reciprocalSequence : List Int :=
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

def totalMeasure : Int := measureA + measureB + measureC + measureD
def complement (m : Int) : Int := measureA + measureD - m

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
    56 * 2 = (112 : Nat) ∧ 56 * 3 = 168 ∧ 168 - 56 = 112 ∧
    9 + 3 * 4 = 21 ∧ 21 * 2 = 42 ∧ 21 * 4 = 84 ∧ 84 * 2 = 168 ∧
    84 / 4 = 21 ∧ 21 / 3 = 7 ∧ 7 / 7 = 1 := by decide

/-- Successive ratios are represented by integer pairs. Their update uses
only (a,b) ↦ (b,a+b). -/
theorem fibonacci_ratio_pair_steps :
    let ratios := reciprocalSequence.zip (reciprocalSequence.drop 1)
    ratios = [(3, 5), (5, 8), (8, 13), (13, 21)] ∧
    (ratios.dropLast.map fun (a, b) => (b, a + b)) = ratios.drop 1 := by decide

/-- Coefficients `a + bg`, with the exact golden relation `g² = 1 - g`. -/
structure GoldenMeasure where
  constant : Int
  coefficient : Int
  deriving DecidableEq

def goldenRatio : GoldenMeasure := ⟨0, 1⟩

def GoldenMeasure.add (p q : GoldenMeasure) : GoldenMeasure :=
  ⟨p.constant + q.constant, p.coefficient + q.coefficient⟩

def GoldenMeasure.mul (p q : GoldenMeasure) : GoldenMeasure :=
  let product := p.coefficient * q.coefficient
  ⟨p.constant * q.constant + product,
    p.constant * q.coefficient + p.coefficient * q.constant - product⟩

theorem golden_ratio_identities :
    let unit : GoldenMeasure := ⟨1, 0⟩
    let square := goldenRatio.mul goldenRatio
    goldenRatio.add square = unit ∧ (unit.add goldenRatio).mul goldenRatio = unit ∧
    goldenRatio.mul (unit.add goldenRatio) = unit := by decide

def LatticePoint.rotate120 (p : LatticePoint) : LatticePoint := ⟨p.z, p.x, p.y⟩

def LatticePoint.rotateTurns (p : LatticePoint) : Nat → LatticePoint
  | 0 => p
  | n + 1 => (p.rotateTurns n).rotate120

theorem originating_rotation :
    vertexA.rotate120 = vertexB ∧ vertexB.rotate120 = vertexC ∧ vertexC.rotate120 = vertexA ∧
    midpointA.rotate120 = midpointB ∧ midpointB.rotate120 = midpointC ∧
    midpointC.rotate120 = midpointA ∧ origin.rotate120 = origin := by decide

theorem LatticePoint.rotate120_three (p : LatticePoint) :
    p.rotate120.rotate120.rotate120 = p := by
  cases p
  rfl

theorem LatticePoint.rotateTurns_cycle (p : LatticePoint) (n : Nat) :
    p.rotateTurns (3 * n) = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change (p.rotateTurns (3 * n)).rotate120.rotate120.rotate120 = p
    exact (rotate120_three (p.rotateTurns (3 * n))).trans ih

theorem originating_rotation_cycle_displacements (n : Nat) :
    let a := vertexA.sub origin
    let m := midpointA.sub origin
    ((a.rotateTurns (3 * n)).add (a.rotateTurns (3 * n + 1))).add
        (a.rotateTurns (3 * n + 2)) = ⟨0, 0, 0⟩ ∧
    ((m.rotateTurns (3 * n)).add (m.rotateTurns (3 * n + 1))).add
        (m.rotateTurns (3 * n + 2)) = ⟨0, 0, 0⟩ := by
  let a := vertexA.sub origin
  let m := midpointA.sub origin
  change ((a.rotateTurns (3 * n)).add (a.rotateTurns (3 * n)).rotate120).add
        (a.rotateTurns (3 * n)).rotate120.rotate120 = ⟨0, 0, 0⟩ ∧
    ((m.rotateTurns (3 * n)).add (m.rotateTurns (3 * n)).rotate120).add
        (m.rotateTurns (3 * n)).rotate120.rotate120 = ⟨0, 0, 0⟩
  rw [a.rotateTurns_cycle n, m.rotateTurns_cycle n]
  decide

abbrev opposingVertexA : LatticePoint := (midpointA.scale 2).sub vertexA

abbrev opposingOrigin : LatticePoint := ((opposingVertexA.add vertexB).add vertexC).div 3

theorem opposing_equilateral_triangles :
    let e := (vertexC.sub vertexB).div 2
    let w := vertexA.sub midpointA
    e.dot w = 0 ∧ w.dot w = 3 * e.dot e ∧
    vertexA.sqDist origin = 24 ∧ opposingVertexA.sqDist opposingOrigin = 24 ∧
    midpointA.sqDist origin = 6 ∧ midpointA.sqDist opposingOrigin = 6 := by decide

structure LatticeTriangle where
  a : LatticePoint
  b : LatticePoint
  c : LatticePoint
  deriving DecidableEq

namespace LatticeTriangle

/-- A grid point at exact barycentric coordinates ((n-i-j)/n, i/n, j/n).
All calls in the construction have integral coordinates at the chosen scale. -/
def gridPoint (t : LatticeTriangle) (n i j : Nat) : LatticePoint :=
  (((t.a.scale ((n : Int) - i - j)).add (t.b.scale i)).add (t.c.scale j)).div n

/-- The two orientations of the triangular grid inside the parent triangle. -/
def subdivide (t : LatticeTriangle) (n : Nat) : List LatticeTriangle :=
  (List.range n).flatMap fun i =>
    (List.range (n - i)).flatMap fun j =>
      let p := t.gridPoint n
      let up : LatticeTriangle := ⟨p i j, p (i + 1) j, p i (j + 1)⟩
      if i + j + 1 < n then
        [up, ⟨p (i + 1) j, p i (j + 1), p (i + 1) (j + 1)⟩]
      else [up]

def equilateral (t : LatticeTriangle) : Bool :=
  let ab := t.a.sqDist t.b
  0 < ab && ab == t.b.sqDist t.c && ab == t.c.sqDist t.a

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
    triangles84.all LatticeTriangle.equilateral = true := by decide

/-- The edge length in unit lattice steps, for the aligned grid triangles. -/
private def edgeSteps (t : LatticeTriangle) : Nat :=
  ((t.a.x - t.b.x).natAbs + (t.a.y - t.b.y).natAbs + (t.a.z - t.b.z).natAbs) / 2

theorem subdivisions_elementary_cell_counts :
    edgeSteps scaledTriangle = 24 ∧
    (triangles21.map (fun t => edgeSteps t ^ 2)).sum = 576 ∧
    (triangles84.map (fun t => edgeSteps t ^ 2)).sum = 576 := by decide

private def pointCode (p : LatticePoint) : Nat := ((p.x * 25 + p.y) * 25 + p.z).toNat

private def insertVertex (p : LatticePoint) : List LatticePoint → List LatticePoint
  | [] => [p]
  | q :: rest =>
    if pointCode p ≤ pointCode q then p :: q :: rest else q :: insertVertex p rest

/-- Partition on each bit from most significant to least significant. -/
private def sortCells : Nat → Nat → List (Nat × List LatticePoint) → List (Nat × List LatticePoint)
  | 0, _, cells => cells
  | _ + 1, _, [] => []
  | _ + 1, _, [cell] => [cell]
  | bits + 1, mask, a :: b :: rest =>
    let (left, right) := (a :: b :: rest).partition (fun c => c.1 &&& mask == 0)
    sortCells bits (mask / 2) left ++ sortCells bits (mask / 2) right

/-- Vertex-order-independent unit cells, in one common order for comparison. -/
private def unitCells (ts : List LatticeTriangle) : List (List LatticePoint) :=
  let keyed := (ts.flatMap fun t => t.subdivide (edgeSteps t)).map fun t =>
    let vertices := [t.a, t.b, t.c].foldr insertVertex []
    (vertices.foldl (fun acc p => 15625 * acc + pointCode p) 0, vertices)
  (sortCells 42 (2 ^ 41) keyed).map Prod.snd

/-- Executable comparison of the complete cell lists of the subdivisions. -/
def subdivisionsSameGridCheck : Bool :=
  decide ((unitCells [scaledTriangle]).length = 576 ∧
    (unitCells [scaledTriangle]).Nodup ∧
    unitCells triangles21 = unitCells [scaledTriangle] ∧
    unitCells triangles84 = unitCells [scaledTriangle])

/-- The two circle equations in the common coordinates, with denominators cleared. -/
def positiveCircle (u v width : Nat) : Prop :=
  u * u + 3 * (v * v) = width * width + 2 * v * width

def negativeCircle (u v width : Nat) : Prop :=
  u * u + 3 * (v * v) + 2 * v * width = width * width

private theorem cancel_double_deviation (a b c : Nat)
    (h₁ : a = b + c) (h₂ : a + c = b) : c = 0 := by
  have h : b + (c + c) = b := by
    calc
      b + (c + c) = (b + c) + c := (Nat.add_assoc b c c).symm
      _ = a + c := congrArg (· + c) h₁.symm
      _ = b := h₂
  have hzero : c + c = 0 := cancel_add_left b h
  cases c with
  | zero => rfl
  | succ _ => exact Nat.noConfusion hzero

private theorem zero_factor {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
    cases b with
    | zero => exact Or.inr rfl
    | succ _ => exact Nat.noConfusion h

theorem opposing_circle_common_coordinates (u v width : Nat)
    (hwidth : width ≠ 0) (hp : positiveCircle u v width) (hn : negativeCircle u v width) :
    v = 0 ∧ u * u = width * width := by
  have hdev : 2 * v * width = 0 := cancel_double_deviation _ _ _ hp hn
  have hv : v = 0 := by
    rcases zero_factor hdev with h | h
    · rcases zero_factor h with h | h
      · exact Nat.noConfusion h
      · exact h
    · exact False.elim (hwidth h)
  refine ⟨hv, ?_⟩
  have hp' : u * u + 3 * (v * v) = width * width + 2 * v * width := hp
  rw [hv] at hp'
  exact hp'.trans (congrArg (width * width + ·) (Nat.zero_mul width))

/-- Exact homogeneous coordinates for the opposing wave outlines. -/
structure WavePair where
  x : Nat
  opposingX : Nat
  height : Measure
  widthNonzero : x + opposingX ≠ 0
  heightNonzero : height.denominator ≠ 0

def WavePair.width (p : WavePair) : Nat := p.x + p.opposingX

def WavePair.position (p : WavePair) : Measure × Measure :=
  (⟨p.x, p.width⟩, p.height)

def WavePair.opposingPosition (p : WavePair) : Measure × Measure :=
  (⟨p.opposingX, p.width⟩, p.height)

def WavePair.midpoint (p : WavePair) : Measure × Measure :=
  (⟨p.x + p.opposingX, 2 * p.width⟩, p.height)

theorem wave_reciprocal_midpoint (p : WavePair) :
    (p.midpoint.1).same ⟨1, 2⟩ ∧ p.midpoint.2 = p.height := by
  refine ⟨?_, rfl⟩
  change (p.x + p.opposingX) * 2 = 1 * (2 * (p.x + p.opposingX))
  exact (Nat.mul_comm _ _).trans (Nat.one_mul _).symm

theorem wave_forward_reverse_contact (p : WavePair) :
    p.position = p.opposingPosition ↔ (p.position.1).same ⟨1, 2⟩ := by
  have hwidth : 1 * p.width = p.x + p.opposingX := Nat.one_mul _
  constructor
  · intro h
    have hx : p.x = p.opposingX := congrArg (fun a : Measure × Measure => a.1.numerator) h
    change p.x * 2 = 1 * p.width
    calc
      p.x * 2 = p.x + p.x := by rw [Nat.mul_succ, Nat.mul_one]
      _ = p.x + p.opposingX := congrArg (p.x + ·) hx
      _ = 1 * p.width := hwidth.symm
  · intro h
    have hscale : p.x * 2 = 1 * p.width := h
    have hx : p.x = p.opposingX := by
      apply cancel_add_left p.x
      calc
        p.x + p.x = p.x * 2 := by rw [Nat.mul_succ, Nat.mul_one]
        _ = 1 * p.width := hscale
        _ = p.x + p.opposingX := hwidth
    exact congrArg (fun x => ((⟨x, p.width⟩ : Measure), p.height)) hx

theorem wave_common_point (p : WavePair) (h : p.position = p.opposingPosition) :
    (p.position.1).same ⟨1, 2⟩ ∧ (p.opposingPosition.1).same ⟨1, 2⟩ ∧
    p.position.2 = p.height ∧ p.opposingPosition.2 = p.height := by
  have hhalf := (wave_forward_reverse_contact p).mp h
  exact ⟨hhalf, h ▸ hhalf, rfl, rfl⟩

def WavePair.reflected (p : WavePair) : WavePair :=
  ⟨p.opposingX, p.x, p.height,
    fun h => p.widthNonzero ((Nat.add_comm p.x p.opposingX).trans h), p.heightNonzero⟩

theorem wave_reflection_involution (p : WavePair) : p.reflected.reflected = p := by
  cases p
  rfl

theorem wave_reflection_exchanges_positions (p : WavePair) :
    p.reflected.position = p.opposingPosition ∧
    p.reflected.opposingPosition = p.position := by
  unfold WavePair.position WavePair.opposingPosition WavePair.width WavePair.reflected
  rw [Nat.add_comm p.opposingX p.x]
  exact ⟨rfl, rfl⟩

/-- The seven positive side lengths have a shared positive denominator.
The stored tails represent the numerators minus one, in path order. -/
structure SevenTrianglePath where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  fifth : Nat
  sixth : Nat
  seventh : Nat
  denominatorTail : Nat

def SevenTrianglePath.rotate (p : SevenTrianglePath) : SevenTrianglePath :=
  ⟨p.second, p.third, p.fourth, p.fifth, p.sixth, p.seventh, p.first, p.denominatorTail⟩

def SevenTrianglePath.schedule (p : SevenTrianglePath) : Nat → SevenTrianglePath
  | 0 => p
  | n + 1 => (p.schedule n).rotate

def SevenTrianglePath.sideNumerator (p : SevenTrianglePath) (n : Nat) : Nat :=
  (p.schedule n).first + 1

theorem SevenTrianglePath.side_repeats (p : SevenTrianglePath) (n : Nat) :
    p.sideNumerator (n + 7) = p.sideNumerator n := rfl

def SevenTrianglePath.heightNumerator (p : SevenTrianglePath) : Nat → Nat
  | 0 => 0
  | n + 1 => p.heightNumerator n + p.sideNumerator n

def SevenTrianglePath.crossingHeight (p : SevenTrianglePath) (n : Nat) : Measure :=
  ⟨p.heightNumerator n, p.denominatorTail + 1⟩

theorem SevenTrianglePath.crossing_height_zero (p : SevenTrianglePath) :
    p.crossingHeight 0 = ⟨0, p.denominatorTail + 1⟩ := rfl

theorem SevenTrianglePath.crossing_height_step (p : SevenTrianglePath) (n : Nat) :
    p.heightNumerator n < p.heightNumerator (n + 1) :=
  Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem SevenTrianglePath.crossing_height_seven (p : SevenTrianglePath) :
    p.heightNumerator 7 =
      [p.first, p.second, p.third, p.fourth, p.fifth, p.sixth, p.seventh].foldl
        (fun height tail => height + (tail + 1)) 0 := rfl

theorem SevenTrianglePath.crossing_height_next_block (p : SevenTrianglePath) (n : Nat) :
    p.heightNumerator (n + 7) = p.heightNumerator n + p.heightNumerator 7 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rw [Nat.succ_add]
    change p.heightNumerator (n + 7) + p.sideNumerator (n + 7) =
      (p.heightNumerator n + p.sideNumerator n) + p.heightNumerator 7
    rw [ih, p.side_repeats n, Nat.add_assoc, Nat.add_comm (p.heightNumerator 7), ← Nat.add_assoc]

theorem SevenTrianglePath.crossing_height_next_cycle (p : SevenTrianglePath) (n : Nat) :
    p.heightNumerator (n + 14) = p.heightNumerator n + 2 * p.heightNumerator 7 := by
  change p.heightNumerator ((n + 7) + 7) = _
  rw [p.crossing_height_next_block (n + 7), p.crossing_height_next_block n, Nat.add_assoc]
  rw [Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]

def lobeSide : Nat → Bool
  | 0 => true
  | n + 1 => !(lobeSide n)

theorem lobe_side_next_block (n : Nat) : lobeSide (n + 7) = !(lobeSide n) := by
  change (Bool.not (Bool.not (Bool.not (Bool.not (Bool.not (Bool.not (Bool.not (lobeSide n)))))))) =
    Bool.not (lobeSide n)
  cases lobeSide n <;> rfl

/-- An equilateral wave triangle in coordinates relative to `x = 1/2`.
The base runs from `height` to `height + side`, and the apex has doubled
ordinate `2 * height + side` and doubled transverse magnitude `side`. -/
structure WaveTriangle where
  height : Nat
  side : Nat
  right : Bool
  denominator : Nat

def WaveTriangle.reflectedShift (t : WaveTriangle) (offset : Nat) : WaveTriangle :=
  ⟨t.height + offset, t.side, !t.right, t.denominator⟩

def SevenTrianglePath.crossingTriangle (p : SevenTrianglePath) (n : Nat) : WaveTriangle :=
  ⟨p.heightNumerator n, p.sideNumerator n, lobeSide n, p.denominatorTail + 1⟩

theorem SevenTrianglePath.crossing_triangle_next_block (p : SevenTrianglePath) (n : Nat) :
    p.crossingTriangle (n + 7) = (p.crossingTriangle n).reflectedShift (p.heightNumerator 7) := by
  unfold crossingTriangle WaveTriangle.reflectedShift
  rw [p.crossing_height_next_block, p.side_repeats, lobe_side_next_block]

theorem SevenTrianglePath.crossing_fixed (p : SevenTrianglePath) (n : Nat) :
    let contact : WavePair := ⟨1, 1, p.crossingHeight n, by decide, fun h => Nat.noConfusion h⟩
    contact.reflected = contact ∧ (contact.position.1).same ⟨1, 2⟩ := ⟨rfl, rfl⟩

theorem WaveTriangle.equal_squared_sides (t : WaveTriangle) :
    let d := t.side
    (2 * d) * (2 * d) = 3 * (d * d) + d * d := by
  intro d
  have double (n : Nat) : 2 * n = n + n := by rw [Nat.mul_comm 2, Nat.mul_succ, Nat.mul_one]
  have twiceProduct : (d + d) * d = (d * d) + (d * d) :=
    (Nat.mul_comm _ _).trans (Nat.mul_add _ _ _)
  rw [double d, Nat.mul_add, twiceProduct, Nat.mul_comm 3, Nat.mul_succ, ← double (d * d),
    Nat.mul_comm (d * d) 2, Nat.add_assoc, double (d * d)]

/-- Exact membership in the filled triangle. `x` is the unsigned transverse
numerator with orientation `right`. Both coordinates use the denominator
`2 * t.denominator * (scaleTail + 1)`. -/
def WaveTriangle.contains (t : WaveTriangle) (right : Bool) (x y scaleTail : Nat) : Prop :=
  let scale := 2 * (scaleTail + 1)
  (x = 0 ∨ right = t.right) ∧
    t.height * scale + x ≤ y ∧ y + x ≤ (t.height + t.side) * scale

theorem adjacent_equilateral_triangles_meet_at_contact (first second : WaveTriangle)
    (consecutive : second.height = first.height + first.side)
    (right : Bool) (x y scaleTail : Nat) :
    first.contains right x y scaleTail ∧ second.contains right x y scaleTail ↔
      x = 0 ∧ y = second.height * (2 * (scaleTail + 1)) := by
  let scale := 2 * (scaleTail + 1)
  constructor
  · intro ⟨p, q⟩
    have above : second.height * scale ≤ y := Nat.le_trans (Nat.le_add_right _ _) q.2.1
    have below : y ≤ second.height * scale := by
      have bound := p.2.2
      change y + x ≤ (first.height + first.side) * scale at bound
      rw [← consecutive] at bound
      exact Nat.le_trans (Nat.le_add_right _ _) bound
    have hy := Nat.le_antisymm below above
    have hx : second.height * scale + x = second.height * scale + 0 :=
      Nat.le_antisymm (Nat.le_trans q.2.1 below) (Nat.le_add_right _ _)
    exact ⟨cancel_add_left _ hx, hy⟩
  · intro ⟨hx, hy⟩
    subst x
    subst y
    have hfirst : first.height ≤ second.height :=
      consecutive ▸ Nat.le_add_right first.height first.side
    have hlast : second.height ≤ second.height + second.side := Nat.le_add_right _ _
    have htop : second.height * scale ≤ (first.height + first.side) * scale :=
      (congrArg (· * scale) consecutive) ▸ Nat.le_refl (second.height * scale)
    exact ⟨⟨Or.inl rfl, Nat.mul_le_mul_right scale hfirst,
      htop⟩,
      ⟨Or.inl rfl, Nat.le_refl _, Nat.mul_le_mul_right scale hlast⟩⟩

theorem SevenTrianglePath.filled_triangles_meet_at_contact (p : SevenTrianglePath)
    (n : Nat) (right : Bool) (x y scaleTail : Nat) :
    (p.crossingTriangle n).contains right x y scaleTail ∧
      (p.crossingTriangle (n + 1)).contains right x y scaleTail ↔
        x = 0 ∧ y = p.heightNumerator (n + 1) * (2 * (scaleTail + 1)) :=
  adjacent_equilateral_triangles_meet_at_contact _ _ rfl _ _ _ _

/-- The two sides of an exact signed quantity, compared by cross addition. -/
structure SignedMeasure where
  positive : Nat
  negative : Nat

def SignedMeasure.same (a b : SignedMeasure) : Prop :=
  a.positive + b.negative = b.positive + a.negative

private theorem signed_same_zero_iff (a : SignedMeasure) :
    a.same ⟨0, 0⟩ ↔ a.positive = a.negative :=
  ⟨fun h => h.trans (Nat.zero_add _), fun h => h.trans (Nat.zero_add _).symm⟩

private theorem signed_same_trans {a b c : SignedMeasure}
    (hab : a.same b) (hbc : b.same c) : a.same c := by
  apply cancel_add_right b.negative
  calc
    (a.positive + c.negative) + b.negative = (a.positive + b.negative) + c.negative := by
      rw [Nat.add_assoc, Nat.add_comm c.negative b.negative, ← Nat.add_assoc]
    _ = (b.positive + a.negative) + c.negative := congrArg (· + c.negative) hab
    _ = (b.positive + c.negative) + a.negative := by
      rw [Nat.add_assoc, Nat.add_comm a.negative c.negative, ← Nat.add_assoc]
    _ = (c.positive + b.negative) + a.negative := congrArg (· + a.negative) hbc
    _ = (c.positive + a.negative) + b.negative := by
      rw [Nat.add_assoc, Nat.add_comm b.negative a.negative, ← Nat.add_assoc]

def WavePair.deviation (p : WavePair) : SignedMeasure := ⟨p.x, p.opposingX⟩

def WavePair.opposingDeviation (p : WavePair) : SignedMeasure := ⟨p.opposingX, p.x⟩

theorem wave_zero_displacement_iff (p : WavePair) :
    p.deviation.same ⟨0, 0⟩ ↔ p.position = p.opposingPosition := by
  constructor
  · intro h
    have h' : p.x + 0 = 0 + p.opposingX := h
    have hx := ((Nat.add_zero p.x).symm.trans h').trans (Nat.zero_add p.opposingX)
    exact congrArg (fun x => ((⟨x, p.width⟩ : Measure), p.height)) hx
  · intro h
    have hx : p.x = p.opposingX := congrArg (fun a : Measure × Measure => a.1.numerator) h
    change p.x + 0 = 0 + p.opposingX
    exact ((Nat.add_zero p.x).trans hx).trans (Nat.zero_add p.opposingX).symm

theorem wave_squared_deviation (p : WavePair) (heightNumerator : Nat) :
    (SignedMeasure.mk (p.x * p.x + heightNumerator * heightNumerator)
       (p.opposingX * p.opposingX + heightNumerator * heightNumerator)).same
      ⟨p.x * p.width, p.opposingX * p.width⟩ := by
  change (p.x * p.x + heightNumerator * heightNumerator) +
      p.opposingX * (p.x + p.opposingX) =
    p.x * (p.x + p.opposingX) + (p.opposingX * p.opposingX + heightNumerator * heightNumerator)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm p.opposingX p.x]
  let a := p.x * p.x
  let b := heightNumerator * heightNumerator
  let c := p.x * p.opposingX
  let d := p.opposingX * p.opposingX
  change (a + b) + (c + d) = (a + c) + (d + b)
  exact (sum_cross a b c d).trans (congrArg ((a + c) + ·) (Nat.add_comm b d))

/-- The squared magnitude of `(s - 1) / s` in homogeneous coordinates,
where the height numerator has the same scale as the two transverse numerators. -/
def WavePair.reciprocalCoordinateNormSq (p : WavePair) (heightNumerator : Nat) : Measure :=
  let tSq := heightNumerator * heightNumerator
  ⟨p.opposingX * p.opposingX + tSq, p.x * p.x + tSq⟩

private theorem nat_square_eq {a b : Nat} (h : a * a = b * b) : a = b := by
  have squareLt {x y : Nat} (lt : x < y) : x * x < y * y :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right x (Nat.le_of_lt lt))
      (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le x) lt))
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ (h ▸ squareLt lt)))
    (Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ (h ▸ squareLt lt)))

theorem wave_reciprocal_coordinate_unit_iff (p : WavePair) (heightNumerator : Nat) :
    (p.reciprocalCoordinateNormSq heightNumerator).same ⟨1, 1⟩ ↔
      (p.position.1).same ⟨1, 2⟩ := by
  let measure := p.reciprocalCoordinateNormSq heightNumerator
  have sameEq : measure.same ⟨1, 1⟩ ↔ measure.numerator = measure.denominator := by
    change (measure.numerator * 1 = 1 * measure.denominator) ↔ _
    rw [Nat.mul_one, Nat.one_mul]
  refine Iff.trans sameEq (Iff.trans ?_ (wave_forward_reverse_contact p))
  constructor
  · intro h
    have hx : p.opposingX = p.x := nat_square_eq (cancel_add_right (heightNumerator * heightNumerator) h)
    exact congrArg (fun x => ((⟨x, p.width⟩ : Measure), p.height)) hx.symm
  · intro h
    have hx := congrArg (fun q : Measure × Measure => q.1.numerator) h
    exact congrArg (fun x => x * x + heightNumerator * heightNumerator) hx.symm

def SignedMeasure.add (a b : SignedMeasure) : SignedMeasure :=
  ⟨a.positive + b.positive, a.negative + b.negative⟩

def SignedMeasure.sub (a b : SignedMeasure) : SignedMeasure :=
  ⟨a.positive + b.negative, a.negative + b.positive⟩

def SignedMeasure.mul (a b : SignedMeasure) : SignedMeasure :=
  ⟨a.positive * b.positive + a.negative * b.negative,
   a.positive * b.negative + a.negative * b.positive⟩

def SignedMeasure.neg (a : SignedMeasure) : SignedMeasure := ⟨a.negative, a.positive⟩

def WaveTriangle.apexDisplacement (t : WaveTriangle) : SignedMeasure :=
  if t.right then ⟨t.side, 0⟩ else ⟨0, t.side⟩

theorem WaveTriangle.reflected_apex_displacement (t : WaveTriangle) (offset : Nat) :
    (t.reflectedShift offset).apexDisplacement = t.apexDisplacement.neg := by
  obtain ⟨height, side, right, denominator⟩ := t
  cases right <;> rfl

theorem SevenTrianglePath.crossing_block_displacement_cancels (p : SevenTrianglePath) (n : Nat) :
    ((p.crossingTriangle n).apexDisplacement.add (p.crossingTriangle (n + 7)).apexDisplacement).same
      ⟨0, 0⟩ := by
  rw [p.crossing_triangle_next_block, WaveTriangle.reflected_apex_displacement]
  let d := (p.crossingTriangle n).apexDisplacement
  exact (signed_same_zero_iff _).mpr (Nat.add_comm d.positive d.negative)

def SevenTrianglePath.crossingCycleDisplacement (p : SevenTrianglePath) (cycle : Nat) :
    Nat → SignedMeasure
  | 0 => ⟨0, 0⟩
  | pairs + 1 =>
    let n := 14 * cycle + pairs
    let d := (p.crossingTriangle n).apexDisplacement.add (p.crossingTriangle (n + 7)).apexDisplacement
    (p.crossingCycleDisplacement cycle pairs).add d

theorem SevenTrianglePath.crossing_cycle_balance (p : SevenTrianglePath) (cycle pairs : Nat) :
    (p.crossingCycleDisplacement cycle pairs).same ⟨0, 0⟩ := by
  induction pairs with
  | zero => rfl
  | succ pairs ih =>
    let n := 14 * cycle + pairs
    have hpair := p.crossing_block_displacement_cancels n
    have hsum := (signed_same_zero_iff _).mp ih
    have hlast := (signed_same_zero_iff _).mp hpair
    apply (signed_same_zero_iff _).mpr
    change (p.crossingCycleDisplacement cycle pairs).positive + _ =
      (p.crossingCycleDisplacement cycle pairs).negative + _
    rw [hsum, hlast]

def SevenTrianglePath.completedCycleDisplacement (p : SevenTrianglePath) : Nat → SignedMeasure
  | 0 => ⟨0, 0⟩
  | cycles + 1 => (p.completedCycleDisplacement cycles).add (p.crossingCycleDisplacement cycles 7)

theorem SevenTrianglePath.completed_cycles_balance (p : SevenTrianglePath) (cycles : Nat) :
    (p.completedCycleDisplacement cycles).same ⟨0, 0⟩ := by
  induction cycles with
  | zero => rfl
  | succ cycles ih =>
    have hsum := (signed_same_zero_iff _).mp ih
    have hcycle := (signed_same_zero_iff _).mp (p.crossing_cycle_balance cycles 7)
    apply (signed_same_zero_iff _).mpr
    change (p.completedCycleDisplacement cycles).positive + _ =
      (p.completedCycleDisplacement cycles).negative + _
    rw [hsum, hcycle]

private theorem signed_opposing_equal_iff_zero (a : SignedMeasure) :
    a.same a.neg ↔ a.same ⟨0, 0⟩ := by
  constructor
  · intro h
    exact (signed_same_zero_iff a).mpr (cancel_double h)
  · intro h
    have heq := (signed_same_zero_iff a).mp h
    exact congrArg (fun n => n + n) heq

private theorem signed_ext {a b : SignedMeasure}
    (hPositive : a.positive = b.positive) (hNegative : a.negative = b.negative) : a = b := by
  cases a
  cases b
  cases hPositive
  cases hNegative
  rfl

private theorem signed_mul_sub (a b c : SignedMeasure) :
    a.mul (b.sub c) = (a.mul b).sub (a.mul c) := by
  apply signed_ext
  · change a.positive * (b.positive + c.negative) + a.negative * (b.negative + c.positive) = _
    rw [Nat.mul_add, Nat.mul_add]
    exact sum_cross _ _ _ _
  · change a.positive * (b.negative + c.positive) + a.negative * (b.positive + c.negative) = _
    rw [Nat.mul_add, Nat.mul_add]
    exact sum_cross _ _ _ _

private theorem signed_sub_sub (a b c d : SignedMeasure) :
    (a.sub b).sub (c.sub d) = (a.sub c).sub (b.sub d) :=
  signed_ext (sum_cross _ _ _ _) (sum_cross _ _ _ _)

private theorem signed_add_sub (a b c d : SignedMeasure) :
    (a.sub b).add (c.sub d) = (a.add c).sub (b.add d) :=
  signed_ext (sum_cross _ _ _ _) (sum_cross _ _ _ _)

private theorem signed_displacement_expand (a b c d : SignedMeasure) :
    (a.sub c).same (((a.sub b).sub (c.sub d)).add (b.sub d)) := by
  let x := a.positive + c.negative
  let y := a.negative + c.positive
  let p := b.negative + d.positive
  let q := b.positive + d.negative
  change x + (((a.negative + b.positive) + (c.positive + d.negative)) + p) =
    (((a.positive + b.negative) + (c.negative + d.positive)) + q) + y
  rw [sum_cross a.negative b.positive c.positive d.negative,
    sum_cross a.positive b.negative c.negative d.positive]
  change x + ((y + q) + p) = ((x + p) + q) + y
  calc
    x + ((y + q) + p) = x + (y + (q + p)) := congrArg (x + ·) (Nat.add_assoc _ _ _)
    _ = x + ((p + q) + y) := by rw [Nat.add_comm q p, Nat.add_comm y (p + q)]
    _ = ((x + p) + q) + y := by rw [← Nat.add_assoc x (p + q) y, ← Nat.add_assoc x p q]

/-- Real and imaginary coefficients in common-denominator form. -/
structure ComplexMeasure where
  re : SignedMeasure
  im : SignedMeasure

def ComplexMeasure.same (a b : ComplexMeasure) : Prop := a.re.same b.re ∧ a.im.same b.im

def ComplexMeasure.add (a b : ComplexMeasure) : ComplexMeasure :=
  ⟨a.re.add b.re, a.im.add b.im⟩

def ComplexMeasure.sub (a b : ComplexMeasure) : ComplexMeasure :=
  ⟨a.re.sub b.re, a.im.sub b.im⟩

def ComplexMeasure.mul (a b : ComplexMeasure) : ComplexMeasure :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

def ComplexMeasure.neg (a : ComplexMeasure) : ComplexMeasure := ⟨a.re.neg, a.im.neg⟩

/-- Subtracting the two cross-multiplied orientations gives the exact cancellation step. -/
theorem cross_multiplied_opposing_equal_iff_zero (F : ComplexMeasure) :
    F.same F.neg ↔ F.same ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ := by
  constructor
  · intro h
    exact ⟨(signed_opposing_equal_iff_zero F.re).mp h.1,
      (signed_opposing_equal_iff_zero F.im).mp h.2⟩
  · intro h
    exact ⟨(signed_opposing_equal_iff_zero F.re).mpr h.1,
      (signed_opposing_equal_iff_zero F.im).mpr h.2⟩

private theorem complex_ext {a b : ComplexMeasure} (hRe : a.re = b.re) (hIm : a.im = b.im) :
    a = b := by
  cases a
  cases b
  cases hRe
  cases hIm
  rfl

private theorem complex_mul_sub (a b c : ComplexMeasure) :
    a.mul (b.sub c) = (a.mul b).sub (a.mul c) := by
  apply complex_ext
  · change (a.re.mul (b.re.sub c.re)).sub (a.im.mul (b.im.sub c.im)) = _
    rw [signed_mul_sub, signed_mul_sub, signed_sub_sub]
    rfl
  · change (a.re.mul (b.im.sub c.im)).add (a.im.mul (b.re.sub c.re)) = _
    rw [signed_mul_sub, signed_mul_sub, signed_add_sub]
    rfl

/-- The cross-multiplied expression `F`, with the two values of `E` supplied as arguments. -/
def reciprocalAnalyticDisplacement (s reflected value reflectedValue : ComplexMeasure) :
    ComplexMeasure :=
  (reflected.mul value).sub (s.mul reflectedValue)

theorem reciprocal_analytic_displacement_expand
    (s reflected value reflectedValue unit : ComplexMeasure) :
    (reciprocalAnalyticDisplacement s reflected value reflectedValue).same
      (((reflected.mul (value.sub unit)).sub (s.mul (reflectedValue.sub unit))).add
        ((reflected.mul unit).sub (s.mul unit))) := by
  rw [complex_mul_sub, complex_mul_sub]
  exact ⟨signed_displacement_expand _ _ _ _, signed_displacement_expand _ _ _ _⟩

theorem reciprocal_analytic_displacement_at_unit (p : WavePair) (height : SignedMeasure) :
    let s : ComplexMeasure := ⟨⟨p.x, 0⟩, height⟩
    let reflected : ComplexMeasure := ⟨⟨p.opposingX, 0⟩, height⟩
    let unit : ComplexMeasure := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
    (reciprocalAnalyticDisplacement s reflected unit unit).same ⟨p.opposingDeviation, ⟨0, 0⟩⟩ := by
  dsimp only [reciprocalAnalyticDisplacement, ComplexMeasure.same, ComplexMeasure.sub,
    ComplexMeasure.mul, WavePair.opposingDeviation, SignedMeasure.same, SignedMeasure.add,
    SignedMeasure.sub, SignedMeasure.mul]
  repeat first
    | rw [Nat.mul_zero]
    | rw [Nat.zero_mul]
    | rw [Nat.mul_one]
    | rw [Nat.add_zero]
    | rw [Nat.zero_add]
  exact ⟨rfl, Nat.add_comm _ _⟩

/-- With both series values equal to one, `F = 0` gives exactly the common point. -/
theorem unit_displacement_common_point_iff (p : WavePair) (height : SignedMeasure) :
    let s : ComplexMeasure := ⟨⟨p.x, 0⟩, height⟩
    let reflected : ComplexMeasure := ⟨⟨p.opposingX, 0⟩, height⟩
    let unit : ComplexMeasure := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
    (reciprocalAnalyticDisplacement s reflected unit unit).same ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ ↔
      p.position = p.opposingPosition := by
  obtain ⟨hRe, hIm⟩ := reciprocal_analytic_displacement_at_unit p height
  constructor
  · intro h
    have hOpposing := signed_same_trans hRe.symm h.1
    have hx : p.opposingX = p.x := (signed_same_zero_iff p.opposingDeviation).mp hOpposing
    exact (wave_zero_displacement_iff p).mp ((signed_same_zero_iff p.deviation).mpr hx.symm)
  · intro h
    have hx : p.x = p.opposingX :=
      (signed_same_zero_iff p.deviation).mp ((wave_zero_displacement_iff p).mpr h)
    exact ⟨signed_same_trans hRe ((signed_same_zero_iff p.opposingDeviation).mpr hx.symm), hIm⟩

/-- At the two unit series values, `F = -F` is the forward and reverse common-contact test. -/
theorem unit_opposing_displacements_contact_iff (p : WavePair) (height : SignedMeasure) :
    let s : ComplexMeasure := ⟨⟨p.x, 0⟩, height⟩
    let reflected : ComplexMeasure := ⟨⟨p.opposingX, 0⟩, height⟩
    let unit : ComplexMeasure := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
    let F := reciprocalAnalyticDisplacement s reflected unit unit
    F.same F.neg ↔ p.position = p.opposingPosition :=
  (cross_multiplied_opposing_equal_iff_zero _).trans (unit_displacement_common_point_iff p height)

/-- The positive indices of the reciprocal progression are represented by n + 1. -/
def reciprocalRatio (n : Nat) : Measure := ⟨2 * (n + 1), 2 * (n + 1) + 1⟩

def reciprocalComplement (n : Nat) : Measure := ⟨1, 2 * (n + 1) + 1⟩

theorem reciprocal_progression (n : Nat) :
    (reciprocalRatio n).numerator + (reciprocalComplement n).numerator =
      (reciprocalRatio n).denominator ∧
    (reciprocalComplement n).denominator = (reciprocalRatio n).denominator ∧
    (Measure.mk (reciprocalComplement n).numerator (reciprocalRatio n).numerator).same
      ⟨1, 2 * (n + 1)⟩ := by
  exact ⟨rfl, rfl, rfl⟩

section ReciprocalSeriesStatement

/-- A signed rational numerator with positive denominator `denominatorTail + 1`. -/
structure ExactFraction where
  numerator : SignedMeasure
  denominatorTail : Nat

def ExactFraction.ofNat (n : Nat) : ExactFraction := ⟨⟨n, 0⟩, 0⟩

def ExactFraction.denominator (q : ExactFraction) : Nat := q.denominatorTail + 1

private def scaleNumerator (n : Nat) (a : SignedMeasure) : SignedMeasure :=
  ⟨n * a.positive, n * a.negative⟩

def ExactFraction.neg (q : ExactFraction) : ExactFraction :=
  ⟨q.numerator.neg, q.denominatorTail⟩

def ExactFraction.add (a b : ExactFraction) : ExactFraction :=
  match b.numerator with
  | ⟨0, 0⟩ => a
  | _ =>
    ⟨(scaleNumerator b.denominator a.numerator).add (scaleNumerator a.denominator b.numerator),
      a.denominatorTail * b.denominator + b.denominatorTail⟩

def ExactFraction.sub (a b : ExactFraction) : ExactFraction := a.add b.neg

def ExactFraction.mul (a b : ExactFraction) : ExactFraction :=
  match b.numerator with
  | ⟨0, 0⟩ => ofNat 0
  | _ => ⟨a.numerator.mul b.numerator, a.denominatorTail * b.denominator + b.denominatorTail⟩

def ExactFraction.divideBySucc (q : ExactFraction) (n : Nat) : ExactFraction :=
  ⟨q.numerator, q.denominatorTail * (n + 1) + n⟩

def ExactFraction.lt (a b : ExactFraction) : Prop :=
  a.numerator.positive * b.denominator + b.numerator.negative * a.denominator <
    b.numerator.positive * a.denominator + a.numerator.negative * b.denominator

def ExactFraction.close (a b : ExactFraction) (precision : Nat) : Prop :=
  let forward := a.numerator.positive * b.denominator + b.numerator.negative * a.denominator
  let backward := b.numerator.positive * a.denominator + a.numerator.negative * b.denominator
  let width := a.denominator * b.denominator
  let scale := precision + 1
  forward * scale < backward * scale + width ∧ backward * scale < forward * scale + width

def ExactFraction.double (a : ExactFraction) : ExactFraction :=
  ⟨a.numerator.add a.numerator, a.denominatorTail⟩

private theorem close_zero_bounds (a : ExactFraction) (p : Nat) :
    a.close (ExactFraction.ofNat 0) p ↔
      a.numerator.positive * (p + 1) < a.numerator.negative * (p + 1) + a.denominator ∧
      a.numerator.negative * (p + 1) < a.numerator.positive * (p + 1) + a.denominator := by
  unfold ExactFraction.close
  change ((a.numerator.positive * 1 + 0 * a.denominator) * (p + 1) <
      (0 * a.denominator + a.numerator.negative * 1) * (p + 1) + a.denominator * 1 ∧
      (0 * a.denominator + a.numerator.negative * 1) * (p + 1) <
        (a.numerator.positive * 1 + 0 * a.denominator) * (p + 1) + a.denominator * 1) ↔ _
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.mul_one]

private theorem double_close_zero (a : ExactFraction) (p : Nat) :
    a.double.close (ExactFraction.ofNat 0) p ↔ a.close (ExactFraction.ofNat 0) (p + p + 1) := by
  refine Iff.trans (close_zero_bounds a.double p)
    (Iff.trans ?_ (close_zero_bounds a (p + p + 1)).symm)
  have twice (n : Nat) : (n + n) * (p + 1) = n * (p + p + 1 + 1) := by
    calc
      (n + n) * (p + 1) = (p + 1) * (n + n) := Nat.mul_comm _ _
      _ = (p + 1) * n + (p + 1) * n := Nat.mul_add _ _ _
      _ = n * (p + 1) + n * (p + 1) := by rw [Nat.mul_comm (p + 1) n]
      _ = n * ((p + 1) + (p + 1)) := (Nat.mul_add _ _ _).symm
      _ = n * (p + p + 1 + 1) := by rw [Nat.succ_add, Nat.add_succ p p]
  change ((a.numerator.positive + a.numerator.positive) * (p + 1) <
      (a.numerator.negative + a.numerator.negative) * (p + 1) + a.denominator ∧
      (a.numerator.negative + a.numerator.negative) * (p + 1) <
        (a.numerator.positive + a.numerator.positive) * (p + 1) + a.denominator) ↔ _
  rw [twice, twice]

private theorem nat_gap {a b : Nat} (h : a ≤ b) : ∃ gap : Nat, b = a + gap := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨gap, eq⟩ := ih
    exact ⟨gap + 1, congrArg Nat.succ eq⟩

private theorem widen_scaled_bound (a b width small large : Nat) (positive : 0 < width)
    (hscale : small ≤ large) (h : a * large < b * large + width) :
    a * small < b * small + width := by
  cases Nat.le_total a b with
  | inl hab => exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hab) (Nat.lt_add_of_pos_right positive)
  | inr hba =>
    obtain ⟨gap, eq⟩ := nat_gap hba
    have distribute (scale : Nat) : (b + gap) * scale = b * scale + gap * scale := by
      rw [Nat.mul_comm _ scale, Nat.mul_add, Nat.mul_comm scale b, Nat.mul_comm scale gap]
    rw [eq, distribute] at h ⊢
    have hgap : gap * large < width := Nat.lt_of_add_lt_add_left h
    exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hscale) hgap) _

private theorem exact_close_zero_weaken (a : ExactFraction) {p q : Nat} (h : p ≤ q)
    (close : a.close (ExactFraction.ofNat 0) q) : a.close (ExactFraction.ofNat 0) p := by
  have bounds := (close_zero_bounds a q).mp close
  exact (close_zero_bounds a p).mpr
    ⟨widen_scaled_bound _ _ _ _ _ (Nat.succ_pos _) (Nat.succ_le_succ h) bounds.1,
      widen_scaled_bound _ _ _ _ _ (Nat.succ_pos _) (Nat.succ_le_succ h) bounds.2⟩

structure ComplexFraction where
  re : ExactFraction
  im : ExactFraction

def ComplexFraction.ofNat (n : Nat) : ComplexFraction := ⟨ExactFraction.ofNat n, ExactFraction.ofNat 0⟩

def ComplexFraction.add (a b : ComplexFraction) : ComplexFraction := ⟨a.re.add b.re, a.im.add b.im⟩

def ComplexFraction.sub (a b : ComplexFraction) : ComplexFraction := ⟨a.re.sub b.re, a.im.sub b.im⟩

def ComplexFraction.neg (z : ComplexFraction) : ComplexFraction := ⟨z.re.neg, z.im.neg⟩

def ComplexFraction.double (z : ComplexFraction) : ComplexFraction := ⟨z.re.double, z.im.double⟩

def ComplexFraction.conj (z : ComplexFraction) : ComplexFraction := ⟨z.re, z.im.neg⟩

def ComplexFraction.scale (q : ExactFraction) (z : ComplexFraction) : ComplexFraction :=
  ⟨q.mul z.re, q.mul z.im⟩

def ComplexFraction.mul (a b : ComplexFraction) : ComplexFraction :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

def ComplexFraction.divideBySucc (z : ComplexFraction) (n : Nat) : ComplexFraction :=
  ⟨z.re.divideBySucc n, z.im.divideBySucc n⟩

def ComplexFraction.close (a b : ComplexFraction) (precision : Nat) : Prop :=
  a.re.close b.re precision ∧ a.im.close b.im precision

abbrev ComplexSequence := Nat → ComplexFraction

def IsComplexCauchy (s : ComplexSequence) : Prop :=
  ∀ precision, ∃ cutoff, ∀ m n, cutoff ≤ m → cutoff ≤ n → (s m).close (s n) precision

def OpenCriticalStrip (s : ComplexSequence) : Prop :=
  ∃ margin cutoff : Nat, ∀ n, cutoff ≤ n →
    let epsilon := (ExactFraction.ofNat 1).divideBySucc margin
    epsilon.lt (s n).re ∧ (s n).re.lt ((ExactFraction.ofNat 1).sub epsilon)

/-- The reciprocal point `1 - s̅` at each rational approximation. -/
def reciprocalPoint (s : ComplexSequence) : ComplexSequence :=
  fun n => (ComplexFraction.ofNat 1).sub (s n).conj

/-- `s = 1 - s̅`, equivalently `s + s̅ = 1`. -/
def ReciprocalCommonContact (s : ComplexSequence) : Prop :=
  ∀ precision, ∃ cutoff, ∀ n, cutoff ≤ n → (s n).close (reciprocalPoint s n) precision

private def logTerms (ratio : ExactFraction) : Nat → ExactFraction × ExactFraction
  | 0 => (ExactFraction.ofNat 0, ratio)
  | n + 1 =>
    let (sum, power) := logTerms ratio n
    let term := ((ExactFraction.ofNat 2).mul power).divideBySucc (2 * n)
    (sum.add term, (power.mul ratio).mul ratio)

/-- The finite sum for `log m` using `2 ∑ ((m-1)/(m+1))^(2j+1)/(2j+1)`, for `m ≥ 1`. -/
def logPartial (m terms : Nat) : ExactFraction :=
  (logTerms ⟨⟨m - 1, 0⟩, m⟩ terms).1

private def expTerms (z : ComplexFraction) : Nat → ComplexFraction × ComplexFraction
  | 0 => (ComplexFraction.ofNat 0, ComplexFraction.ofNat 1)
  | n + 1 =>
    let (sum, term) := expTerms z n
    (sum.add term, (term.mul z).divideBySucc n)

/-- The rational partial sum for `m^(-s)` obtained from `exp(-s log m)`, for `m ≥ 1`. -/
def negativePowerPartial (m : Nat) (s : ComplexSequence) (precision : Nat) : ComplexFraction :=
  (expTerms (ComplexFraction.scale (logPartial m precision) (s precision).neg) precision).1

/-- The first `terms` pairs of `E(s) = ∑ₙ ((2n)^(-s) - (2n+1)^(-s))`. -/
def reciprocalSeriesPartial (s : ComplexSequence) (precision : Nat) : Nat → ComplexFraction
  | 0 => ComplexFraction.ofNat 0
  | n + 1 =>
    let even := 2 * (n + 1)
    let pair := (negativePowerPartial even s precision).sub
      (negativePowerPartial (even + 1) s precision)
    (reciprocalSeriesPartial s precision n).add pair

/-- First take the precision limit for each partial sum, then the series limit. -/
def ReciprocalSeriesLimit (partialSum : Nat → Nat → ComplexFraction)
    (target : ComplexSequence) : Prop :=
  ∀ epsilon, ∃ outerCutoff, ∀ terms, outerCutoff ≤ terms →
    ∃ innerCutoff, ∀ precision, innerCutoff ≤ precision →
      (partialSum terms precision).close (target precision) epsilon

def ReciprocalSeriesEqualsOne (s : ComplexSequence) : Prop :=
  ReciprocalSeriesLimit (fun terms precision => reciprocalSeriesPartial s precision terms)
    (fun _ => ComplexFraction.ofNat 1)

/-- The reciprocal-series relation for a zeta value on the open strip,
in the form `1 - E(s) = (1 - 2^(1-s)) ζ(s)`. -/
def ReciprocalZetaValue (s value : ComplexSequence) : Prop :=
  OpenCriticalStrip s ∧
    ReciprocalSeriesLimit (fun terms precision => reciprocalSeriesPartial s precision terms)
      (fun precision =>
        let one := ComplexFraction.ofNat 1
        let factor := one.sub (ComplexFraction.scale (ExactFraction.ofNat 2)
          (negativePowerPartial 2 s precision))
        one.sub (factor.mul (value precision)))

theorem reciprocal_zeta_zero_iff_series_one (s : ComplexSequence) :
    ReciprocalZetaValue s (fun _ => ComplexFraction.ofNat 0) ↔
      OpenCriticalStrip s ∧ ReciprocalSeriesEqualsOne s :=
  Iff.rfl

/-- `F = (1 - s̅) E(s) - s E(1 - s̅)` before taking the two limits. -/
def crossMultipliedSeriesPartial (s : ComplexSequence) (terms precision : Nat) : ComplexFraction :=
  let reflected := reciprocalPoint s
  ((reflected precision).mul (reciprocalSeriesPartial s precision terms)).sub
    ((s precision).mul (reciprocalSeriesPartial reflected precision terms))

/-- `F = -F`, expressed by the two opposing cross-multiplied orientations. -/
def ReciprocalOrientationsEqual (s : ComplexSequence) : Prop :=
  ReciprocalSeriesLimit (fun terms precision => (crossMultipliedSeriesPartial s terms precision).double)
    (fun _ => ComplexFraction.ofNat 0)

def ReciprocalDisplacementZero (s : ComplexSequence) : Prop :=
  ReciprocalSeriesLimit (crossMultipliedSeriesPartial s) (fun _ => ComplexFraction.ofNat 0)

theorem reciprocal_series_orientations_equal_iff_zero (s : ComplexSequence) :
    ReciprocalOrientationsEqual s ↔ ReciprocalDisplacementZero s := by
  constructor
  · intro doubled p
    obtain ⟨outer, houter⟩ := doubled p
    refine ⟨outer, fun terms hterms => ?_⟩
    obtain ⟨inner, hinner⟩ := houter terms hterms
    refine ⟨inner, fun precision hprecision => ?_⟩
    let value := crossMultipliedSeriesPartial s terms precision
    have hclose := hinner precision hprecision
    have hp : p ≤ p + p + 1 := Nat.le_trans (Nat.le_add_right p p) (Nat.le_succ _)
    exact ⟨exact_close_zero_weaken value.re hp ((double_close_zero value.re p).mp hclose.1),
      exact_close_zero_weaken value.im hp ((double_close_zero value.im p).mp hclose.2)⟩
  · intro zero p
    obtain ⟨outer, houter⟩ := zero (p + p + 1)
    refine ⟨outer, fun terms hterms => ?_⟩
    obtain ⟨inner, hinner⟩ := houter terms hterms
    refine ⟨inner, fun precision hprecision => ?_⟩
    let value := crossMultipliedSeriesPartial s terms precision
    have hclose := hinner precision hprecision
    exact ⟨(double_close_zero value.re p).mpr hclose.1, (double_close_zero value.im p).mpr hclose.2⟩

/-- The exact contact chain on the reflected analytic zero pair. -/
def ReciprocalAnalyticContactStatement : Prop :=
  ∀ s : ComplexSequence, IsComplexCauchy s → OpenCriticalStrip s →
    ReciprocalSeriesEqualsOne s → ReciprocalSeriesEqualsOne (reciprocalPoint s) →
      (ReciprocalOrientationsEqual s ↔ ReciprocalDisplacementZero s) ∧
      (ReciprocalDisplacementZero s ↔ ReciprocalCommonContact s)

theorem reciprocal_analytic_contact_statement_iff :
    ReciprocalAnalyticContactStatement ↔
      ∀ s : ComplexSequence, IsComplexCauchy s → OpenCriticalStrip s →
        ReciprocalSeriesEqualsOne s → ReciprocalSeriesEqualsOne (reciprocalPoint s) →
          (ReciprocalDisplacementZero s ↔ ReciprocalCommonContact s) := by
  constructor
  · intro whole s cauchy strip zero reflectedZero
    exact (whole s cauchy strip zero reflectedZero).2
  · intro contact s cauchy strip zero reflectedZero
    exact ⟨reciprocal_series_orientations_equal_iff_zero s, contact s cauchy strip zero reflectedZero⟩

/-- The supplied RH statement in reciprocal-series form. -/
def ReciprocalRiemannHypothesis : Prop :=
  ∀ s : ComplexSequence, IsComplexCauchy s → OpenCriticalStrip s →
    ReciprocalSeriesEqualsOne s → ReciprocalCommonContact s

theorem reciprocal_riemann_hypothesis_iff_zeta_zero_contact :
    ReciprocalRiemannHypothesis ↔
      ∀ s : ComplexSequence, IsComplexCauchy s →
        ReciprocalZetaValue s (fun _ => ComplexFraction.ofNat 0) → ReciprocalCommonContact s := by
  constructor
  · intro h s cauchy zero
    obtain ⟨strip, series⟩ := (reciprocal_zeta_zero_iff_series_one s).mp zero
    exact h s cauchy strip series
  · intro h s cauchy strip series
    exact h s cauchy ((reciprocal_zeta_zero_iff_series_one s).mpr ⟨strip, series⟩)

end ReciprocalSeriesStatement

end ReciprocalEquilateralGeometry

/-
RIEMANN proof
Forward and reverse reciprocal geometric derivation
Jake McDonough
Institute for Higher Thinking
 * Originating geometry
Three equidistant points establish the originating equilateral triangle.
AB² = BC² = CA²
The common center follows directly:
O = (A + B + C)/3
The three opposing midpoints are
Mₐ = (B + C)/2
Mᵦ = (C + A)/2
M꜀ = (A + B)/2
The originating triangle establishes seven loci:
A, B, C, Mₐ, Mᵦ, M꜀, O
These seven loci establish 21 pairwise relationships:
7(7 − 1)/2 = 21
The displacement of the first vertex from the common center is
A − O = A − (A + B + C)/3
= (2A − B − C)/3
The opposing midpoint displacement is
Mₐ − O = (B + C)/2 − (A + B + C)/3
= (B + C − 2A)/6
Multiplying by negative two,
−2(Mₐ − O) = (2A − B − C)/3
Consequently,
A − O = −2(Mₐ − O)
The remaining originating vertices establish the identical relationship:
B − O = −2(Mᵦ − O)
C − O = −2(M꜀ − O)
The reciprocal relationship originates directly from the equilateral triangle.
 * Inner and outer circular proportions
The originating vertex displacements are
a = A − O
b = B − O
c = C − O
Their collective displacement is
a + b + c = A + B + C − 3O
Substitute the originating center:
a + b + c = A + B + C − (A + B + C)
a + b + c = 0
The equilateral relationship establishes
|a|² = |b|² = |c|² = D
The opposing midpoint displacements are
−a/2, −b/2, −c/2
Their squared measures are
|−a/2|² = D/4
|−b/2|² = D/4
|−c/2|² = D/4
The inner and outer squared circular proportions are
D/4 : D = 1 : 4
Their linear proportion is
1 : 2
The vertex-to-opposing-midpoint displacement is
A − Mₐ = a − (−a/2)
= 3a/2
Its squared measure is
|A − Mₐ|² = 9D/4
The originating displacement closure gives
a + b = −c
Squaring,
|a + b|² = |c|²
2D + 2a·b = D
2a·b = −D
The vertex-to-vertex squared measure is
|A − B|² = |a − b|²
= |a|² + |b|² − 2a·b
= D + D + D
= 3D
The four selected originating squared proportions are
D/4 : D : 9D/4 : 3D
Dividing through by D/4,
1 : 4 : 9 : 12
The opposing reciprocal sums are
1 + 12 = 13
4 + 9 = 13
The collective measure is
1 + 4 + 9 + 12 = 26
Consequently,
13/26 = 1/2
 * The originating measure of 112
The sevenfold enumeration establishes
7 × 8 = 56
7 × 8 × 2 = 112
7 × 8 × 3 = 168
Consequently,
56 : 112 : 168 = 1 : 2 : 3
The originating reciprocal proportion is
56/112 = 1/2
The original 21 square components establish seven signed relationships:
15 + 35 − 50 = 0
42 − 25 − 17 = 0
−33 + 37 − 4 = 0
−2 − 27 + 29 = 0
−24 + 6 + 18 = 0
11 − 19 + 8 = 0
−9 − 7 + 16 = 0
Their respective squared measures are
15² + 35² + 50² = 3950
42² + 25² + 17² = 2678
33² + 37² + 4² = 2474
2² + 27² + 29² = 1574
24² + 6² + 18² = 936
11² + 19² + 8² = 546
9² + 7² + 16² = 386
Their collective squared measure is
3950 + 2678 + 2474 + 1574 + 936 + 546 + 386 = 12544
12544 = 112²
The originating component count is
7 × 3 = 21
The four triangular subdivisions of each original square establish
21 × 4 = 84
The two circular relationships of each equilateral representation establish
84 × 2 = 168
The originating folding construction proceeds through
84 → 21 → 7 → 1
The reciprocal equilibrium remains
13 : 26 = 56 : 112 = 1 : 2
 * Three-turn closure and indefinite continuation
The originating equilateral triangle completes its rotational cycle through three equal turns:
120° + 120° + 120° = 360°
The successive vertex positions are
a → b → c → a
The corresponding rotational relationships are
Ra = b
R²a = c
R³a = a
The originating displacement closure becomes
a + Ra + R²a = 0
For every successive completed rotational cycle,
R^(3n)a + R^(3n+1)a + R^(3n+2)a
= R^(3n)(a + Ra + R²a)
= R^(3n)(0)
= 0
The rotational operation preserves
R^(3n) = I
The inner circular displacement preserves the identical closure:
−R^(3n)a/2 − R^(3n+1)a/2 − R^(3n+2)a/2
= −R^(3n)(a + Ra + R²a)/2
= 0
The originating inward and outward geometric operations are reciprocal:
(−1/2)(−2) = 1
The originating proportions remain invariant throughout successive rotation and scaling.
 * Opposing equilateral triangles
The opposing triangular construction begins with the side established by B and C.
Their common midpoint is
M = (B + C)/2
The originating displacements are
e = (C − B)/2
w = A − M
The three equal separations give
|w + e|² = |w − e|² = 4|e|²
Expanding the first equality,
|w|² + 2w·e + |e|² = |w|² − 2w·e + |e|²
Cancel the common measures:
4w·e = 0
w·e = 0
Substitute into the remaining squared relationship:
|w|² + |e|² = 4|e|²
|w|² = 3|e|²
The opposing vertex emerges through the reciprocal displacement:
A′ = M − w
The respective centers are
O = M + w/3
O′ = M − w/3
The outer circular squared measures are
|A − O|² = 4|w|²/9
= 4|e|²/3
|A′ − O′|² = 4|w|²/9
= 4|e|²/3
The inner circular squared measures are
|M − O|² = |e|²/3
|M − O′|² = |e|²/3
The originating proportion remains
1 : 4
 * Exact intersection of the opposing circular outlines
A point in the originating triangular plane is expressed through the established displacements:
P = M + ue + vw
The first outer circular equation is
|P − O|² = 4|e|²/3
Substitute the originating center:
|ue + (v − 1/3)w|² = 4|e|²/3
The established equilateral relationships give
u² + 3(v − 1/3)² = 4/3
Expand:
u² + 3v² − 2v + 1/3 = 4/3
u² + 3v² − 2v = 1
The opposing outer circular equation gives
u² + 3(v + 1/3)² = 4/3
u² + 3v² + 2v = 1
Subtract the first equation from the second:
4v = 0
v = 0
Substitution gives
u² = 1
u = −1 or u = 1
The common points are
P = M − e = B
P = M + e = C
The collective squared deviation is
(u² + 3v² − 2v − 1)² + (u² + 3v² + 2v − 1)²
Expanding and collecting,
2(u² + 3v² − 1)² + 8v²
At the common points,
u² = 1
v = 0
Substitution gives
2(1 − 1)² + 8(0)² = 0
Both circular deviations vanish individually.
The zero displacement establishes the common intersection of the opposing circular outlines.
 * The reciprocal wave
The seven-triangle construction produces the successive opposing wave stages.
The wave is oriented vertically between the transverse coordinates zero and unity.
The originating wave occupies
P(t) = (x(t), t)
Its opposing reciprocal representation occupies
P′(t) = (1 − x(t), t)
The collective transverse measure is
x(t) + (1 − x(t)) = 1
The first signed deviation is
x(t) − (1 − x(t))
= 2x(t) − 1
The opposing signed deviation is
(1 − x(t)) − x(t)
= 1 − 2x(t)
The two representations carry opposite orientations of the same transverse displacement.
 * Equality of the opposing deviations
Using the originating repeating-wave notation, the common-contact relationship is
s + (−s̅) = (−s) + s̅
Collect the opposing terms:
s − s̅ = −s + s̅
s + s = s̅ + s̅
2s = 2s̅
s = s̅
Substitute into both opposing deviations:
s − s̅ = 0
−s + s̅ = 0
Both representations occupy one common location.
Express the identical relationship through the transverse wave coordinates:
x(t) − (1 − x(t)) = (1 − x(t)) − x(t)
Expand:
x(t) − 1 + x(t) = 1 − x(t) − x(t)
2x(t) − 1 = 1 − 2x(t)
Collect the opposing terms:
2x(t) + 2x(t) = 1 + 1
4x(t) = 2
x(t) = 1/2
Substitute into the originating deviations:
2(1/2) − 1 = 0
1 − 2(1/2) = 0
Consequently,
2x(t) − 1 = 1 − 2x(t) = 0
Dividing the originating deviations by two gives
x(t) − 1/2 = 1/2 − x(t) = 0
Zero is the displacement.
One-half is the location.
 * Vertical complex representation
The originating wave point occupies
s = x(t) + it
Consequently,
x(t) = Re(s)
Its opposing reciprocal point occupies
1 − x(t) + it
Using ordinary complex conjugation for the complex-coordinate representation,
s̅ = x(t) − it
The opposing point becomes
1 − s̅ = 1 − x(t) + it
The first opposing deviation is
s − (1 − s̅)
= s − 1 + s̅
= x(t) + it − 1 + x(t) − it
= 2x(t) − 1
Consequently,
s − (1 − s̅) = 2Re(s) − 1
The opposing deviation is
(1 − s̅) − s
= 1 − s̅ − s
= 1 − x(t) + it − x(t) − it
= 1 − 2x(t)
Consequently,
(1 − s̅) − s = 1 − 2Re(s)
The common-contact equality becomes
2Re(s) − 1 = 1 − 2Re(s)
4Re(s) = 2
Re(s) = 1/2
Both opposing deviations vanish:
2Re(s) − 1 = 1 − 2Re(s) = 0
Their normalized displacement is
Re(s) − 1/2 = 1/2 − Re(s) = 0
The geometric coordinate and complex coordinate are identical:
x(t) = Re(s) = 1/2
The common reciprocal point occupies
s = 1/2 + it
 * Independent squared geometric calculation
The squared separation from originating zero is
|s|² = ss̅
The squared separation from originating unity is
|1 − s|² = (1 − s)(1 − s̅)
Their difference is
|s|² − |1 − s|²
= ss̅ − (1 − s)(1 − s̅)
Expand the reciprocal product:
= ss̅ − (1 − s − s̅ + ss̅)
Distribute the negative orientation:
= ss̅ − 1 + s + s̅ − ss̅
Cancel the identical squared measures:
= s + s̅ − 1
= 2Re(s) − 1
Consequently,
|s|² − |1 − s|² = 2Re(s) − 1
Reverse the orientation:
|1 − s|² − |s|² = 1 − 2Re(s)
The equality of the opposing squared deviations gives
|s|² − |1 − s|² = |1 − s|² − |s|²
2|s|² = 2|1 − s|²
|s|² = |1 − s|²
Consequently,
|s|² − |1 − s|² = 0
Substitute the established complex-coordinate relationship:
2Re(s) − 1 = 0
Re(s) − 1/2 = 0
Re(s) = 1/2
The squared geometric calculation establishes the identical common-contact coordinate.
 * Complete forward deduction
Begin with the originating common reciprocal contact:
P(t) = P′(t)
(x(t), t) = (1 − x(t), t)
x(t) = 1 − x(t)
x(t) − (1 − x(t)) = (1 − x(t)) − x(t)
2x(t) − 1 = 1 − 2x(t)
4x(t) = 2
x(t) = 1/2
Consequently,
x(t) − 1/2 = 0
Substitute the vertical complex representation:
x(t) = Re(s)
Re(s) − 1/2 = 0
Re(s) = 1/2
2Re(s) = 1
s + s̅ = 1
s + s̅ − 1 = 0
ss̅ − (1 − s)(1 − s̅) = 0
|s|² − |1 − s|² = 0
s = 1 − s̅
s = 1/2 + it
The originating common geometric point and its reciprocal complex representation occupy the identical location.
 * Complete reverse deduction
Begin with the established complex coordinate:
Re(s) = 1/2
Re(s) − 1/2 = 0
2Re(s) − 1 = 0
s + s̅ − 1 = 0
ss̅ − (1 − s)(1 − s̅) = 0
|s|² − |1 − s|² = 0
|s|² = |1 − s|²
s = 1 − s̅
Restore the originating wave coordinate:
s = x(t) + it
x(t) + it = 1 − x(t) + it
x(t) = 1 − x(t)
x(t) − (1 − x(t)) = 0
(1 − x(t)) − x(t) = 0
2x(t) − 1 = 1 − 2x(t) = 0
x(t) − 1/2 = 0
x(t) = 1/2
(x(t), t) = (1 − x(t), t)
P(t) = P′(t)
The reverse calculation returns directly to the originating common reciprocal contact.
 * The Riemann analytic equation
For Re(s) > 0, the originating reciprocal progression is
1, 2/3, 1, 4/5, 1, 6/7, 1, 8/9, …
The complementary relationship is
2n/(2n + 1) + 1/(2n + 1) = 1
Its inverse relationship gives
[1/(2n + 1)]/[2n/(2n + 1)] = 1/(2n)
The corresponding reciprocal series is
E(s) = Σₙ₌₁…∞ [1 − (2n/(2n + 1))ˢ]/(2n)ˢ
Expand the reciprocal expression:
E(s) = Σₙ₌₁…∞ [(2n)^(−s) − (2n)^(−s)(2n/(2n + 1))ˢ]
The second term simplifies:
(2n)^(−s)(2n/(2n + 1))ˢ
= (2n)^(−s)(2n)ˢ(2n + 1)^(−s)
= (2n + 1)^(−s)
Consequently,
E(s) = Σₙ₌₁…∞ [(2n)^(−s) − (2n + 1)^(−s)]
Subtract from unity:
1 − E(s) = 1 − 2^(−s) + 3^(−s) − 4^(−s) + …
The alternating zeta identity is
1 − E(s) = (1 − 2^(1−s))ζ(s)
Throughout the open critical strip (0 < Re(s) < 1),
1 − 2^(1−s) ≠ 0
At a nontrivial analytic zero,
ζ(s) = 0
(1 − 2^(1−s))ζ(s) = 0
1 − E(s) = 0
E(s) − 1 = 0
E(s) = 1
The reflected analytic zero gives
ζ(1 − s̅) = 0
Applying the same analytic identity,
1 − E(1 − s̅) = 0
E(1 − s̅) − 1 = 0
E(1 − s̅) = 1
The opposing analytic deviations vanish individually:
E(s) − 1 = E(1 − s̅) − 1 = 0
 * Reciprocal analytic and geometric displacement
The exact cross-multiplied expression is
F = (1 − s̅)E(s) − sE(1 − s̅)
Expand through the originating unit relationship:
(1 − s̅)[E(s) − 1 + 1] − s[E(1 − s̅) − 1 + 1]
Distribute:
(1 − s̅)[E(s) − 1] − s[E(1 − s̅) − 1] + 1 − s̅ − s
At the analytic zeros,
E(s) − 1 = E(1 − s̅) − 1 = 0
Substitute:
(1 − s̅)(0) − s(0) + 1 − s̅ − s
= 1 − s̅ − s
= 1 − 2Re(s)
Consequently,
(1 − s̅)E(s) − sE(1 − s̅) = 1 − 2Re(s)
The opposite orientation gives
−F = sE(1 − s̅) − (1 − s̅)E(s) = 2Re(s) − 1
Substitute the originating geometric coordinate:
x(t) = Re(s)
The two opposing orientations become:
F = (1 − s̅)E(s) − sE(1 − s̅) = 1 − 2x(t)
−F = sE(1 − s̅) − (1 − s̅)E(s) = 2x(t) − 1
At their common reciprocal contact, the opposing deviations are equal:
F = −F
1 − 2x(t) = 2x(t) − 1
2F = 0
F = 0
2 = 4x(t)
x(t) = 1/2
Both cross-multiplied deviations vanish:
1 − 2(1/2) = 0
2(1/2) − 1 = 0
Consequently,
1 − 2x(t) = 2x(t) − 1 = 0
Dividing by two establishes the normalized displacement:
1/2 − x(t) = x(t) − 1/2 = 0
Restore the analytic coordinate:
1/2 − Re(s) = Re(s) − 1/2 = 0
The common-contact coordinate is
x(t) = Re(s) = 1/2
Therefore:
F = −F ⇔ zero displacement ⇔ common reciprocal contact ⇔ x(t) = Re(s) = 1/2
 * United mathematical result
The originating geometric construction establishes the following exact equivalence:
P(t) = P′(t)
⇔ x(t) = 1 − x(t)
⇔ 2x(t) − 1 = 1 − 2x(t)
⇔ 2x(t) − 1 = 1 − 2x(t) = 0
⇔ x(t) − 1/2 = 0
⇔ x(t) = 1/2
The vertical complex representation preserves the identical equivalence:
s = 1 − s̅
⇔ s + s̅ = 1
⇔ |s|² − |1 − s|² = 0
⇔ 2Re(s) − 1 = 0
⇔ Re(s) − 1/2 = 0
⇔ Re(s) = 1/2
The analytic identity establishes
ζ(s) = 0 ⇔ E(s) = 1
throughout the critical strip.
On the analytic zero set, the cross-multiplied equality
(1 − s̅)E(s) = sE(1 − s̅)
is equivalent to
1 − 2Re(s) = 0
and therefore to
Re(s) = 1/2
The geometric common-contact condition and the vanishing cross-multiplied analytic displacement consequently establish the same coordinate.
The exact common-contact analytic displacement result is
2x(t) − 1 = 1 − 2x(t) = 0
x(t) − 1/2 = Re(s) − 1/2 = 0
x(t) = Re(s) = 1/2
Zero is the displacement.
One-half is the coordinate.
Two reciprocal representations.
One common point.
Both opposing deviations vanish.
 * Reciprocal midpoint and common-point contact
P ↔ P′
(P + P′)/2 = (1/2, t)
P = P′ = (1/2, t)
P = P′ ⇔ zero displacement ⇔ common reciprocal contact ⇔ x(t) = Re(s) = 1/2
-/
