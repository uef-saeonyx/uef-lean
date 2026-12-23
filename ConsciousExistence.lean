import Lean

set_option maxHeartbeats 0

local instance (priority := high) (n : Nat) : NeZero n.succ :=
  ⟨fun h => Nat.noConfusion h⟩

namespace UEF

structure Z where
  p : Nat
  n : Nat

def Z.eq (x y : Z) : Prop := x.p + y.n = y.p + x.n

instance (x y : Z) : Decidable (Z.eq x y) := Nat.decEq _ _

def Z.zero : Z := ⟨0, 0⟩

def Z.one : Z := ⟨1, 0⟩

def Z.ofNat (k : Nat) : Z := ⟨k, 0⟩

def Z.add (x y : Z) : Z := ⟨x.p + y.p, x.n + y.n⟩

def Z.neg (x : Z) : Z := ⟨x.n, x.p⟩

def Z.sub (x y : Z) : Z := add x (neg y)

def Z.mul (x y : Z) : Z := ⟨x.p * y.p + x.n * y.n, x.p * y.n + x.n * y.p⟩

def Z.le (x y : Z) : Prop := x.p + y.n ≤ y.p + x.n

instance (x y : Z) : Decidable (Z.le x y) := Nat.decLe _ _

def Z.lt (x y : Z) : Prop := ¬ le y x

def Z.scale (x : Z) (k : Nat) : Z := ⟨x.p * k, x.n * k⟩

def Z.abs (x : Z) : Z := if x.n ≤ x.p then x else neg x

structure Q where
  num : Z
  den : Nat

def Q.d (x : Q) : Nat := x.den + 1

def Q.eq (x y : Q) : Prop := Z.eq (Z.scale x.num y.d) (Z.scale y.num x.d)

instance (x y : Q) : Decidable (Q.eq x y) := Nat.decEq _ _

def Q.ofZ (z : Z) : Q := ⟨z, 0⟩

def Q.zero : Q := ofZ Z.zero

def Q.one : Q := ofZ Z.one

def Q.add (x y : Q) : Q := ⟨Z.add (Z.scale x.num y.d) (Z.scale y.num x.d), x.den * y.den + x.den + y.den⟩

def Q.neg (x : Q) : Q := ⟨Z.neg x.num, x.den⟩

def Q.sub (x y : Q) : Q := add x (neg y)

def Q.mul (x y : Q) : Q := ⟨Z.mul x.num y.num, x.den * y.den + x.den + y.den⟩

def Q.le (x y : Q) : Prop := Z.le (Z.scale x.num y.d) (Z.scale y.num x.d)

instance (x y : Q) : Decidable (Q.le x y) := Nat.decLe _ _

def Q.lt (x y : Q) : Prop := ¬ le y x

def Q.over (k m : Nat) : Q := ⟨Z.ofNat k, m⟩

def Q.inv (n : Nat) : Q := over 1 n

def Q.w4 (J : Nat) : Q := add (add (inv J) (inv J)) (add (inv J) (inv J))

def Q.recip (q : Q) : Q :=
  if q.num.n < q.num.p then ⟨⟨q.d, 0⟩, q.num.p - (q.num.n + 1)⟩
  else ⟨⟨0, q.d⟩, q.num.n - (q.num.p + 1)⟩

def Q.div (x y : Q) : Q := mul x (recip y)

structure Alg.CR (α : Type) where
  eq : α → α → Prop
  add : α → α → α
  mul : α → α → α
  neg : α → α
  zero : α
  one : α
  ofQ : Q → α
  eq_refl : ∀ x, eq x x
  eq_symm : ∀ {x y}, eq x y → eq y x
  eq_trans : ∀ {x y z}, eq x y → eq y z → eq x z
  add_congr : ∀ {x x' y y'}, eq x x' → eq y y' → eq (add x y) (add x' y')
  mul_congr : ∀ {x x' y y'}, eq x x' → eq y y' → eq (mul x y) (mul x' y')
  neg_congr : ∀ {x y}, eq x y → eq (neg x) (neg y)
  add_comm : ∀ x y, eq (add x y) (add y x)
  add_assoc : ∀ x y z, eq (add (add x y) z) (add x (add y z))
  add_zero : ∀ x, eq (add x zero) x
  add_neg : ∀ x, eq (add x (neg x)) zero
  mul_comm : ∀ x y, eq (mul x y) (mul y x)
  mul_assoc : ∀ x y z, eq (mul (mul x y) z) (mul x (mul y z))
  mul_one : ∀ x, eq (mul x one) x
  left_distrib : ∀ x y z, eq (mul x (add y z)) (add (mul x y) (mul x z))
  ofQ_congr : ∀ {a b}, Q.eq a b → eq (ofQ a) (ofQ b)
  ofQ_add : ∀ a b, eq (ofQ (Q.add a b)) (add (ofQ a) (ofQ b))
  ofQ_mul : ∀ a b, eq (ofQ (Q.mul a b)) (mul (ofQ a) (ofQ b))
  ofQ_neg : ∀ a, eq (ofQ (Q.neg a)) (neg (ofQ a))
  ofQ_zero : eq (ofQ Q.zero) zero
  ofQ_one : eq (ofQ Q.one) one

def Alg.get {α : Type} (R : CR α) : List α → Nat → α
  | [], _ => R.zero
  | x :: _, 0 => x
  | _ :: xs, n + 1 => get R xs n

inductive Alg.Ex where
  | v : Nat → Ex
  | c : Q → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex
  | sub : Ex → Ex → Ex

instance : Add Alg.Ex := ⟨Alg.Ex.add⟩

instance : Mul Alg.Ex := ⟨Alg.Ex.mul⟩

instance : Neg Alg.Ex := ⟨Alg.Ex.neg⟩

instance : Sub Alg.Ex := ⟨Alg.Ex.sub⟩

instance (n : Nat) : OfNat Alg.Ex n := ⟨Alg.Ex.c (Q.over n 0)⟩

abbrev Alg.e (n : Nat) : Ex := Ex.v n

abbrev Alg.k (q : Q) : Ex := Ex.c q

def Alg.ev {α : Type} (R : CR α) (ρ : List α) : Ex → α
  | .v i => get R ρ i
  | .c q => R.ofQ q
  | .add a b => R.add (ev R ρ a) (ev R ρ b)
  | .mul a b => R.mul (ev R ρ a) (ev R ρ b)
  | .neg a => R.neg (ev R ρ a)
  | .sub a b => R.add (ev R ρ a) (R.neg (ev R ρ b))

def Alg.evM {α : Type} (R : CR α) (ρ : List α) : List Nat → α
  | [] => R.one
  | i :: m => R.mul (get R ρ i) (evM R ρ m)

def Alg.evP {α : Type} (R : CR α) (ρ : List α) : List (Q × List Nat) → α
  | [] => R.zero
  | t :: p => R.add (R.mul (R.ofQ t.1) (evM R ρ t.2)) (evP R ρ p)

def Alg.mIns (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: m => if i ≤ j then i :: j :: m else j :: mIns i m

def Alg.mMul : List Nat → List Nat → List Nat
  | [], m => m
  | i :: a, m => mIns i (mMul a m)

def Alg.meq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: a, j :: b => if i = j then meq a b else false

def Alg.mlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | i :: a, j :: b => if i < j then true else if i = j then mlt a b else false

abbrev Alg.T := Q × List Nat

def Alg.pIns (t : T) : List T → List T
  | [] => [t]
  | s :: p => if meq t.2 s.2 = true then (Q.add t.1 s.1, s.2) :: p
              else if mlt t.2 s.2 = true then t :: s :: p
              else s :: pIns t p

def Alg.pAdd : List T → List T → List T
  | [], q => q
  | t :: p, q => pIns t (pAdd p q)

def Alg.pNeg : List T → List T
  | [] => []
  | t :: p => (Q.neg t.1, t.2) :: pNeg p

def Alg.pMulT (t : T) : List T → List T
  | [] => []
  | s :: q => (Q.mul t.1 s.1, mMul t.2 s.2) :: pMulT t q

def Alg.pMul : List T → List T → List T
  | [], _ => []
  | t :: p, q => pAdd (pMulT t q) (pMul p q)

def Alg.nf : Ex → List T
  | .v i => [(Q.one, [i])]
  | .c q => [(q, [])]
  | .add a b => pAdd (nf a) (nf b)
  | .mul a b => pMul (nf a) (nf b)
  | .neg a => pNeg (nf a)
  | .sub a b => pAdd (nf a) (pNeg (nf b))

def Alg.pClean : List T → List T
  | [] => []
  | t :: p => if Q.eq t.1 Q.zero then pClean p else t :: pClean p

def Alg.pEq : List T → List T → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | s :: p, t :: q => if Q.eq s.1 t.1 then (if meq s.2 t.2 = true then pEq p q else false) else false

instance (x y : Q) : Decidable (Q.lt x y) := instDecidableNot

def qi : Int → Q
  | Int.ofNat n => Q.over n 0
  | Int.negSucc n => Q.neg (Q.over (n + 1) 0)

def qf (a : Int) (b : Nat) : Q := Q.mul (qi a) (Q.inv (b - 1))

structure Pt where
  x : Q
  y : Q

abbrev Pt.eq (p q : Pt) : Prop := Q.eq p.x q.x ∧ Q.eq p.y q.y
instance (p q : Pt) : Decidable (Pt.eq p q) := instDecidableAnd

def pt (a b : Int) : Pt := ⟨qi a, qi b⟩

def d2 (p q : Pt) : Q :=
  Q.add (Q.sub (Q.mul (Q.sub q.x p.x) (Q.sub q.x p.x)) (Q.mul (Q.sub q.x p.x) (Q.sub q.y p.y)))
    (Q.mul (Q.sub q.y p.y) (Q.sub q.y p.y))

def mid (p q : Pt) : Pt := ⟨Q.mul (Q.inv 1) (Q.add p.x q.x), Q.mul (Q.inv 1) (Q.add p.y q.y)⟩

def onMed (v m : Pt) (t : Q) : Pt :=
  ⟨Q.add v.x (Q.mul t (Q.sub m.x v.x)), Q.add v.y (Q.mul t (Q.sub m.y v.y))⟩

def turn (p : Pt) : Pt := ⟨Q.neg p.y, Q.sub p.x p.y⟩

def dlt (p q r : Pt) : Q :=
  Q.sub (Q.mul (Q.sub q.x p.x) (Q.sub r.y p.y)) (Q.mul (Q.sub q.y p.y) (Q.sub r.x p.x))

def area2 (p q r : Pt) : Q := Q.mul (qf 3 16) (Q.mul (dlt p q r) (dlt p q r))

def far (b c a : Pt) : Pt := ⟨Q.sub (Q.add b.x c.x) a.x, Q.sub (Q.add b.y c.y) a.y⟩

def thru (o p : Pt) : Pt := ⟨Q.sub (Q.add o.x o.x) p.x, Q.sub (Q.add o.y o.y) p.y⟩

def pA : Pt := pt 2 0
def pB : Pt := pt 0 2
def pC : Pt := pt (-2) (-2)
def pMa : Pt := mid pB pC
def pMb : Pt := mid pC pA
def pMc : Pt := mid pA pB
def cross (a b c d : Pt) : Pt :=
  onMed a b (Q.div (Q.sub (Q.mul (Q.sub c.x a.x) (Q.sub d.y c.y)) (Q.mul (Q.sub c.y a.y) (Q.sub d.x c.x)))
    (Q.sub (Q.mul (Q.sub b.x a.x) (Q.sub d.y c.y)) (Q.mul (Q.sub b.y a.y) (Q.sub d.x c.x))))
def pO : Pt := cross pA pMa pB pMb
def pM : Pt := mid pMb pMc
def pN : Pt := mid pMc pMa
def pP : Pt := mid pMa pMb
def pD : Pt := far pB pC pA
def pE : Pt := far pC pA pB
def pF : Pt := far pA pB pC
def pG : Pt := thru pO pD
def pH : Pt := thru pO pE
def pI : Pt := thru pO pF

def loc : Nat → Pt
  | 0 => pO | 1 => pA | 2 => pB | 3 => pC | 4 => pMa | 5 => pMb | _ => pMc

def tbl : Nat → Nat → Int
  | 0, 0 => 0 | 0, 1 => 4 | 0, 2 => 4 | 0, 3 => 4 | 0, 4 => 1 | 0, 5 => 1 | 0, _ => 1
  | 1, 0 => 4 | 1, 1 => 0 | 1, 2 => 12 | 1, 3 => 12 | 1, 4 => 9 | 1, 5 => 3 | 1, _ => 3
  | 2, 0 => 4 | 2, 1 => 12 | 2, 2 => 0 | 2, 3 => 12 | 2, 4 => 3 | 2, 5 => 9 | 2, _ => 3
  | 3, 0 => 4 | 3, 1 => 12 | 3, 2 => 12 | 3, 3 => 0 | 3, 4 => 3 | 3, 5 => 3 | 3, _ => 9
  | 4, 0 => 1 | 4, 1 => 9 | 4, 2 => 3 | 4, 3 => 3 | 4, 4 => 0 | 4, 5 => 3 | 4, _ => 3
  | 5, 0 => 1 | 5, 1 => 3 | 5, 2 => 9 | 5, 3 => 3 | 5, 4 => 3 | 5, 5 => 0 | 5, _ => 3
  | _, 0 => 1 | _, 1 => 3 | _, 2 => 3 | _, 3 => 9 | _, 4 => 3 | _, 5 => 3 | _, _ => 0

def fixedBy : Nat → Pt
  | 0 => cross pB pMb pC pMc
  | 1 => far pMb pMc pMa
  | 2 => far pMc pMa pMb
  | 3 => far pMa pMb pMc
  | 4 => mid pB pC
  | 5 => mid pC pA
  | _ => mid pA pB

def k7 : Q :=
  ((List.range 7).flatMap fun i => ((List.range 7).filter fun j => decide (i < j)).map fun j =>
    Q.mul (Q.sub (d2 (loc i) (loc j)) (qi (tbl i j))) (Q.sub (d2 (loc i) (loc j)) (qi (tbl i j)))).foldr Q.add Q.zero
def xi (_ : Nat) : Q := k7

abbrev LPt := Int × Int
def lsq (p : LPt) : Int := p.1 * p.1 - p.1 * p.2 + p.2 * p.2
def ladd (p q : LPt) : LPt := (p.1 + q.1, p.2 + q.2)
def lsub (p q : LPt) : LPt := (p.1 - q.1, p.2 - q.2)
def lsc (s : Int) (p : LPt) : LPt := (s * p.1, s * p.2)
def lrot (p : LPt) : LPt := (-p.2, p.1 - p.2)
def lpt : Nat → LPt
  | 0 => (0, 0) | 1 => (2, 0) | 2 => (0, 2) | 3 => (-2, -2) | 4 => (-1, 0) | 5 => (0, -1) | _ => (1, 1)
def sgn : Nat → Int
  | 0 => 1
  | n + 1 => -sgn n
def corner (n i : Nat) : LPt := lsc (sgn n) (lpt i)
def seven (n i : Nat) : LPt := lsc (2 * sgn n) (lpt i)
def lfix (n i : Nat) : LPt :=
  match i with
  | 0 => (0, 0)
  | 1 => lsub (ladd (seven n 5) (seven n 6)) (seven n 4)
  | 2 => lsub (ladd (seven n 6) (seven n 4)) (seven n 5)
  | 3 => lsub (ladd (seven n 4) (seven n 5)) (seven n 6)
  | 4 => ladd (corner n 2) (corner n 3)
  | 5 => ladd (corner n 3) (corner n 1)
  | _ => ladd (corner n 1) (corner n 2)
def k7At (n : Nat) : Int :=
  ((List.range 7).flatMap fun i => ((List.range 7).filter fun j => decide (i < j)).map fun j =>
    (lsq (lsub (seven n i) (seven n j)) - 4 * tbl i j) * (lsq (lsub (seven n i) (seven n j)) - 4 * tbl i j)).foldr (· + ·) 0
def xiAt (n _ : Nat) : Int := k7At n

structure Ph where
  a : Q
  b : Q
abbrev Ph.eq (x y : Ph) : Prop := Q.eq x.a y.a ∧ Q.eq x.b y.b
instance (x y : Ph) : Decidable (Ph.eq x y) := instDecidableAnd
def Ph.add (x y : Ph) : Ph := ⟨Q.add x.a y.a, Q.add x.b y.b⟩
def Ph.sub (x y : Ph) : Ph := ⟨Q.sub x.a y.a, Q.sub x.b y.b⟩
def Ph.mul (x y : Ph) : Ph :=
  ⟨Q.add (Q.mul x.a y.a) (Q.mul x.b y.b), Q.add (Q.add (Q.mul x.a y.b) (Q.mul x.b y.a)) (Q.mul x.b y.b)⟩
def Ph.one : Ph := ⟨Q.one, Q.zero⟩
def Ph.zero : Ph := ⟨Q.zero, Q.zero⟩
def phi : Ph := ⟨Q.zero, Q.one⟩
def phiInv : Ph := Ph.sub phi Ph.one

def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def pscale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: pscale c p
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)
def pmon (k : Nat) : List Int := (List.replicate k 0) ++ [1]
def ptrim (p : List Int) : List Int := (p.reverse.dropWhile (· == 0)).reverse
def pev (p : List Int) (x : Int) : Int := p.foldr (fun a acc => a + x * acc) 0
def onePlus (k : Nat) : List Int := padd [1] (pmon k)
def bigF : List Int := pmul (pmul (onePlus 1) (onePlus 4)) (pmul (onePlus 9) (onePlus 12))
def cyc2 : List Int := [1, 1]
def cyc8 : List Int := [1, 0, 0, 0, 1]
def cyc6 : List Int := [1, -1, 1]
def cyc18 : List Int := [1, 0, 0, -1, 0, 0, 1]
def cyc24 : List Int := [1, 0, 0, 0, -1, 0, 0, 0, 1]
def pdivStep (b : List Int) : Nat → List Int → List Int → List Int × List Int
  | 0, q, r => (q, r)
  | k + 1, q, r =>
    let r' := ptrim r
    if r'.length < b.length then (q, r')
    else
      let c := r'.getLastD 0
      let sh := r'.length - b.length
      pdivStep b k (padd q (pscale c (pmon sh))) (padd r' (pscale (-c) (pmul (pmon sh) b)))
def pdiv (a b : List Int) : List Int × List Int := pdivStep b (a.length + 1) [] a
def x72 : List Int := padd (pmon 72) [-1]


def propB (xs : List Q) (ns : List Int) : Bool :=
  (List.range xs.length).all fun i => (List.range xs.length).all fun j =>
    decide (Q.eq (Q.mul (xs.getD i Q.zero) (qi (ns.getD j 0))) (Q.mul (xs.getD j Q.zero) (qi (ns.getD i 0))))

def evQ (ρ : List Q) : Alg.Ex → Q
  | .v i => ρ.getD i Q.zero
  | .c q => q
  | .add a b => Q.add (evQ ρ a) (evQ ρ b)
  | .mul a b => Q.mul (evQ ρ a) (evQ ρ b)
  | .neg a => Q.neg (evQ ρ a)
  | .sub a b => Q.sub (evQ ρ a) (evQ ρ b)

def dot (p q : Pt) : Q :=
  Q.add (Q.sub (Q.mul p.x q.x) (Q.mul (Q.inv 1) (Q.add (Q.mul p.x q.y) (Q.mul p.y q.x)))) (Q.mul p.y q.y)
def psub (p q : Pt) : Pt := ⟨Q.sub p.x q.x, Q.sub p.y q.y⟩
def pscl (c : Q) (p : Pt) : Pt := ⟨Q.mul c p.x, Q.mul c p.y⟩
def padd3 (p q r : Pt) : Pt := ⟨Q.add (Q.add p.x q.x) r.x, Q.add (Q.add p.y q.y) r.y⟩
def cen (p q r : Pt) : Pt := pscl (qf 1 3) (padd3 p q r)

def dd (i j : Nat) : Int := lsq (lsub (lpt i) (lpt j))
def pairs : List (Nat × Nat) :=
  (List.range 7).flatMap fun i => ((List.range 7).filter fun j => decide (i < j)).map fun j => (i, j)
def dl : List Int := pairs.map fun p => dd p.1 p.2
def isum : List Int → Int
  | [] => 0
  | a :: l => a + isum l
def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow x n * x
def qpow (x : Q) : Nat → Q
  | 0 => Q.one
  | n + 1 => Q.mul (qpow x n) x
def qsum : List Q → Q
  | [] => Q.zero
  | a :: l => Q.add a (qsum l)

def Dg (k : Nat) : Q := qsum (dl.map fun v => qpow (qi v) k)
def Dk (k : Nat) : Q :=
  Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (qpow (qi 1) k)) (Q.mul (qi 9) (qpow (qi 3) k)))
    (Q.mul (qi 3) (qpow (qi 4) k))) (Q.mul (qi 3) (qpow (qi 9) k))) (Q.mul (qi 3) (qpow (qi 12) k))
def distPoly : List Int := dl.foldr (fun v acc => padd (pmon v.toNat) acc) []
def pderA : Int → List Int → List Int
  | _, [] => []
  | k, a :: p => (k * a) :: pderA (k + 1) p
def pder (p : List Int) : List Int := (pderA 0 p).tail
def gPoly : List Int := pmul (pmul (pmul (pmul [-1, 1] [-3, 1]) [-4, 1]) [-9, 1]) [-12, 1]
def dlist : List Int := (List.range 10).map fun k => isum (dl.map fun v => ipow v k)
def ptake (n : Nat) (p : List Int) : List Int := (p ++ List.replicate n 0).take n

def rad : List Int := (List.range 7).map fun i => dd 0 i
def Qg (k : Nat) : Q := qsum (rad.map fun v => qpow (qi v) k)
def Qk (k : Nat) : Q := Q.mul (qi 3) (Q.add (qpow (qi 1) k) (qpow (qi 4) k))
def qlist : List Int := (List.range 7).map fun k => isum (rad.map fun v => ipow v k)
def Ck (k : Nat) : Q :=
  Q.add (Q.add (Q.add (Q.add (Q.mul (qi 6) (qpow (qi 1) k)) (Q.mul (qi 9) (qpow (qi 3) k)))
    (Q.mul (qi 6) (qpow (qi 4) k))) (Q.mul (qi 3) (qpow (qi 9) k))) (Q.mul (qi 3) (qpow (qi 12) k))

def triples : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun i => (List.range 7).flatMap fun j =>
    ((List.range 7).filter fun k => decide (i < j) && decide (j < k)).map fun k => (i, j, k)
def dltI (t : Nat × Nat × Nat) : Int :=
  ((lpt t.2.1).1 - (lpt t.1).1) * ((lpt t.2.2).2 - (lpt t.1).2) -
    ((lpt t.2.1).2 - (lpt t.1).2) * ((lpt t.2.2).1 - (lpt t.1).1)
def collinear : List (Nat × Nat × Nat) := triples.filter fun t => dltI t == 0
def trues : List (Nat × Nat × Nat) := triples.filter fun t => dltI t != 0
def iins (a : Int) : List Int → List Int
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: iins a l
def isort : List Int → List Int
  | [] => []
  | a :: l => iins a (isort l)
def sides (t : Nat × Nat × Nat) : List Int := isort [dd t.2.1 t.2.2, dd t.2.2 t.1, dd t.1 t.2.1]
def heron (a b c : Int) : Int := 2 * (a * b + b * c + c * a) - a * a - b * b - c * c
def heronQ (a b c : Q) : Q :=
  Q.sub (Q.sub (Q.sub (Q.mul (qi 2) (Q.add (Q.add (Q.mul a b) (Q.mul b c)) (Q.mul c a)))
    (Q.mul a a)) (Q.mul b b)) (Q.mul c c)
def ofClass (s : List Int) : List (Nat × Nat × Nat) := trues.filter fun t => sides t == s

def perms : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 3, 5, 4, 6], [0, 3, 2, 1, 6, 5, 4], [0, 1, 3, 2, 4, 6, 5],
   [0, 2, 3, 1, 5, 6, 4], [0, 3, 1, 2, 6, 4, 5]]
def ap (s : List Nat) (i : Nat) : Nat := s.getD i 0
def kind (i : Nat) : Nat := if i == 0 then 0 else if i ≤ 3 then 1 else 2
def otype (i j : Nat) : Nat :=
  match kind i, kind j with
  | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 0, _ => 3 | _, 0 => 4
  | 1, 1 => if i == j then 5 else 6
  | 2, 2 => if i == j then 7 else 8
  | 1, _ => if j == i + 3 then 9 else 10
  | _, _ => if i == j + 3 then 11 else 12
def pos49 : List (Nat × Nat) := (List.range 7).flatMap fun i => (List.range 7).map fun j => (i, j)

abbrev Mat := List (List Int)
def mget (m : Mat) (i j : Nat) : Int := (m.getD i []).getD j 0
def mk7 (f : Nat → Nat → Int) : Mat := (List.range 7).map fun i => (List.range 7).map fun j => f i j
def mmul (a b : Mat) : Mat := mk7 fun i j => isum ((List.range 7).map fun k => mget a i k * mget b k j)
def idM : Mat := mk7 fun i j => if i == j then 1 else 0
def mpow (a : Mat) : Nat → Mat
  | 0 => idM
  | n + 1 => mmul (mpow a n) a
def mtr (a : Mat) : Int := isum ((List.range 7).map fun i => mget a i i)
def bmat (t : Nat) : Mat := mk7 fun i j => if otype i j == t then 1 else 0
def amat (v : Int) : Mat := mk7 fun i j => if tbl i j == v then 1 else 0
def msub (a b : Mat) : Mat := mk7 fun i j => mget a i j - mget b i j
def madd (a b : Mat) : Mat := mk7 fun i j => mget a i j + mget b i j
def msc (c : Int) (a : Mat) : Mat := mk7 fun i j => c * mget a i j
def wmat : Mat := mk7 fun i j => tbl i j
def kdiag : List Int := (List.range 7).map fun i => isum ((List.range 7).map fun j => tbl i j)
def lmat : Mat := mk7 fun i j => (if i == j then kdiag.getD i 0 else 0) - tbl i j
def invariant (m : Mat) : Bool :=
  perms.all fun s => pos49.all fun p => mget m (ap s p.1) (ap s p.2) == mget m p.1 p.2
def mtrans (m : Mat) : Mat := mk7 fun i j => mget m j i

abbrev PMat := List (List (List Int))
def pneg (p : List Int) : List Int := pscale (-1) p
def dropAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: l => l
  | n + 1, a :: l => a :: dropAt n l
def bcnt (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bcnt m k + (m >>> k) % 2
def dpStep (n : Nat) (M : PMat) (T : List (List Int)) (mask : Nat) : List Int :=
  if mask == 2 ^ n - 1 then [1] else
  ((List.range n).filter fun j => (mask >>> j) % 2 == 0).foldr (fun j acc =>
     padd (pscale (if ((List.range n).filter fun c => decide (j < c) && (mask >>> c) % 2 == 1).length % 2 == 0 then 1 else -1)
       (pmul ((M.getD (bcnt mask n) []).getD j []) (T.getD (mask + 2 ^ j) []))) acc) []
def dpTab (n : Nat) (M : PMat) : Nat → List (List Int)
  | 0 => (List.range (2 ^ n)).map fun _ => []
  | t + 1 => let T := dpTab n M t; (List.range (2 ^ n)).map fun mask => dpStep n M T mask
def detP (n : Nat) (M : PMat) : List Int := (dpTab n M (n + 1)).getD 0 []
def charP (m : Mat) : List Int :=
  ptrim (detP 7 ((List.range 7).map fun i => (List.range 7).map fun j =>
    if i == j then [-(mget m i j), 1] else [-(mget m i j)]))
def detI (n : Nat) (m : Mat) : Int := pev (detP n (m.map fun r => r.map fun a => [a])) 0
def minor0 (m : Mat) : Mat := (m.drop 1).map fun r => r.drop 1
def deg1 (v : Int) : List (Nat × Nat) := pairs.filter fun p => dd p.1 p.2 == v
def adjAll : Mat := mk7 fun i j => if i == j then 0 else 1

def qform (f : Nat → Q) : Q :=
  qsum (pairs.map fun p => Q.mul (qi (dd p.1 p.2)) (Q.mul (Q.sub (f p.1) (f p.2)) (Q.sub (f p.1) (f p.2))))

def fano : List (List Nat) := [[1, 2, 3], [1, 4, 5], [1, 6, 7], [2, 4, 6], [2, 5, 7], [3, 4, 7], [3, 5, 6]]
def fanoB : Mat := mk7 fun i j => if (fano.getD j []).contains (i + 1) then 1 else 0
def nxorF : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, a, b => (if a % 2 == b % 2 then 0 else 1) + 2 * nxorF f (a / 2) (b / 2)
def nxor (a b : Nat) : Nat := nxorF 4 a b
def xorTriples : List (List Nat) :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b =>
    if 0 < a && a < b && b < nxor a b then [[a, b, nxor a b]] else []

def seed : List Int := [dd 1 2, dd 0 1, dd 0 4, dd 1 4]
def subs : List Int → List (List Int)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)
def subSums : List Int := ((subs seed).filter fun s => s != []).map isum
def allSums : List Int := (subs seed).map isum
def idedup : List Int → List Int
  | [] => []
  | a :: l => if l.contains a then idedup l else a :: idedup l
def qsame (r s : Nat × Nat) : Bool := r.1 * s.2 == r.2 * s.1
def pdedupQ : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | a :: l => if l.any (qsame a) then pdedupQ l else a :: pdedupQ l
def ratiosOf (l : List Nat) : List (Nat × Nat) := pdedupQ (l.flatMap fun a => l.map fun b => (a, b))
def hasRatio (l : List (Nat × Nat)) (r : Nat × Nat) : Bool := l.any (qsame r)
def nineInts : List Nat := [1, 3, 4, 5, 8, 9, 11, 12, 13]
def subNat : List Nat := (isort (idedup subSums)).map Int.toNat
def seedPoly : List Int := seed.foldr (fun s acc => pmul [-s, 1] acc) [1]
def qseed (x : Q) : Q :=
  Q.mul (Q.mul (Q.mul (Q.sub x (qi 1)) (Q.sub x (qi 4))) (Q.sub x (qi 9))) (Q.sub x (qi 12))
def gapsOf (l : List Int) : List Int :=
  (List.range l.length).flatMap fun i => ((List.range l.length).filter fun j => decide (i < j)).map fun j =>
    let d := l.getD i 0 - l.getD j 0
    if d < 0 then -d else d
def iprod : List Int → Int
  | [] => 1
  | a :: l => a * iprod l
def delta (f : Int → Int) : Int := f 12 - f 4 + f 1 - f 9
def deltaQ (f : Q → Q) : Q := Q.add (Q.sub (Q.sub (f (qi 12)) (f (qi 4))) (f (qi 9))) (f (qi 1))
def cubicQ (a b c d x : Q) : Q := Q.add (Q.add (Q.add a (Q.mul b x)) (Q.mul c (Q.mul x x))) (Q.mul d (Q.mul x (Q.mul x x)))
def balF (a b q : Q) (h : Q → Q) (x : Q) : Q :=
  Q.add (Q.add (Q.add a (Q.mul b x)) (Q.mul q (Q.sub (Q.mul (qi 2) (Q.mul x (Q.mul x x))) (Q.mul (qi 39) (Q.mul x x)))))
    (Q.mul (qseed x) (h x))
def defects : List Int := (List.range 9).map fun k => delta fun v => ipow v k
def plist : List Int := (List.range 9).map fun n => isum (seed.map fun s => ipow s n)
def pq (n : Nat) : Q := Q.add (Q.add (Q.add (qpow (qi 1) n) (qpow (qi 4) n)) (qpow (qi 9) n)) (qpow (qi 12) n)
def dq (n : Nat) : Q := Q.add (Q.sub (Q.sub (qpow (qi 12) n) (qpow (qi 4) n)) (qpow (qi 9) n)) (qpow (qi 1) n)
def five : List Int := [1, 3, 4, 9, 12]

def qfib : Nat → Q
  | 0 => Q.zero
  | 1 => Q.one
  | n + 2 => Q.add (qfib n) (qfib (n + 1))
def phpow : Nat → Ph
  | 0 => Ph.one
  | n + 1 => Ph.mul (phpow n) phi

def masterS : List Int := [12, 4, 1, 9, 16, 13, 21, 5, 13, 10, 17, 25, 22, 14, 26]
def pairs15 : List (Int × Int) :=
  (List.range 15).flatMap fun i => ((List.range 15).filter fun j => decide (i < j)).map fun j =>
    (masterS.getD i 0, masterS.getD j 0)
def iabs (a : Int) : Int := if a < 0 then -a else a
def absDiffs : List Int := pairs15.map fun p => iabs (p.1 - p.2)
def diffSet : List Int := isort (idedup (absDiffs.filter fun d => d != 0))
def prodSet : List Int := isort (idedup (pairs15.map fun p => p.1 * p.2))
def gStar : List Nat := (isort (idedup (masterS ++ diffSet ++ prodSet))).map Int.toNat
def nprod : List Nat → Nat
  | [] => 1
  | a :: l => a * nprod l
def subQuots : List (Nat × Nat) := ratiosOf subNat
def fanoPairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun a => ((List.range 8).filter fun b => decide (0 < a) && decide (a < b)).map fun b => (a, b)
def bbt : Mat := mmul fanoB (mtrans fanoB)

def bitOn (m c : Nat) : Bool := (m >>> c) % 2 == 1
def addBits : List Nat → Nat
  | [] => 0
  | c :: l => let m := addBits l; if bitOn m c then m else m + (1 <<< c)
def gMask : Nat := addBits gStar
def inG (v : Nat) : Bool := bitOn gMask v
def firstRep (a b : Nat) : Bool :=
  gStar.all fun a' => !(decide (a' < a) && (a' * b) % a == 0 && inG (a' * b / a))
def multOf (a b : Nat) : Nat :=
  (gStar.filter fun a' => (a' * b) % a == 0 && inG (a' * b / a)).length
def nsum : List Nat → Nat
  | [] => 0
  | a :: l => a + nsum l
def rowCount (P : Nat → Nat → Bool) : Nat :=
  nsum (gStar.map fun a => (gStar.filter fun b => P a b).length)
def qClasses : Nat := rowCount firstRep
def multCount (m : Nat) : Nat := rowCount fun a b => firstRep a b && multOf a b == m
def rowProd (f : Nat → Nat → Nat) : Nat :=
  nprod (gStar.map fun a => nprod ((gStar.filter fun b => firstRep a b).map fun b => f a b))
def allProd (f : Nat → Nat → Nat) : Nat := nprod (gStar.map fun a => nprod (gStar.map fun b => f a b))

def tallyInsC (m n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(m, n)]
  | (k, c) :: l => if k == m then (k, c + n) :: l else (k, c) :: tallyInsC m n l
def tallyAdd : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], t => t
  | (k, c) :: l, t => tallyAdd l (tallyInsC k c t)
def rowTally (a : Nat) : List (Nat × Nat) :=
  ((gStar.filter fun b => firstRep a b).map fun b => multOf a b).foldr (fun m t => tallyInsC m 1 t) []
def tally : List (Nat × Nat) := (gStar.map rowTally).foldr tallyAdd []
def tins (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: l => if x.1 ≤ y.1 then x :: y :: l else y :: tins x l
def tsort : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: l => tins x (tsort l)

def sR2 : Q := d2 pO pA
def sr2 : Q := d2 pO pMa
def sa2 : Q := d2 pA pB
def sm2 : Q := d2 pA pMa
structure Ex2 where
  a : Q
  b : Q
abbrev Ex2.eq (x y : Ex2) : Prop := Q.eq x.a y.a ∧ Q.eq x.b y.b
instance (x y : Ex2) : Decidable (Ex2.eq x y) := instDecidableAnd
def emul (d : Q) (x y : Ex2) : Ex2 :=
  ⟨Q.add (Q.mul x.a y.a) (Q.mul d (Q.mul x.b y.b)), Q.add (Q.mul x.a y.b) (Q.mul x.b y.a)⟩
def eadd (x y : Ex2) : Ex2 := ⟨Q.add x.a y.a, Q.add x.b y.b⟩
def epow (d : Q) (x : Ex2) : Nat → Ex2
  | 0 => ⟨Q.one, Q.zero⟩
  | n + 1 => emul d (epow d x n) x
def pell : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n
def nfib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => nfib n + nfib (n + 1)
def sigmaN (n : Nat) : Nat := nsum ((List.range (n + 1)).filter fun d => decide (0 < d) && n % d == 0)
def triTotal : Q :=
  qsum (trues.map fun t => Q.mul (qf 1 16) (qi (heron ((sides t).getD 0 0) ((sides t).getD 1 0) ((sides t).getD 2 0))))
def phc (q : Q) : Ph := ⟨q, Q.zero⟩
def angCos2 (v p q : Pt) : Q :=
  Q.div (Q.mul (dot (psub p v) (psub q v)) (dot (psub p v) (psub q v))) (Q.mul (d2 v p) (d2 v q))

def lin (a b c d : Q) (p : Pt) : Pt := ⟨Q.add (Q.mul a p.x) (Q.mul b p.y), Q.add (Q.mul c p.x) (Q.mul d p.y)⟩
def ptNeg (p : Pt) : Pt := ⟨Q.neg p.x, Q.neg p.y⟩
def ptAdd (p q : Pt) : Pt := ⟨Q.add p.x q.x, Q.add p.y q.y⟩
def imgOf (f : Pt → Pt) (i : Nat) : List Nat := (List.range 7).filter fun j => decide (Pt.eq (f (loc i)) (loc j))
def graphOf (f : Pt → Pt) : List (Nat × Nat) :=
  (List.range 7).flatMap fun i => (imgOf f i).map fun j => (i, j)
def relComp (R S : List (Nat × Nat)) : List (Nat × Nat) :=
  pos49.filter fun p => (List.range 7).any fun b => R.contains (p.1, b) && S.contains (b, p.2)
def graphMat (f : Pt → Pt) : Mat := mk7 fun i j => if (imgOf f i).contains j then 1 else 0
def turnMat : Mat := graphMat turn
def var3 (a b c : Q) : Q :=
  let m := Q.mul (qf 1 3) (Q.add (Q.add a b) c)
  Q.mul (qf 1 3) (Q.add (Q.add (Q.mul (Q.sub a m) (Q.sub a m)) (Q.mul (Q.sub b m) (Q.sub b m))) (Q.mul (Q.sub c m) (Q.sub c m)))
def symOf (a b c d : Q) : Prop := ∀ p q : Pt, Q.eq (dot p (lin a b c d q)) (dot (lin a b c d p) q)

def encS : List (Nat × Nat × Nat × Int) :=
  (graphOf turn).map (fun e => (1, e.1, e.2, 0)) ++ pos49.map (fun p => (2, p.1, p.2, tbl p.1 p.2)) ++ [(3, 0, 0, 0)]
def decTurn (T : List (Nat × Nat × Nat × Int)) : List (Nat × Nat) :=
  (T.filter fun t => t.1 == 1).map fun t => (t.2.1, t.2.2.1)
def decTable (T : List (Nat × Nat × Nat × Int)) : Mat :=
  mk7 fun i j => ((T.filter fun t => t.1 == 2 && t.2.1 == i && t.2.2.1 == j).map fun t => t.2.2.2).headD 0
def decConst (T : List (Nat × Nat × Nat × Int)) : List Nat := (T.filter fun t => t.1 == 3).map fun t => t.2.1
def relW : List (Nat × Nat × Int) := pos49.map fun p => (p.1, p.2, tbl p.1 p.2)
def readW (R : List (Nat × Nat × Int)) : Mat :=
  mk7 fun i j => ((R.filter fun t => t.1 == i && t.2.1 == j).map fun t => t.2.2).headD 0
def symRel (R : List (Nat × Nat)) : List (Nat × Nat) := R ++ R.map fun p => (p.2, p.1)

def rep (k : Nat) (p : Pt) : Pt := Nat.repeat turn k p
def chr3 (r : Nat) : Pt := padd3 (rep 0 pA) (rep (r % 3) pA) (rep ((2 * r) % 3) pA)
def ptSum : List Pt → Pt
  | [] => pt 0 0
  | p :: l => ptAdd p (ptSum l)
def t4pts : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b => (List.range 3).flatMap fun c =>
    (List.range 3).map fun d => (a, b, c, d)
def dot4 (n y : Nat × Nat × Nat × Nat) : Nat := n.1 * y.1 + n.2.1 * y.2.1 + n.2.2.1 * y.2.2.1 + n.2.2.2 * y.2.2.2
def chr4 (n : Nat × Nat × Nat × Nat) : Pt := ptSum (t4pts.map fun y => rep (dot4 n y % 3) pA)
def isZero4 (n : Nat × Nat × Nat × Nat) : Bool := n.1 == 0 && n.2.1 == 0 && n.2.2.1 == 0 && n.2.2.2 == 0
def hodgeP2 : List (List Int) := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
def hpq (p q : Nat) : Int := (hodgeP2.getD p []).getD q 0
def bettiP2 (k : Nat) : Int := isum ((List.range 3).flatMap fun p => ((List.range 3).filter fun q => p + q == k).map fun q => hpq p q)
def blen : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n + 1 => 1 + blen f ((n + 1) >>> 1)
abbrev BM := List (List Bool)
def toBM (R : List (Nat × Nat)) : BM := (List.range 7).map fun i => (List.range 7).map fun j => R.contains (i, j)
def bget (A : BM) (i j : Nat) : Bool := (A.getD i []).getD j false
def compBM (A B : BM) : BM := (List.range 7).map fun i => (List.range 7).map fun j => (List.range 7).any fun k => bget A i k && bget B k j
def orBM (A B : BM) : BM := (A.zip B).map fun r => (r.1.zip r.2).map fun ab => ab.1 || ab.2
def cnStep (C R : BM) : BM := orBM C (compBM C R)
def cnM : Nat → BM → BM
  | 0, R => R
  | f + 1, R => cnStep (cnM f R) R
def cn (R : List (Nat × Nat)) : List (Nat × Nat) := pos49.filter fun p => bget (cnM 7 (toBM R)) p.1 p.2
def msr (m : Nat) : Nat := ((List.range 7).filter fun i => bitOn m i).length
def msrC (m : Nat) : Nat := ((List.range 7).filter fun i => !bitOn m i).length
def agree3 (a b c : Nat) : Nat :=
  ((List.range 3).flatMap fun i => (List.range 3).map fun j => (i, j)).countP fun ij => [a, b, c].getD ij.1 0 == [a, b, c].getD ij.2 0

def keepsTbl (s : List Nat) : Bool := pos49.all fun p => tbl (ap s p.1) (ap s p.2) == tbl p.1 p.2
def lrotN : Nat → LPt → LPt
  | 0, p => p
  | k + 1, p => lrot (lrotN k p)
def lf (a b : Q) (p : Pt) : Q := Q.add (Q.mul a p.x) (Q.mul b p.y)
def pairDev (p : Nat × Nat) : Q := Q.mul (Q.sub (d2 (loc p.1) (loc p.2)) (qi (tbl p.1 p.2))) (Q.sub (d2 (loc p.1) (loc p.2)) (qi (tbl p.1 p.2)))
def pairs21 : List (Nat × Nat) := pos49.filter fun p => decide (p.1 < p.2)
def relPow (R : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => graphOf fun p => p
  | k + 1 => relComp (relPow R k) R
def kern (i j : Nat) : Q := qf (((List.range 3).filter fun k => decide (Pt.eq (rep k (loc i)) (loc j))).length) 3
def tperm : List Nat := [0, 2, 3, 1, 5, 6, 4]
def tperm2 : List Nat := [0, 3, 1, 2, 6, 4, 5]
def idxOf (p : Pt) : Nat := ((List.range 7).filter fun j => decide (Pt.eq (loc j) p)).headD 7
def deriv (e : List Nat) : List Nat := e ++ [ap tperm (e.reverse.headD 0)]
def outdeg (R : List (Nat × Nat)) (i : Nat) : Nat := (R.filter fun e => e.1 == i).length
def functional (R : List (Nat × Nat)) : Bool := R.all fun e => R.all fun e' => e.1 != e'.1 || e.2 == e'.2
def injOn (f : Nat → Nat) (S : List Nat) : Bool := S.all fun a => S.all fun b => a == b || f a != f b
def topo3 : List (List Bool) :=
  [[false, false, false], [true, false, false], [false, true, false], [false, false, true],
   [true, true, false], [true, false, true], [false, true, true], [true, true, true]]
def bor (u v : List Bool) : List Bool := (u.zip v).map fun ab => ab.1 || ab.2
def band (u v : List Bool) : List Bool := (u.zip v).map fun ab => ab.1 && ab.2
def relPres (h : List Nat) (R : List (Nat × Nat)) : Bool :=
  pos49.all fun p => R.contains p == R.contains (ap h p.1, ap h p.2)
def frames7 : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b => (List.range 7).map fun c => (a + 1, b + 1, c + 1)
def onLine (a b c : Nat) : Bool := fano.any fun l => l.contains a && l.contains b && l.contains c
def fanoFrame (t : Nat × Nat × Nat) : Bool := t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2 && !onLine t.1 t.2.1 t.2.2

def FAM : List (List (Nat × Nat)) :=
  [graphOf turn, graphOf (fun p => turn (turn p)), symRel (deg1 12), symRel (deg1 3), symRel (deg1 9), symRel (deg1 4), symRel (deg1 1)]
def mutualB (R S : List (Nat × Nat)) : Bool := S.all (cn R).contains && R.all (cn S).contains
def tauV (e : Nat × Nat) : Nat × Nat := (e.1 + 3, e.2 + 3)
def sigM (e : Nat × Nat) : Nat × Nat := (e.1 - 3, e.2 - 3)
def GV : List (Nat × Nat) := (graphOf turn).filter fun e => kind e.1 == 1
def GM : List (Nat × Nat) := (graphOf turn).filter fun e => kind e.1 == 2
def pairsV : List (Nat × Nat) := pos49.filter fun p => kind p.1 == 1 && kind p.2 == 1
def sameSet (R S : List (Nat × Nat)) : Bool := R.all S.contains && S.all R.contains
def mapRel (h : List Nat) (R : List (Nat × Nat)) : List (Nat × Nat) := R.map fun e => (ap h e.1, ap h e.2)
def depE : List (Nat × Nat) := [(1, 4), (2, 4), (2, 5), (3, 5), (3, 6), (1, 6), (2, 5), (4, 0), (5, 0), (6, 0), (1, 0), (2, 0), (3, 0)]
def rank (i : Nat) : Nat := [2, 0, 0, 0, 1, 1, 1].getD i 3
def encX : List (Nat × Nat × Nat × Int) := encS ++ (List.range 7).map fun i => (4, i, kind i, 0)

def flowF : List (Nat × Nat × Nat) := (List.range 7).flatMap fun i => (List.range 3).map fun t => (i, t, idxOf (rep t (loc i)))
def cand3 : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b => (List.range 7).map fun c => (a, b, c)
def satIC (i : Nat) (c : Nat × Nat × Nat) : Bool := c.1 == i && c.2.1 == ap tperm c.1 && c.2.2 == ap tperm c.2.1
def kindRel : List (Nat × Nat) := (List.range 7).map fun i => (i, kind i)
def checkW (w : List Nat) : Bool := ((w.zip w.tail).all fun e => (graphOf turn).contains e)
def lastL (w : List Nat) : Nat := w.reverse.headD 0
def cogT : List (Nat × Nat × Nat) := (List.range 7).flatMap fun c => (List.range 2).map fun u => (c, u, idxOf (rep u (loc c)))
def S9 : List (Nat × Nat) := symRel (deg1 9)
def Rexp : List (Nat × Nat) := relComp (relComp (relComp S9 (graphOf turn)) (graphOf fun p => turn (turn p))) S9
def ledger : List Nat := [1, 2, 3, 4, 5, 6, 0]
def lpos (i : Nat) : Nat := ((List.range 7).filter fun k => ledger.getD k 7 == i).headD 7
def tM : List (List Int) := [[0, -1], [1, -1]]
def m2 (a b : List (List Int)) : List (List Int) :=
  (List.range 2).map fun i => (List.range 2).map fun j => isum ((List.range 2).map fun k => ((a.getD i []).getD k 0) * ((b.getD k []).getD j 0))

def dgDeps : List (List Nat) :=
  [[0, 1, 2, 3],
   [3],
   [0, 1, 2],
   [2, 4],
   [3, 15],
   [12, 15, 8],
   [6, 7],
   [5, 10, 12],
   [2, 3, 8, 9, 12],
   [2, 3, 7, 8, 12],
   [5, 10, 12],
   [12, 15, 18, 19, 20, 21, 22],
   [3],
   [3, 24],
   [2, 3, 25],
   [11],
   [11, 26],
   [12, 15, 18, 19, 20, 21, 22, 23],
   [26, 28],
   [13],
   [6, 7],
   [3, 13],
   [2],
   [3, 8],
   [3, 9, 16],
   [5, 7, 11],
   [10, 12],
   [7, 8, 34],
   [3],
   [11],
   [41],
   [2, 3, 5, 10, 12],
   [0, 1, 2, 3, 12],
   [44],
   [44],
   [2],
   [3, 25],
   [3],
   [23, 41],
   [12, 44, 15, 25, 26, 27, 28, 47, 29, 43, 49, 50]]
def dgN : Nat := 12 + dgDeps.length
def dgEdges : Nat := (dgDeps.map List.length).foldr (· + ·) 0
def dgOf (k : Nat) : List Nat := (dgDeps.getD (k - 12) []).filter fun _ => decide (12 ≤ k)
def dgBack : Bool := (List.range 40).all fun k => (dgDeps.getD k []).all fun d => decide (d < k + 12)
def dgMissing : Nat := ((List.range 40).flatMap fun k => (dgDeps.getD k []).filter fun d => !decide (d < dgN)).length
def dgReach : Nat → List Bool
  | 0 => (List.range 52).map fun k => decide (k < 12)
  | f + 1 => (List.range 52).map fun k => decide (k < 12) || ((dgOf k) != [] && (dgOf k).all fun d => (dgReach f).getD d false)
def dgClosed : Nat := ((dgReach 52).filter id).length
def dgTopo : List Nat := (List.range 52).filter fun k => decide (k < 12) || (dgOf k).all fun d => decide (d < k)
def laRows : List (List Nat × Nat) :=
  [([0, 1, 2, 3], 3), ([0, 1, 2, 3, 4, 5, 6], 6), ([0, 1, 2, 3, 4], 15), ([0, 1, 2, 3], 12), ([12], 14), ([7], 18), ([10], 19),
   ([3, 8, 9], 20), ([2, 3, 4, 5, 6, 7, 8], 21), ([5, 10], 22), ([15, 18, 19, 20, 21, 22], 23), ([3], 25), ([2, 3], 26), ([11], 27),
   ([11, 26], 28), ([18, 19, 20, 21, 22, 23], 29)]

def maps3 : List (List Nat) :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b => (List.range 3).map fun c => [a, b, c]
def iterL (f : List Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => f.getD (iterL f k s) 0
def eventuallyPeriodic (f : List Nat) (s : Nat) : Bool :=
  (List.range 4).any fun i => (List.range 4).any fun j => decide (i < j) && iterL f i s == iterL f j s
def Cn {F : Type} (R : List F → F → Prop) (X : F → Prop) (φ : F) : Prop :=
  ∀ Y : F → Prop, (∀ x, X x → Y x) → (∀ (P : List F) (c : F), R P c → (∀ p, p ∈ P → Y p) → Y c) → Y φ
def nmax : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => nmax a b + 1
def emul (a b : Pt) : Pt := ⟨Q.sub (Q.mul a.x b.x) (Q.mul a.y b.y), Q.sub (Q.add (Q.mul a.x b.y) (Q.mul a.y b.x)) (Q.mul a.y b.y)⟩
abbrev GI := Int × Int
def gmul (a b : GI) : GI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gadd (a b : GI) : GI := (a.1 + b.1, a.2 + b.2)
abbrev GM := List (List GI)
def gget (m : GM) (i j : Nat) : GI := (m.getD i []).getD j (0, 0)
def gmm (n : Nat) (a b : GM) : GM := (List.range n).map fun i => (List.range n).map fun j =>
  (List.range n).foldl (fun s k => gadd s (gmul (gget a i k) (gget b k j))) (0, 0)
def gplus (n : Nat) (a b : GM) : GM := (List.range n).map fun i => (List.range n).map fun j => gadd (gget a i j) (gget b i j)
def gsc (n : Nat) (c : GI) (a : GM) : GM := (List.range n).map fun i => (List.range n).map fun j => gmul c (gget a i j)
def gid (n : Nat) : GM := (List.range n).map fun i => (List.range n).map fun j => ((((i == j).toNat : Nat) : Int), (0 : Int))
def geq (n : Nat) (a b : GM) : Bool := (List.range n).all fun i => (List.range n).all fun j => gget a i j == gget b i j
def gam : Nat → GM
  | 0 => [[(0,0),(0,0),(1,0),(0,0)],[(0,0),(0,0),(0,0),(1,0)],[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)]]
  | 1 => [[(0,0),(0,0),(0,0),(1,0)],[(0,0),(0,0),(1,0),(0,0)],[(0,0),(-1,0),(0,0),(0,0)],[(-1,0),(0,0),(0,0),(0,0)]]
  | 2 => [[(0,0),(0,0),(0,0),(0,-1)],[(0,0),(0,0),(0,1),(0,0)],[(0,0),(0,1),(0,0),(0,0)],[(0,-1),(0,0),(0,0),(0,0)]]
  | 3 => [[(0,0),(0,0),(1,0),(0,0)],[(0,0),(0,0),(0,0),(-1,0)],[(-1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)]]
  | _ => [[(-1,0),(0,0),(0,0),(0,0)],[(0,0),(-1,0),(0,0),(0,0)],[(0,0),(0,0),(1,0),(0,0)],[(0,0),(0,0),(0,0),(1,0)]]
def lam : Nat → GM
  | 0 => [[(0,0),(1,0),(0,0)],[(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0)]]
  | 1 => [[(0,0),(0,-1),(0,0)],[(0,1),(0,0),(0,0)],[(0,0),(0,0),(0,0)]]
  | 2 => [[(1,0),(0,0),(0,0)],[(0,0),(-1,0),(0,0)],[(0,0),(0,0),(0,0)]]
  | 3 => [[(0,0),(0,0),(1,0)],[(0,0),(0,0),(0,0)],[(1,0),(0,0),(0,0)]]
  | 4 => [[(0,0),(0,0),(0,-1)],[(0,0),(0,0),(0,0)],[(0,1),(0,0),(0,0)]]
  | 5 => [[(0,0),(0,0),(0,0)],[(0,0),(0,0),(1,0)],[(0,0),(1,0),(0,0)]]
  | 6 => [[(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,-1)],[(0,0),(0,1),(0,0)]]
  | _ => [[(1,0),(0,0),(0,0)],[(0,0),(1,0),(0,0)],[(0,0),(0,0),(-2,0)]]
def gtr (n : Nat) (a : GM) : GI := (List.range n).foldl (fun s i => gadd s (gget a i i)) (0, 0)

set_option maxRecDepth 100000 in
theorem conscious_existence :
    (Q.eq (dlt pA pA pA) Q.zero ∧
      (∀ p q : Pt, Q.eq (dlt p q q) Q.zero ∧ Q.eq (dlt p p q) Q.zero ∧ Q.eq (dlt p q p) Q.zero) ∧
      Q.eq (Q.mul (dlt pA pB pC) (dlt pA pB pC)) (Q.mul (d2 pA pB) (d2 pA pB)) ∧ ¬ Q.eq (area2 pA pB pC) Q.zero) ∧
    ((Q.eq (d2 pA pB) (d2 pB pC) ∧ Q.eq (d2 pB pC) (d2 pC pA) ∧ Q.eq (d2 pC pA) (d2 pA pB)) ∧
      (Pt.eq pMa (pt (-1) 0) ∧ Pt.eq pMb (pt 0 (-1)) ∧ Pt.eq pMc (pt 1 1)) ∧
      (∀ t : Q, Pt.eq (onMed pA pMa t) ⟨Q.sub (qi 2) (Q.mul (qi 3) t), Q.zero⟩ ∧
        Pt.eq (onMed pB pMb t) ⟨Q.zero, Q.sub (qi 2) (Q.mul (qi 3) t)⟩ ∧
        Pt.eq (onMed pC pMc t) ⟨Q.sub (Q.mul (qi 3) t) (qi 2), Q.sub (Q.mul (qi 3) t) (qi 2)⟩) ∧
      (Pt.eq pO (pt 0 0) ∧ Pt.eq (cross pB pMb pC pMc) pO ∧ Pt.eq (cross pC pMc pA pMa) pO) ∧
      (propB [d2 pA pB, d2 pA pMa, d2 pO pA, d2 pO pMa] [12, 9, 4, 1] = true ∧
        propB [d2 pB pC, d2 pB pMb, d2 pO pB, d2 pO pMb] [12, 9, 4, 1] = true ∧
        propB [d2 pC pA, d2 pC pMc, d2 pO pC, d2 pO pMc] [12, 9, 4, 1] = true) ∧
      Q.eq (d2 pO pA) (Q.mul (qi 4) (d2 pO pMa))) ∧
    ((∀ i j : Fin 7, Q.eq (Q.mul (d2 (loc i) (loc j)) (qi 12)) (Q.mul (d2 pA pB) (qi (tbl i j)))) ∧
      (∀ i : Fin 7, Pt.eq (loc i) (fixedBy i)) ∧ (∀ i : Fin 7, Q.eq (xi i) Q.zero)) ∧
    ((∀ p q : Pt, Q.eq (d2 (turn p) (turn q)) (d2 p q)) ∧
      (Pt.eq (turn pA) pB ∧ Pt.eq (turn pB) pC ∧ Pt.eq (turn pC) pA ∧
        Pt.eq (turn pMa) pMb ∧ Pt.eq (turn pMb) pMc ∧ Pt.eq (turn pMc) pMa ∧ Pt.eq (turn pO) pO) ∧
      (∀ p : Pt, Pt.eq (turn (turn (turn p))) p) ∧
      (Q.eq (d2 pO (turn pA)) (d2 pO pA) ∧ Q.eq (d2 pO (turn (turn pA))) (d2 pO pA) ∧
        Q.eq (d2 pO (turn pMa)) (d2 pO pMa) ∧ Q.eq (d2 pO (turn (turn pMa))) (d2 pO pMa)) ∧
      Q.eq (Q.sub (Q.mul Q.one Q.one) (Q.mul (qf (-1) 2) (qf (-1) 2))) (qf 3 4) ∧
      Q.eq (Q.mul (qi 4) (area2 pA pB pC)) (Q.mul (d2 pA pB) (d2 pA pMa)) ∧
      (Q.eq (Q.mul (qi 4) (dlt pA pMc pMb)) (dlt pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pA pMc pMb)) (area2 pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pMc pB pMa)) (area2 pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pMb pMa pC)) (area2 pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pMa pMb pMc)) (area2 pA pB pC))) ∧
    ((Pt.eq pM (⟨qf 1 2, Q.zero⟩ : Pt) ∧ Pt.eq pN (⟨Q.zero, qf 1 2⟩ : Pt) ∧
        Pt.eq pP (⟨qf (-1) 2, qf (-1) 2⟩ : Pt) ∧
        Q.eq (Q.mul (qi 4) (d2 pO pM)) (d2 pO pMa) ∧ Q.eq (Q.mul (qi 4) (d2 pO pN)) (d2 pO pMb) ∧ Q.eq (Q.mul (qi 4) (d2 pO pP)) (d2 pO pMc) ∧
        Q.eq (Q.mul (qi 4) (d2 pO (mid pN pP))) (d2 pO pM) ∧ Q.eq (Q.mul (qi 4) (d2 pO (mid pP pM))) (d2 pO pN) ∧
        Q.eq (Q.mul (qi 4) (d2 pO (mid pM pN))) (d2 pO pP)) ∧
      (Pt.eq pD (pt (-4) 0) ∧ Pt.eq pE (pt 0 (-4)) ∧ Pt.eq pF (pt 4 4) ∧
        Pt.eq (mid pE pF) pA ∧ Pt.eq (mid pF pD) pB ∧ Pt.eq (mid pD pE) pC ∧
        Q.eq (d2 pO pD) (Q.mul (qi 4) (d2 pO pA)) ∧ Q.eq (d2 pO pE) (Q.mul (qi 4) (d2 pO pB)) ∧ Q.eq (d2 pO pF) (Q.mul (qi 4) (d2 pO pC))) ∧
      (Pt.eq pG (pt 4 0) ∧ Pt.eq pH (pt 0 4) ∧ Pt.eq pI (pt (-4) (-4)) ∧
        Q.eq (d2 pO pG) (d2 pO pD) ∧ Q.eq (d2 pO pH) (d2 pO pE) ∧ Q.eq (d2 pO pI) (d2 pO pF)) ∧
      (Q.eq pG.y Q.zero ∧ Q.eq pA.y Q.zero ∧ Q.eq pM.y Q.zero ∧ Q.eq pO.y Q.zero ∧
        Q.eq pMa.y Q.zero ∧ Q.eq pD.y Q.zero ∧
        Q.eq pH.x Q.zero ∧ Q.eq pB.x Q.zero ∧ Q.eq pN.x Q.zero ∧ Q.eq pO.x Q.zero ∧
        Q.eq pMb.x Q.zero ∧ Q.eq pE.x Q.zero ∧
        Q.eq pI.x pI.y ∧ Q.eq pC.x pC.y ∧ Q.eq pP.x pP.y ∧ Q.eq pO.x pO.y ∧
        Q.eq pMc.x pMc.y ∧ Q.eq pF.x pF.y) ∧
      (Pt.eq (turn pD) pE ∧ Pt.eq (turn pE) pF ∧ Pt.eq (turn pF) pD ∧
        Pt.eq (turn pG) pH ∧ Pt.eq (turn pH) pI ∧ Pt.eq (turn pI) pG ∧
        Pt.eq (turn pM) pN ∧ Pt.eq (turn pN) pP ∧ Pt.eq (turn pP) pM) ∧
      (Q.eq (d2 pD pE) (Q.mul (qi 4) (d2 pA pB)) ∧ Q.eq (Q.mul (qi 4) (d2 pMa pMb)) (d2 pA pB) ∧
        Q.eq (Q.mul (qi 4) (d2 pM pN)) (d2 pMa pMb)) ∧
      (∀ n, ∀ i j : Fin 7, lsq (lsub (seven n i) (seven n j)) = 4 * tbl i j) ∧
      (∀ n, ladd (corner n 2) (corner n 3) = corner (n + 1) 1 ∧
        ladd (corner n 3) (corner n 1) = corner (n + 1) 2 ∧
        ladd (corner n 1) (corner n 2) = corner (n + 1) 3) ∧
      (∀ n, lsub (ladd (corner (n + 1) 2) (corner (n + 1) 3)) (corner (n + 1) 1) = lsc 2 (corner n 1) ∧
        lsub (ladd (corner (n + 1) 3) (corner (n + 1) 1)) (corner (n + 1) 2) = lsc 2 (corner n 2) ∧
        lsub (ladd (corner (n + 1) 1) (corner (n + 1) 2)) (corner (n + 1) 3) = lsc 2 (corner n 3)) ∧
      (∀ n, ∀ i : Fin 7, lrot (lrot (lrot (seven n i))) = seven n i) ∧
      (∀ n, ∀ i : Fin 7, lsq (lsub (seven n i) (lfix n i)) = 0) ∧ (∀ n, ∀ i : Fin 7, xiAt n i = 0)) ∧
    (Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧
      Ph.eq (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one ∧
      Ph.eq (Ph.sub Ph.one phiInv) (Ph.mul phiInv phiInv) ∧
      Q.lt (Q.sub (Q.add (Q.mul (qf 3 5) (qf 3 5)) (qf 3 5)) Q.one) Q.zero ∧
      Q.lt Q.zero (Q.sub (Q.add (Q.mul (qf 2 3) (qf 2 3)) (qf 2 3)) Q.one)) ∧
    ((((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 1 = 3 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 3 = 9 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 4 = 3 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 9 = 3 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 12 = 3) ∧
      ((12 : Int) + 1 = 4 + 9 ∧ (4 : Int) + 9 = 13 ∧ (12 : Int) - 4 + 1 - 9 = 0) ∧
      bigF = [1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1] ∧
      onePlus 9 = pmul (pmul cyc2 cyc6) cyc18 ∧ onePlus 12 = pmul cyc8 cyc24 ∧
      bigF = pmul (pmul (pmul cyc2 cyc2) (pmul cyc8 cyc8)) (pmul cyc6 (pmul cyc18 cyc24)) ∧
      ptrim (pmul cyc6 cyc2) = onePlus 3 ∧ ptrim (pmul cyc18 (onePlus 3)) = onePlus 9 ∧
      ptrim (pmul cyc24 (onePlus 4)) = onePlus 12 ∧
      ptrim (pmul cyc2 [-1, 1]) = [-1, 0, 1] ∧ ptrim (pmul cyc8 [-1, 0, 0, 0, 1]) = padd (pmon 8) [-1] ∧
      (ptrim (pdiv x72 cyc2).2 = [] ∧ ptrim (pdiv x72 cyc8).2 = [] ∧ ptrim (pdiv x72 cyc6).2 = [] ∧
        ptrim (pdiv x72 cyc18).2 = [] ∧ ptrim (pdiv x72 cyc24).2 = []) ∧
      (ptrim (pmul cyc2 (pdiv x72 cyc2).1) = x72 ∧ ptrim (pmul cyc8 (pdiv x72 cyc8).1) = x72 ∧
        ptrim (pmul cyc6 (pdiv x72 cyc6).1) = x72 ∧ ptrim (pmul cyc18 (pdiv x72 cyc18).1) = x72 ∧
        ptrim (pmul cyc24 (pdiv x72 cyc24).1) = x72) ∧
      (∀ a b : Nat, decide (a ^ 72 = b ^ 72) = decide (a = b)) ∧ pev bigF 1 = 16 ∧
      (∀ x : Q, Q.eq (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.add (Q.recip (Q.sub Q.one x)) (Q.recip (Q.sub Q.one (Q.recip x))))) (Q.mul (Q.mul x (Q.sub Q.one x)) Q.one))) ∧
    ((∀ p : Pt, Q.eq (d2 pO (turn p)) (d2 pO p)) ∧
      (∀ x : Q, Q.eq (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.sub Q.one (Q.recip (Q.sub Q.one x)))) (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.recip (Q.sub Q.one (Q.recip x)))))) ∧
    (Q.eq (Q.div (d2 pA pB) (Q.add (d2 pA pMa) (d2 pO pMa))) (qf 6 5) ∧
      Q.eq (Q.div (d2 pA pB) (d2 pO pA)) (qi 3) ∧
      Q.eq (Q.div (Q.sub (d2 pA pMa) (d2 pO pMa)) (d2 pO pMa)) (qi 8) ∧
      Q.eq (Q.div (d2 pA pMa) (d2 pO pMa)) (qi 9) ∧
      Q.eq (Q.div (Q.add (Q.add (d2 pA pB) (d2 pO pA)) (Q.add (d2 pA pMa) (d2 pO pMa))) (d2 pA pB)) (qf 13 6) ∧
      Q.eq (Q.div (d2 pO pA) (Q.div (d2 pA pB) (d2 pO pA))) (qf 4 3) ∧
      Q.eq (Q.div (d2 pO pA) (d2 pO pMa)) (Q.mul (qi 2) (qi 2))) ∧
    (∀ i : Fin 7, Pt.eq (loc i) (pt (lpt i).1 (lpt i).2)) ∧
    (Q.eq (Q.mul (dot pA pA) (qi 12)) (Q.mul (d2 pA pB) (qi 4)) ∧ Q.eq (Q.mul (dot pA pB) (qi 12)) (Q.mul (d2 pA pB) (qi (-2))) ∧ Q.eq (Q.mul (dot pB pB) (qi 12)) (Q.mul (d2 pA pB) (qi 4))) ∧
    (∀ p q : Pt, Q.eq (d2 p q) (dot (psub q p) (psub q p))) ∧
    (Pt.eq (padd3 pA pB pC) (pt 0 0) ∧ Pt.eq (padd3 pMa pMb pMc) (pt 0 0) ∧ Pt.eq (psub pMa pO) (pscl (qf (-1) 2) (psub pA pO)) ∧ Pt.eq (psub pMb pO) (pscl (qf (-1) 2) (psub pB pO)) ∧ Pt.eq (psub pMc pO) (pscl (qf (-1) 2) (psub pC pO))) ∧
    (∀ i j : Fin 7, Q.eq (Q.mul (d2 (loc i) (loc j)) (qi 12)) (Q.mul (d2 pA pB) (qi (dd i j)))) ∧
    (pairs = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] ∧ dl = [4, 4, 4, 1, 1, 1, 12, 12, 9, 3, 3, 12, 3, 9, 3, 3, 3, 9, 3, 3, 3]) ∧
    (deg1 1 = [(0, 4), (0, 5), (0, 6)] ∧ deg1 3 = [(1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)] ∧ deg1 4 = [(0, 1), (0, 2), (0, 3)] ∧ deg1 9 = [(1, 4), (2, 5), (3, 6)] ∧ deg1 12 = [(1, 2), (1, 3), (2, 3)] ∧ (deg1 1).length + (deg1 3).length + (deg1 4).length + (deg1 9).length + (deg1 12).length = 21 ∧ 3 + 9 + 3 + 3 + 3 = 21 ∧ pairs.length = 21 ∧ 7 * 6 / 2 = 21) ∧
    (distPoly = [0, 3, 0, 9, 3, 0, 0, 0, 0, 3, 0, 0, 3] ∧ pev distPoly 1 = 21 ∧ pev (pder distPoly) 1 = 105 ∧ pev (pder (pder distPoly)) 1 = 702 ∧ isum dl = 105 ∧ isum (dl.map fun v => v * v) = pev (pder (pder distPoly)) 1 + pev (pder distPoly) 1 ∧ isum (dl.map fun v => v * v) = 807 ∧ isum (dl.map fun v => v * v * v) = 7809) ∧
    (dlist = [21, 105, 807, 7809, 83391, 928905, 10571127, 121913169, 1419340911, 16642566105]) ∧
    (∀ k, Q.eq (Dg k) (Dk k)) ∧
    (∀ k : Fin 10, Q.eq (Dk k) (qi (dlist.getD k 0))) ∧
    (gPoly = [-1296, 2304, -1275, 295, -29, 1]) ∧
    (∀ k, Q.eq (Dk (k + 5)) (Q.add (Q.sub (Q.add (Q.sub (Q.mul (qi 29) (Dk (k + 4))) (Q.mul (qi 295) (Dk (k + 3)))) (Q.mul (qi 1275) (Dk (k + 2)))) (Q.mul (qi 2304) (Dk (k + 1)))) (Q.mul (qi 1296) (Dk k)))) ∧
    (ptake 10 (pmul [1, -29, 295, -1275, 2304, -1296] dlist) = [21, -504, 3957, -11394, 9504, 0, 0, 0, 0, 0]) ∧
    (rad = [0, 4, 4, 4, 1, 1, 1] ∧ isum rad = 15 ∧ isum (rad.map fun v => v * v) = 51 ∧ isum (rad.map fun v => v * v * v) = 195 ∧ qlist.drop 1 = [15, 51, 195, 771, 3075, 12291]) ∧
    (∀ k, Q.eq (Qg (k + 1)) (Qk (k + 1))) ∧
    (∀ k, Q.eq (Qk (k + 2)) (Q.sub (Q.mul (qi 5) (Qk (k + 1))) (Q.mul (qi 4) (Qk k)))) ∧
    (isum dl = 7 * isum rad ∧ 7 * 15 = 105) ∧
    (∀ q : Pt, Q.eq (qsum ([pO, pA, pB, pC, pMa, pMb, pMc].map fun p => Q.mul (dot p q) (dot p q))) (Q.mul (qf 15 2) (dot q q))) ∧
    (Q.eq (qsum ([pO, pA, pB, pC, pMa, pMb, pMc].map fun p => dot p p)) (qi 15) ∧ Q.eq (Q.add (qf 15 2) (qf 15 2)) (qi 15)) ∧
    (∀ k, Q.eq (Q.add (Dk k) (Qk k)) (Ck k)) ∧
    ((dl ++ rad.filter fun v => v != 0).length = 27 ∧ ((dl ++ rad.filter fun v => v != 0).filter fun v => v == 1).length = 6 ∧ ((dl ++ rad.filter fun v => v != 0).filter fun v => v == 3).length = 9 ∧ ((dl ++ rad.filter fun v => v != 0).filter fun v => v == 4).length = 6 ∧ ((dl ++ rad.filter fun v => v != 0).filter fun v => v == 9).length = 3 ∧ ((dl ++ rad.filter fun v => v != 0).filter fun v => v == 12).length = 3) ∧
    ((105 : Int) = 2 * 51 + 3 * 1 ∧ (105 : Int) = 7 * 15 ∧ iprod (rad.filter fun v => v != 0) = 64 ∧ (64 : Int) = 2 ^ 6) ∧
    (Q.eq (d2 pO pA) (Q.mul (qi 4) (d2 pO pMa)) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div (d2 pO pA) (d2 pO pMa)) ∧ Q.eq (Q.div (d2 pO pA) (d2 pO pMa)) (qi 4)) ∧
    (triples.length = 35 ∧ collinear = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 6), (1, 3, 5), (2, 3, 4)] ∧ trues.length = 29 ∧ 35 - 6 = 29 ∧ Q.eq (d2 pO pMa) (d2 pO pMb) ∧ Q.eq (d2 pO pMb) (d2 pO pMc)) ∧
    (∀ p q r : Pt, Q.eq (Q.mul (qi 16) (area2 p q r)) (heronQ (d2 q r) (d2 r p) (d2 p q))) ∧
    (trues.all (fun t => heron ((sides t).getD 0 0) ((sides t).getD 1 0) ((sides t).getD 2 0) == 3 * dltI t * dltI t) = true) ∧
    ((ofClass [3, 3, 3]).length = 4 ∧ heron 3 3 3 = 27 ∧ Q.eq (Q.mul (qi 16) (qf 27 16)) (qi (heron 3 3 3))) ∧
    ((ofClass [3, 3, 9]).length = 6 ∧ heron 3 3 9 = 27 ∧ Q.eq (Q.mul (qi 16) (qf 27 16)) (qi (heron 3 3 9))) ∧
    ((ofClass [1, 1, 3]).length = 3 ∧ heron 1 1 3 = 3 ∧ Q.eq (Q.mul (qi 16) (qf 3 16)) (qi (heron 1 1 3))) ∧
    ((ofClass [4, 4, 12]).length = 3 ∧ heron 4 4 12 = 48 ∧ Q.eq (Q.mul (qi 16) (qi 3)) (qi (heron 4 4 12))) ∧
    ((ofClass [1, 3, 4]).length = 6 ∧ heron 1 3 4 = 12 ∧ Q.eq (Q.mul (qi 16) (qf 3 4)) (qi (heron 1 3 4))) ∧
    ((ofClass [3, 9, 12]).length = 6 ∧ heron 3 9 12 = 108 ∧ Q.eq (Q.mul (qi 16) (qf 27 4)) (qi (heron 3 9 12))) ∧
    ((ofClass [12, 12, 12]).length = 1 ∧ heron 12 12 12 = 432 ∧ Q.eq (Q.mul (qi 16) (qi 27)) (qi (heron 12 12 12))) ∧
    (4 + 6 + 3 + 3 + 6 + 6 + 1 = 29 ∧ (1 : Int) + 3 = 4 ∧ (3 : Int) + 9 = 12 ∧ heron 12 12 12 = 4 * 12 * 9 ∧ 4 * 12 * 9 = 432 ∧ Q.eq (Q.mul (qi 108) (area2 pA pB pC)) (Q.mul (Q.mul (d2 pA pB) (d2 pA pMa)) (qi 27))) ∧
    (Q.eq (Q.mul (d2 pA pMc) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pMc pMb) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pMb pA) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (qi 108) (area2 pA pMc pMb)) (Q.mul (Q.mul (d2 pA pB) (d2 pA pMa)) (qf 27 16)) ∧ Q.eq (Q.mul (d2 (cen pA pMc pMb) pA) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pA pMc pMb) pMc) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pA pMc pMb) pMb) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pA pMc pMb) (mid pMc pMb)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pA pMc pMb) (mid pMb pA)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pA pMc pMb) (mid pA pMc)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4))) ∧
    (Q.eq (Q.mul (d2 pMc pB) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pB pMa) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pMa pMc) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (qi 108) (area2 pMc pB pMa)) (Q.mul (Q.mul (d2 pA pB) (d2 pA pMa)) (qf 27 16)) ∧ Q.eq (Q.mul (d2 (cen pMc pB pMa) pMc) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMc pB pMa) pB) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMc pB pMa) pMa) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMc pB pMa) (mid pB pMa)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pMc pB pMa) (mid pMa pMc)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pMc pB pMa) (mid pMc pB)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4))) ∧
    (Q.eq (Q.mul (d2 pMb pMa) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pMa pC) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pC pMb) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (qi 108) (area2 pMb pMa pC)) (Q.mul (Q.mul (d2 pA pB) (d2 pA pMa)) (qf 27 16)) ∧ Q.eq (Q.mul (d2 (cen pMb pMa pC) pMb) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMb pMa pC) pMa) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMb pMa pC) pC) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMb pMa pC) (mid pMa pC)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pMb pMa pC) (mid pC pMb)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pMb pMa pC) (mid pMb pMa)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4))) ∧
    (Q.eq (Q.mul (d2 pMa pMb) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pMb pMc) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (d2 pMc pMa) (qi 12)) (Q.mul (d2 pA pB) (qi 3)) ∧ Q.eq (Q.mul (qi 108) (area2 pMa pMb pMc)) (Q.mul (Q.mul (d2 pA pB) (d2 pA pMa)) (qf 27 16)) ∧ Q.eq (Q.mul (d2 (cen pMa pMb pMc) pMa) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMa pMb pMc) pMb) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMa pMb pMc) pMc) (qi 12)) (Q.mul (d2 pA pB) (qi 1)) ∧ Q.eq (Q.mul (d2 (cen pMa pMb pMc) (mid pMb pMc)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pMa pMb pMc) (mid pMc pMa)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4)) ∧ Q.eq (Q.mul (d2 (cen pMa pMb pMc) (mid pMa pMb)) (qi 12)) (Q.mul (d2 pA pB) (qf 1 4))) ∧
    (Q.eq (Q.mul (qi 4) (qf 27 16)) (qf 27 4)) ∧
    (perms.length = 6 ∧ (List.range 6).all (fun a => (List.range 6).all fun b => a == b || perms.getD a [] != perms.getD b []) = true ∧ perms.all (fun s => ap s 0 == 0 && (List.range 7).all (fun i => s.contains i) && pos49.all (fun p => tbl (ap s p.1) (ap s p.2) == tbl p.1 p.2)) = true) ∧
    ((idedup (pos49.map fun p => (otype p.1 p.2 : Int))).length = 13 ∧ perms.all (fun s => pos49.all fun p => otype (ap s p.1) (ap s p.2) == otype p.1 p.2) = true ∧ pos49.all (fun p => pos49.all fun q => (otype p.1 p.2 == otype q.1 q.2) == (perms.any fun s => ap s p.1 == q.1 && ap s p.2 == q.2)) = true ∧ 3 * 3 + 2 * 2 = 13) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 0) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 1) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 2) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 3) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 4) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 5) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 6) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 7) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 8) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 9) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 10) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 11) (bmat b))) = true) ∧
    ((List.range 13).all (fun b => invariant (mmul (bmat 12) (bmat b))) = true) ∧
    ((List.range 13).all (fun a => invariant (mtrans (bmat a))) = true) ∧
    (amat 1 = madd (bmat 3) (bmat 4) ∧ amat 3 = madd (madd (bmat 8) (bmat 10)) (bmat 12) ∧ amat 4 = madd (bmat 1) (bmat 2) ∧ amat 9 = madd (bmat 9) (bmat 11) ∧ amat 12 = bmat 6) ∧
    (msub (mmul (amat 1) (amat 3)) (mmul (amat 3) (amat 1)) = msc 2 (msub (madd (bmat 1) (bmat 3)) (madd (bmat 2) (bmat 4))) ∧ msub (mmul (amat 1) (amat 3)) (mmul (amat 3) (amat 1)) ≠ mk7 (fun _ _ => 0)) ∧
    (wmat = madd (madd (madd (madd (amat 1) (msc 3 (amat 3))) (msc 4 (amat 4))) (msc 9 (amat 9))) (msc 12 (amat 12)) ∧ charP wmat = ptrim (pmul (pmul (pmon 3) (pmul [15, 1] [15, 1])) [-132, -30, 1])) ∧
    (kdiag = [15, 43, 43, 43, 22, 22, 22] ∧ charP lmat = ptrim (pmul (pmul [0, 1] (pmul [1339, -80, 1] [1339, -80, 1])) [553, -50, 1])) ∧
    ((List.range 7).map (fun k => mtr (mpow wmat (k + 1))) = [0, 1614, 32130, 1421298, 43214850, 1539035586, 51050746530] ∧ (List.range 7).map (fun k => mtr (mpow lmat (k + 1))) = [210, 8838, 423330, 21866502, 1175584050, 64514312070, 3578193808770]) ∧
    (detI 6 (minor0 lmat) = 141640759 ∧ (141640759 : Int) = 13 ^ 2 * 79 * 103 ^ 2) ∧
    ((List.range 7).all (fun i => (pairs.filter fun p => p.1 == i || p.2 == i).length == 6) = true ∧ (deg1 1 ++ deg1 3 ++ deg1 4 ++ deg1 9 ++ deg1 12).length = 21 ∧ charP adjAll = ptrim (pmul [-6, 1] (pmul (pmul (pmul [1, 1] [1, 1]) (pmul [1, 1] [1, 1])) (pmul [1, 1] [1, 1])))) ∧
    (lmat = [[15, -4, -4, -4, -1, -1, -1], [-4, 43, -12, -12, -9, -3, -3], [-4, -12, 43, -12, -3, -9, -3], [-4, -12, -12, 43, -3, -3, -9], [-1, -9, -3, -3, 22, -3, -3], [-1, -3, -9, -3, -3, 22, -3], [-1, -3, -3, -9, -3, -3, 22]] ∧ lmat.all (fun r => isum r == 0) = true) ∧
    (∀ f : Nat → Q, Q.eq (qform f) (qsum (pos49.map fun p => Q.mul (qi (mget lmat p.1 p.2)) (Q.mul (f p.1) (f p.2))))) ∧
    (detI 7 lmat = 0 ∧ detI 6 (minor0 lmat) ≠ 0 ∧ 4 + 1 + 2 + 1 = 8 ∧ 8 * 21 = 168 ∧ 8 * 6 = 48) ∧
    (∀ x : Q, Q.eq (Q.sub (Q.mul Q.one (Q.sub Q.one x)) (Q.mul x x)) (Q.neg (Q.sub (Q.add (Q.mul x x) x) Q.one))) ∧
    (Ph.eq (Ph.sub (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one) Ph.zero ∧ Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧ Ph.eq (Ph.mul phi (Ph.mul phiInv phiInv)) phiInv ∧ Ph.eq (Ph.mul Ph.one (Ph.mul phiInv phiInv)) (Ph.mul phiInv phiInv)) ∧
    (Ph.eq (phpow 3) (Ph.add (Ph.mul ⟨qi 2, Q.zero⟩ phi) Ph.one) ∧ Ph.eq (phpow 4) (Ph.add (Ph.mul ⟨qi 3, Q.zero⟩ phi) ⟨qi 2, Q.zero⟩) ∧ Ph.eq (phpow 5) (Ph.add (Ph.mul ⟨qi 5, Q.zero⟩ phi) ⟨qi 3, Q.zero⟩)) ∧
    (∀ n, Ph.eq (phpow (n + 1)) ⟨qfib n, qfib (n + 1)⟩) ∧
    (seed = [12, 4, 1, 9] ∧ seed = [dd 1 2, dd 0 1, dd 0 4, dd 1 4]) ∧
    ([(12 : Int) - 9, 12 - 4, 12 - 1, 9 - 4, 9 - 1, 4 - 1] = [3, 8, 11, 5, 8, 3] ∧ isort (idedup (gapsOf seed)) = [3, 5, 8, 11] ∧ isort (idedup (seed ++ gapsOf seed)) = [1, 3, 4, 5, 8, 9, 11, 12] ∧ isort (idedup (seed ++ gapsOf seed ++ [13])) = [1, 3, 4, 5, 8, 9, 11, 12, 13] ∧ (8 : Int) = 3 + 5 ∧ (11 : Int) = 8 + 3 ∧ (13 : Int) = 8 + 5 ∧ (12 : Int) = 9 + 3 ∧ (12 : Int) = 4 + 8 ∧ (26 : Int) = 2 * 13) ∧
    ((12 : Int) - 4 + 1 - 9 = 0 ∧ (12 : Int) + 1 = 4 + 9 ∧ (4 : Int) + 9 = 13 ∧ ((12 : Int) + 1) - (4 + 9) = 0 ∧ (12 : Int) - 4 = 9 - 1 ∧ (9 : Int) - 1 = 8 ∧ (12 : Int) - 9 = 4 - 1 ∧ (4 : Int) - 1 = 3 ∧ (1 : Int) + 12 = 13 ∧ (4 : Int) + 9 = 13 ∧ (4 : Int) - 1 = 12 - 9 ∧ (9 : Int) - 1 = 12 - 4) ∧
    ((3 : Int) = 4 - 1 ∧ (3 : Int) = 12 - 9 ∧ (5 : Int) = 9 - 4 ∧ (11 : Int) = 12 - 1 ∧ (13 : Int) = 12 + 1 ∧ (13 : Int) = 4 + 9 ∧ [3, 5, 11, 13].all (fun n => decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || n % d != 0) = true) ∧
    (subSums.length = 15 ∧ isort (idedup subSums) = [1, 4, 5, 9, 10, 12, 13, 14, 16, 17, 21, 22, 25, 26] ∧ (idedup subSums).length = 14 ∧ (subSums.filter fun s => s == 13).length = 2 ∧ (26 : Int) = 12 + 9 + 4 + 1 ∧ (25 : Int) = 12 + 9 + 4 ∧ (22 : Int) = 12 + 9 + 1 ∧ (21 : Int) = 12 + 9 ∧ (17 : Int) = 12 + 4 + 1 ∧ (16 : Int) = 12 + 4 ∧ (14 : Int) = 9 + 4 + 1 ∧ (13 : Int) = 9 + 4 ∧ (13 : Int) = 12 + 1 ∧ (10 : Int) = 9 + 1 ∧ (5 : Int) = 4 + 1) ∧
    ((26 : Int) = 1 + 25 ∧ (26 : Int) = 4 + 22 ∧ (26 : Int) = 9 + 17 ∧ (26 : Int) = 12 + 14 ∧ (21 : Int) = 5 + 16 ∧ (21 : Int) = 9 + 12 ∧ (17 : Int) = 4 + 13 ∧ (14 : Int) = 1 + 13) ∧
    (subNat = [1, 4, 5, 9, 10, 12, 13, 14, 16, 17, 21, 22, 25, 26] ∧ (ratiosOf subNat).length = 171 ∧ [(1, 26), (2, 13), (4, 25), (5, 26), (4, 21), (5, 17), (9, 26), (5, 13), (9, 25), (10, 21), (13, 25), (17, 26), (21, 25), (22, 25), (25, 26), (17, 25), (13, 17), (21, 22)].all (fun r => hasRatio (ratiosOf subNat) r) = true ∧ hasRatio (ratiosOf subNat) (2, 13) = hasRatio (ratiosOf subNat) (4, 26)) ∧
    ((nineInts.flatMap fun a => nineInts.map fun b => (a, b)).length = 81 ∧ (ratiosOf nineInts).length = 65 ∧ ((ratiosOf nineInts).filter fun r => decide (r.2 < r.1)).length = 32 ∧ ((ratiosOf nineInts).filter fun r => r.1 == r.2).length = 1 ∧ (ratiosOf nineInts).all (fun r => hasRatio (ratiosOf nineInts) (r.2, r.1)) = true ∧ [(13, 12), (12, 11), (9, 8), (13, 11), (11, 9), (5, 4), (4, 3), (11, 8), (13, 9), (3, 2), (8, 5), (13, 8), (5, 3), (9, 5), (2, 1), (11, 5), (9, 4), (12, 5), (13, 5), (8, 3), (11, 4), (3, 1), (13, 4), (11, 3), (4, 1), (13, 3), (5, 1), (8, 1), (9, 1), (11, 1), (12, 1), (13, 1)].all (fun r => hasRatio (ratiosOf nineInts) r) = true ∧ hasRatio (ratiosOf nineInts) (169, 1) = false) ∧
    (seedPoly = [432, -624, 217, -26, 1] ∧ (1 : Int) + 4 + 9 + 12 = 26 ∧ (4 : Int) + 9 + 12 + 36 + 48 + 108 = 217 ∧ (36 : Int) + 48 + 108 + 432 = 624 ∧ (1 : Int) * 4 * 9 * 12 = 432 ∧ pmul [-1, 1] [-12, 1] = [12, -13, 1] ∧ pmul [-4, 1] [-9, 1] = [36, -13, 1] ∧ seedPoly = pmul [12, -13, 1] [36, -13, 1] ∧ (1 : Int) + 12 = 4 + 9) ∧
    ((13 : Int) ^ 2 - 4 * 12 = 121 ∧ (121 : Int) = 11 ^ 2 ∧ (13 : Int) ^ 2 - 4 * 36 = 25 ∧ (25 : Int) = 5 ^ 2 ∧ (121 : Int) = (12 - 1) ^ 2 ∧ (25 : Int) = (9 - 4) ^ 2 ∧ (121 : Int) + 25 = 146 ∧ (121 : Int) * 25 = 3025 ∧ (3025 : Int) = 55 ^ 2 ∧ (121 : Int) - 25 = 96 ∧ (96 : Int) = 4 * (36 - 12) ∧ ((169 : Int) - 4 * 12) * (169 - 4 * 36) = 3025 ∧ ((169 : Int) - 48) * (169 - 144) = 3025) ∧
    (Q.eq (qi 1) (Q.mul (qf 1 2) (Q.sub (qi 13) (qi 11))) ∧ Q.eq (qi 4) (Q.mul (qf 1 2) (Q.sub (qi 13) (qi 5))) ∧ Q.eq (qi 9) (Q.mul (qf 1 2) (Q.add (qi 13) (qi 5))) ∧ Q.eq (qi 12) (Q.mul (qf 1 2) (Q.add (qi 13) (qi 11))) ∧ Q.eq (Q.sub (qi 1) (qf 13 2)) (qf (-11) 2) ∧ Q.eq (Q.sub (qi 4) (qf 13 2)) (qf (-5) 2) ∧ Q.eq (Q.sub (qi 9) (qf 13 2)) (qf 5 2) ∧ Q.eq (Q.sub (qi 12) (qf 13 2)) (qf 11 2)) ∧
    (∀ x : Q, Q.eq (qseed x) (Q.mul (Q.sub (Q.mul (Q.sub x (qf 13 2)) (Q.sub x (qf 13 2))) (qf 121 4)) (Q.sub (Q.mul (Q.sub x (qf 13 2)) (Q.sub x (qf 13 2))) (qf 25 4)))) ∧
    (Q.eq (Q.add (Q.mul (qi 2) (qf 121 4)) (Q.mul (qi 2) (qf 25 4))) (qi 73) ∧ Q.eq (Q.add (Q.mul (qi 2) (qf 14641 16)) (Q.mul (qi 2) (qf 625 16))) (qf 7633 4) ∧ Q.eq (Q.mul (qf 11 2) (qf 11 2)) (qf 121 4) ∧ Q.eq (Q.mul (qf 121 4) (qf 121 4)) (qf 14641 16)) ∧
    ((13 : Int) - 1 = 12 ∧ (13 : Int) - 12 = 1 ∧ (13 : Int) - 4 = 9 ∧ (13 : Int) - 9 = 4 ∧ Q.eq (Q.mul (qi 2) (qf 13 2)) (qi 13)) ∧
    (∀ x : Q, Q.eq (Q.sub (qi 13) (Q.sub (qi 13) x)) x ∧ Q.eq (Q.add (Q.sub (Q.mul (Q.sub (qi 13) x) (Q.sub (qi 13) x)) (Q.mul (qi 13) (Q.sub (qi 13) x))) (qi 12)) (Q.add (Q.sub (Q.mul x x) (Q.mul (qi 13) x)) (qi 12)) ∧ Q.eq (Q.add (Q.sub (Q.mul (Q.sub (qi 13) x) (Q.sub (qi 13) x)) (Q.mul (qi 13) (Q.sub (qi 13) x))) (qi 36)) (Q.add (Q.sub (Q.mul x x) (Q.mul (qi 13) x)) (qi 36)) ∧ Q.eq (qseed (Q.sub (qi 13) x)) (qseed x)) ∧
    (∀ a b : Q, Q.eq (Q.sub (Q.add (Q.mul a (qi 12)) b) (Q.add (Q.mul a (qi 1)) b)) (Q.mul (qi 11) a) ∧ Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.mul a (qi 12)) b) (Q.add (Q.mul a (qi 4)) b)) (Q.add (Q.mul a (qi 1)) b)) (Q.add (Q.mul a (qi 9)) b)) (qi 26)) (Q.add (Q.mul (qi 26) (Q.sub a Q.one)) (Q.mul (qi 4) b))) ∧
    ((26 : Int) * 1 + 4 * 0 = 26 ∧ (26 : Int) * (-1) + 4 * 13 = 26 ∧ isort (seed.map fun s => 1 * s + 0) = isort seed ∧ isort (seed.map fun s => -1 * s + 13) = isort seed) ∧
    (gapsOf seed = [8, 11, 3, 3, 5, 8] ∧ iprod (gapsOf seed) = 31680 ∧ (31680 : Int) ^ 2 = 1003622400 ∧ (1003622400 : Int) = 2 ^ 12 * 3 ^ 4 * 5 ^ 2 * 11 ^ 2 ∧ (gapsOf seed).all (fun g => g != 0) = true) ∧
    (∀ c b : Q, Q.eq (deltaQ fun x => Q.add c (Q.mul b x)) Q.zero) ∧
    (defects = [0, 0, 48, 936, 13920, 188760, 2450448, 31032456, 386869440] ∧ (1 : Int) - 1 + 1 - 1 = 0 ∧ (144 : Int) - 16 + 1 - 81 = 48 ∧ (1728 : Int) - 64 + 1 - 729 = 936 ∧ (2 : Int) * 936 - 39 * 48 = 0 ∧ delta (fun x => 2 * x ^ 3 - 39 * x ^ 2) = 0) ∧
    (∀ a b c d : Q, Q.eq (deltaQ (cubicQ a b c d)) (Q.mul (qi 24) (Q.add (Q.mul (qi 2) c) (Q.mul (qi 39) d)))) ∧
    (∀ a b c d x : Q, Q.eq (cubicQ a b c d x) (Q.add (Q.add (Q.add a (Q.mul b x)) (Q.mul (Q.mul (qf 1 2) d) (Q.sub (Q.mul (qi 2) (Q.mul x (Q.mul x x))) (Q.mul (qi 39) (Q.mul x x))))) (Q.mul (Q.mul (qf 1 2) (Q.add (Q.mul (qi 2) c) (Q.mul (qi 39) d))) (Q.mul x x)))) ∧
    (∀ a b q : Q, ∀ h : Q → Q, Q.eq (deltaQ (balF a b q h)) Q.zero) ∧
    (plist = [4, 26, 242, 2522, 27554, 308906, 3521522, 40631162, 473093954] ∧ ∀ n : Fin 9, Q.eq (pq n) (qi (plist.getD n 0))) ∧
    (∀ n, Q.eq (pq (n + 4)) (Q.sub (Q.add (Q.sub (Q.mul (qi 26) (pq (n + 3))) (Q.mul (qi 217) (pq (n + 2)))) (Q.mul (qi 624) (pq (n + 1)))) (Q.mul (qi 432) (pq n)))) ∧
    (ptake 9 (pmul [1, -26, 217, -624, 432] plist) = [4, -78, 434, -624, 0, 0, 0, 0, 0] ∧ [1, -26, 217, -624, 432] = seedPoly.reverse) ∧
    (∀ n, Q.eq (dq (n + 4)) (Q.sub (Q.add (Q.sub (Q.mul (qi 26) (dq (n + 3))) (Q.mul (qi 217) (dq (n + 2)))) (Q.mul (qi 624) (dq (n + 1)))) (Q.mul (qi 432) (dq n)))) ∧
    (∀ n : Fin 9, Q.eq (dq n) (qi (defects.getD n 0))) ∧
    (ptake 9 (pmul [1, -26, 217, -624, 432] defects) = [0, 0, 48, -312, 0, 0, 0, 0, 0] ∧ pscale 24 (pmul [0, 0, 1] [2, -13]) = [0, 0, 48, -312] ∧ pmul (pmul [1, -1] [1, -4]) (pmul [1, -9] [1, -12]) = [1, -26, 217, -624, 432] ∧ (936 : Int) = 39 * 24 ∧ (48 : Int) = 2 * 24) ∧
    (∀ k, Q.eq (Dk k) (Q.add (Q.mul (qi 3) (Q.add (Q.add (Q.add (qpow (qi 1) k) (qpow (qi 4) k)) (qpow (qi 9) k)) (qpow (qi 12) k))) (Q.mul (qi 9) (qpow (qi 3) k)))) ∧
    ((3 : Int) * 4 + 9 = 21 ∧ (3 : Int) * 26 + 27 = 105 ∧ (3 : Int) * 242 + 81 = 807 ∧ (3 : Int) * 2522 + 243 = 7809 ∧ gPoly = pmul [-3, 1] seedPoly ∧ gPoly.reverse = pmul [1, -3] seedPoly.reverse ∧ [(3 : Int) - 1, 4 - 3, 9 - 3, 12 - 3] = [2, 1, 6, 9] ∧ (2 : Int) * 1 * 6 * 9 = 108 ∧ iprod (gapsOf five) ^ 2 = 11706251673600 ∧ (1003622400 : Int) * 108 ^ 2 = 11706251673600) ∧
    (isort dl = [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 9, 9, 9, 12, 12, 12] ∧ (isort dl).head? = some 1 ∧ (isort dl).getLast? = some 12 ∧ (12 : Int) - 1 = 11 ∧ (isort dl).getD 10 0 = 3 ∧ Q.eq (Q.div (qi 105) (qi 21)) (qi 5) ∧ (807 : Int) - 2 * 5 * 105 + 21 * 25 = 282 ∧ isum (dl.map fun v => (v - 5) * (v - 5)) = 282 ∧ Q.eq (Q.div (qi 282) (qi 21)) (qf 94 7) ∧ iprod dl = 1586874322944 ∧ (1586874322944 : Int) = 2 ^ 12 * 3 ^ 18 ∧ dl.foldr (fun v acc => pmul [-v, 1] acc) [1] = pmul (pmul seedPoly (pmul seedPoly seedPoly)) (pmul (pmul (pmul [-3, 1] [-3, 1]) (pmul [-3, 1] [-3, 1])) (pmul (pmul (pmul [-3, 1] [-3, 1]) (pmul [-3, 1] [-3, 1])) [-3, 1]))) ∧
    ((deg1 3).filter (fun p => decide (4 ≤ p.1)) = [(4, 5), (4, 6), (5, 6)] ∧ (deg1 3).filter (fun p => decide (p.1 ≤ 3)) = [(1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5)] ∧ ((deg1 3).filter fun p => decide (p.1 ≤ 3)).all (fun p => p.2 != p.1 + 3) = true ∧ 3 + 6 = 9 ∧ (deg1 3).length = 9) ∧
    (isort masterS = isort subSums ∧ masterS.length = 15 ∧ (idedup masterS).length = 14 ∧ isum masterS = 208 ∧ (208 : Int) = 16 * 13 ∧ isum (masterS.map fun s => s * s) = 3672 ∧ isum (masterS.map fun s => (s - 13) * (s - 13)) = 799 ∧ iprod masterS = 4174387176960000 ∧ (4174387176960000 : Int) = 2 ^ 12 * 3 ^ 4 * 5 ^ 4 * 7 ^ 2 * 11 * 13 ^ 3 * 17) ∧
    (pairs15.length = 105 ∧ (absDiffs.filter fun d => d == 0).length = 1 ∧ diffSet = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25] ∧ diffSet.length = 23 ∧ isum diffSet = 283 ∧ iprod diffSet = 2 ^ 22 * 3 ^ 10 * 5 ^ 6 * 7 ^ 3 * 11 ^ 2 * 13 * 17 ∧ isum absDiffs = 928) ∧
    (prodSet = [4, 5, 9, 10, 12, 13, 14, 16, 17, 20, 21, 22, 25, 26, 36, 40, 45, 48, 50, 52, 56, 60, 64, 65, 68, 70, 80, 84, 85, 88, 90, 100, 104, 105, 108, 110, 117, 120, 125, 126, 130, 140, 144, 153, 156, 160, 168, 169, 170, 182, 189, 192, 198, 204, 208, 210, 220, 221, 224, 225, 234, 238, 250, 252, 260, 264, 272, 273, 286, 294, 300, 308, 312, 325, 336, 338, 350, 352, 357, 364, 374, 400, 416, 425, 442, 462, 525, 546, 550, 572, 650] ∧ prodSet.length = 91 ∧ isum prodSet = 17300 ∧ iprod prodSet = 2 ^ 155 * 3 ^ 52 * 5 ^ 51 * 7 ^ 26 * 11 ^ 13 * 13 ^ 27 * 17 ^ 13) ∧
    ((idedup masterS).length = 14 ∧ gStar.length = 101 ∧ 14 + 23 + 91 = 128 ∧ (gStar.flatMap fun a => gStar.map fun b => (a, b)).length = 10201 ∧ 101 * 101 = 10201) ∧
    (xorTriples = fano ∧ fano.all (fun l => l.length == 3) = true ∧ (List.range 7).all (fun i => (fano.filter fun l => l.contains (i + 1)).length == 3) = true ∧ fanoPairs.all (fun p => (fano.filter fun l => l.contains p.1 && l.contains p.2).length == 1) = true ∧ fanoPairs.length = 21 ∧ 7 * 3 = 21 ∧ 7 * 6 / 2 = 21 ∧ bbt = madd (msc 2 idM) (mk7 fun _ _ => 1) ∧ detI 7 bbt = 576 ∧ (576 : Int) = 9 * 2 ^ 6 ∧ detI 7 fanoB = -24 ∧ (-24 : Int) * (-24) = 576) ∧
    (Q.eq (Q.div (Q.sub (qi 9) (qi 1)) (qi 1)) (qi 8) ∧ Q.eq (Q.div (qi 12) (qi 4)) (qi 3) ∧ Q.eq (Q.div (qi 12) (Q.add (qi 9) (qi 1))) (qf 6 5) ∧ Q.eq (Q.div (qi 9) (qi 1)) (qi 9) ∧ Q.eq (Q.div (Q.add (Q.add (Q.add (qi 12) (qi 4)) (qi 9)) (qi 1)) (qi 12)) (qf 13 6) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div (d2 pO pA) (d2 pO pMa)) ∧ Q.eq (Q.div (qi 4) (Q.div (qi 12) (qi 4))) (qf 4 3)) ∧
    (isort allSums = [0, 1, 4, 5, 9, 10, 12, 13, 13, 14, 16, 17, 21, 22, 25, 26] ∧ allSums.length = 16 ∧ isort (allSums.map fun s => s - 13) = [-13, -12, -9, -8, -4, -3, -1, 0, 0, 1, 3, 4, 8, 9, 12, 13] ∧ isort (allSums.map fun s => 13 - s) = isort (allSums.map fun s => s - 13) ∧ allSums.foldr (fun s acc => padd (pmon s.toNat) acc) [] = bigF ∧ bigF.length = 27) ∧
    (pmul (onePlus 1) (padd [1] (pscale (-1) (pmon 1))) = padd [1] (pscale (-1) (pmon 2)) ∧ pmul (onePlus 4) (padd [1] (pscale (-1) (pmon 4))) = padd [1] (pscale (-1) (pmon 8)) ∧ pmul (onePlus 9) (padd [1] (pscale (-1) (pmon 9))) = padd [1] (pscale (-1) (pmon 18)) ∧ pmul (onePlus 12) (padd [1] (pscale (-1) (pmon 12))) = padd [1] (pscale (-1) (pmon 24)) ∧ (List.range 73).filter (fun m => decide (0 < m) && m % 2 == 0 && m % 8 == 0 && m % 6 == 0 && m % 18 == 0 && m % 24 == 0) = [72]) ∧
    (qClasses = 4571) ∧
    (rowCount (fun a b => firstRep a b && hasRatio subQuots (a, b)) = 171 ∧ (4571 : Nat) - 171 = 4400) ∧
    (tsort tally = [(1, 2912), (2, 876), (3, 296), (4, 124), (5, 72), (6, 46), (7, 20), (8, 12), (9, 18), (10, 8), (11, 2), (12, 36), (13, 36), (14, 34), (15, 16), (16, 10), (17, 16), (18, 8), (19, 4), (20, 6), (21, 2), (25, 4), (27, 2), (30, 4), (31, 4), (44, 2), (101, 1)] ∧ nsum (tally.map fun x => x.1 * x.2) = 10201 ∧ multOf 13 13 = 101) ∧
    (rowCount (fun a b => firstRep a b && inG b && inG a) = 4571) ∧
    (rowProd (fun a _ => a) = rowProd (fun _ b => b)) ∧
    (allProd (fun a _ => a) = allProd (fun _ b => b)) ∧
    (∀ f : Nat → Q, Q.le Q.zero (qform f)) ∧
    (∀ f : Nat → Q, decide (Q.eq (qform f) Q.zero) = decide (∀ i : Fin 7, Q.eq (f i) (f 0))) ∧
    (∀ x : Q, Q.eq (Q.mul (Q.sub Q.one x) (Q.sub Q.one (Q.recip (Q.recip (Q.sub Q.one x))))) (Q.mul (Q.sub Q.one x) x)) ∧
    (∀ x : Q, Q.eq (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.recip (Q.sub Q.one (Q.recip (Q.mul x (Q.recip (Q.sub x Q.one))))))) (Q.mul (Q.mul x (Q.sub Q.one x)) x)) ∧
    ((0 : Int) * (-1) - (-1) * 1 = 1 ∧ lrot (lrot (lrot (1, 0))) = (1, 0) ∧ lrot (lrot (lrot (0, 1))) = (0, 1) ∧ iprod (List.replicate 7 1) = 1) ∧
    (∀ a b : Nat, decide (a * b = 1) = decide (a = 1 ∧ b = 1)) ∧
    (ptake 7 (pmul [1, -5, 4] [0, 15, 51, 195, 771, 3075, 12291]) = [0, 15, -24, 0, 0, 0, 0]) ∧
    (Q.eq triTotal (qf 1575 16)) ∧
    (Q.eq (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qi 8) (qi 3)) (qf 6 5)) (qi 9)) (qf 13 6)) (qi 2)) (qf 4 3)) (qf 7488 5)) ∧
    (Q.eq sR2 (qi 4) ∧ Q.eq sr2 (qi 1) ∧ Q.eq sa2 (qi 12) ∧ Q.eq sm2 (qi 9) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ Q.eq (Q.mul (qi 3) (qi 3)) (Q.div sm2 sr2) ∧ Q.eq (Q.div sa2 sR2) (qi 3) ∧ Q.eq (Q.div sR2 (Q.div sa2 (qi 4))) (qf 4 3)) ∧
    (Pt.eq (padd3 (psub pA pO) (psub pB pO) (psub pC pO)) (pt 0 0) ∧ Pt.eq (turn (turn (turn pA))) pA ∧ Pt.eq (psub pMa pO) (pscl (qf (-1) 2) (psub pA pO))) ∧
    (Pt.eq (turn pO) pO ∧ Pt.eq (padd3 pA pB pC) (pt 0 0) ∧ (∀ i : Fin 7, Q.eq (xi i) Q.zero)) ∧
    (Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one ∧ iprod (List.replicate 7 1) = 1) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ 2 ^ 3 - 1 = 7) ∧
    (Q.eq (Q.mul (qi 3) (qi 3)) (Q.div sm2 sr2) ∧ Q.eq (Q.div sa2 sR2) (qi 3) ∧ [pA, pB, pC].length = 3 ∧ Pt.eq (turn (turn (turn pB))) pB ∧ fano.all (fun l => l.length == 3) = true) ∧
    (Q.eq (Q.mul (qf 1 2) (qf 1 2)) (Q.div sr2 sR2) ∧ Q.eq (Q.mul (qf 1 2) (qf 1 2)) (Q.div (d2 pO pMa) (d2 pO pA))) ∧
    (Pt.eq (psub pMa pO) (pscl (qf (-1) 2) (psub pA pO)) ∧ Q.eq (dlt pMa pO pA) Q.zero ∧ Q.eq (Q.add (qi 1) (qi (-1))) Q.zero) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ Q.eq (Q.div sR2 sr2) (qi 4) ∧ Ph.eq phi (Ph.add Ph.one phiInv) ∧ Ph.eq (Ph.mul phi phiInv) (Ph.mul Ph.one Ph.one)) ∧
    ((∀ p : Pt, Pt.eq (turn (turn (turn p))) p) ∧ Q.eq (Q.mul (qi 2) (Q.mul (qi 2) (qi 1))) (qi 4)) ∧
    (Q.eq (Q.div sR2 (Q.mul (qi 2) sr2)) (qi 2) ∧ Ex2.eq (emul (Q.div sR2 (Q.mul (qi 2) sr2)) ⟨Q.zero, Q.one⟩ ⟨Q.zero, Q.one⟩) ⟨qi 2, Q.zero⟩) ∧
    (Q.eq (Q.div sa2 sR2) (qi 3) ∧ Ex2.eq (emul (Q.div sa2 sR2) ⟨Q.zero, Q.one⟩ ⟨Q.zero, Q.one⟩) ⟨qi 3, Q.zero⟩) ∧
    (Ph.eq (Ph.sub (Ph.mul (phc (qi 2)) phi) Ph.one) (Ph.add phi phiInv) ∧ Ph.eq (Ph.mul (Ph.sub (Ph.mul (phc (qi 2)) phi) Ph.one) (Ph.sub (Ph.mul (phc (qi 2)) phi) Ph.one)) (phc (qi 5))) ∧
    (Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one)) ∧
    (Ex2.eq (emul (Q.div sR2 (Q.mul (qi 2) sr2)) ⟨Q.one, Q.one⟩ ⟨Q.one, Q.one⟩) (eadd (emul (Q.div sR2 (Q.mul (qi 2) sr2)) ⟨qi 2, Q.zero⟩ ⟨Q.one, Q.one⟩) ⟨Q.one, Q.zero⟩) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    ((2 : Int) * 2 * 2 = 8 ∧ Q.eq (Q.div sR2 (Q.mul (qi 2) sr2)) (qi 2)) ∧
    (Q.eq (Q.div sa2 sR2) (qi 3) ∧ (3 : Int) * 3 * 3 = 27) ∧
    (Q.eq (Q.div sa2 sr2) (qi 12) ∧ (2 : Int) ^ 12 = 4096) ∧
    ([-1, 0, -1, 1] = [(-1 : Int), 0, -1, 1] ∧ Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one)) ∧
    ((∀ p : Pt, Pt.eq (padd3 (turn (turn p)) (turn p) p) (pt 0 0)) ∧ Ex2.eq (emul (qi (-1)) ⟨Q.zero, Q.one⟩ ⟨Q.zero, Q.one⟩) ⟨qi (-1), Q.zero⟩) ∧
    (Q.eq (Q.div sR2 sr2) (qi 4) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (qi 4) ∧ [(2 : Int), 0, -4, 0, 1] = [2, 0, -4, 0, 1]) ∧
    (Q.eq (Q.mul (qf 1 2) (qf 1 2)) (Q.div sr2 sR2)) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ nfib 5 = 5 ∧ Ph.eq (phpow 5) (Ph.add (Ph.mul (phc (qi 5)) phi) (phc (qi 3)))) ∧
    (Q.eq (qpow (Q.add Q.one (qf 1 3)) 3) (qf 64 27) ∧ Q.eq (Q.mul (qi 3) (qi 3)) sm2 ∧ Q.eq (Q.div (qpow sR2 3) (qpow (qi 3) 3)) (qf 64 27)) ∧
    (Q.eq (Q.add (Q.sub Q.one (qf 1 2)) (qf 1 3)) (qf 5 6) ∧ nfib 5 = 5 ∧ 2 * 3 = 6) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 4)) (qf 1 27)) (qf 139 108)) ∧
    (Q.eq (d2 pO pA) (d2 pO pB) ∧ Q.eq (d2 pO pB) (d2 pO pC)) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 4)) (qf 1 9)) (qf 49 36) ∧ (49 : Int) = 7 ^ 2 ∧ (36 : Int) = (2 * 3) ^ 2) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 2)) (qf 1 3)) (qf 11 6)) ∧
    (Q.eq (qf 1 7) (Q.div Q.one (qi (2 ^ 3 - 1))) ∧ Q.eq (Q.add (Q.add Q.one (qf 1 3)) (qf 1 7)) (qf 31 21)) ∧
    (Q.eq (Q.div sR2 (Q.mul (qi 2) sr2)) (qi 2)) ∧
    (Ph.eq (Ph.mul phiInv (Ph.add phiInv Ph.one)) Ph.one) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 8)) (qf 1 27)) (qf 251 216)) ∧
    (Q.eq (d2 pO pA) (d2 pO pB) ∧ Q.eq (d2 pO pA) (d2 pO pC) ∧ Q.eq (Q.sub (d2 pO pA) (d2 pO pB)) Q.zero) ∧
    ((∀ i : Fin 7, Q.eq (xi i) Q.zero)) ∧
    (Q.eq (Q.mul (qf 1 2) (Q.add (qi 2) (qi 1))) (qf 3 2) ∧ Q.eq (Q.div (qi 3) (qi 2)) (qf 3 2) ∧ Q.eq (Q.mul (qi 2) (qi 1)) (qi 2) ∧ Q.eq (Q.mul (qi 3) (qi 3)) sm2 ∧ Q.eq (Q.mul (qi 2) (qi 2)) sR2) ∧
    (Q.eq (Q.div sR2 (Q.div sa2 (qi 4))) (qf 4 3)) ∧
    (Q.eq (Q.add (Q.add (qf 1 10) (qf 1 100)) (qf 1 1000000)) (qf 110001 1000000)) ∧
    (Ph.eq phi (Ph.add Ph.one phiInv) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (Q.eq (Q.div sa2 sR2) (qi 3)) ∧
    ((1 : Int) * 2 ^ 2 * 3 ^ 3 = 108 ∧ Q.eq (Q.div (Q.mul sa2 sm2) (Q.mul sr2 sr2)) (qi 108) ∧ (12 : Int) * 9 = 108) ∧
    (Q.eq (Q.add (Q.sub Q.one (qf 1 9)) (qf 1 25)) (qf 209 225)) ∧
    (Pt.eq (turn pO) pO ∧ Pt.eq (turn (turn pO)) pO) ∧
    (Q.eq (Q.add (Q.add (qf 1 2) (qf 1 3)) (qf 1 7)) (qf 41 42)) ∧
    (Q.eq (d2 pO pA) (d2 pO pB) ∧ Q.eq (d2 pO pB) (d2 pO pC) ∧ Q.eq (d2 pO pMa) (d2 pO pMb)) ∧
    (Q.eq (Q.add (Q.sub (Q.div Q.one (qi (2 - 1))) (Q.div Q.one (qi (3 - 1)))) (Q.div Q.one (qi (7 - 1)))) (qf 2 3) ∧ Q.eq (Q.mul (qf 2 3) (qf 2 3)) (Q.div sR2 sm2)) ∧
    (Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one) ∧
    (Q.eq (Q.div Q.one (qf 49 36)) (qf 36 49) ∧ (36 : Int) = (2 * 3) ^ 2 ∧ (49 : Int) = 7 ^ 2) ∧
    ((2 : Int) ^ 2 = 4 ∧ Q.eq (Q.div sR2 sr2) (qi 4)) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 9)) (qf 1 25)) (qf 259 225)) ∧
    (Ph.eq (Ph.mul phiInv phiInv) (Ph.sub (phc (qi 2)) phi)) ∧
    (Q.eq sa2 (qi 12) ∧ Q.eq sR2 (qi 4) ∧ Q.eq sr2 (qi 1)) ∧
    (1 * 1 + 1 * 1 + 1 * 1 = 3 ∧ lsq (1, -1) = 3 ∧ Q.eq (Q.div sa2 sR2) (qi 3)) ∧
    (Q.eq (Q.div (qf 49 36) (qi 2)) (qf 49 72)) ∧
    (Q.eq (angCos2 pA pB pC) (qf 1 4) ∧ Q.eq (angCos2 pB pC pA) (qf 1 4) ∧ Q.eq (angCos2 pC pA pB) (qf 1 4)) ∧
    (Q.eq (dlt pA pO pMa) Q.zero ∧ Q.eq (Q.div (d2 pA pO) (d2 pO pMa)) (Q.mul (qi 2) (qi 2))) ∧
    ([(-1 : Int), -1, -1, 1] = [-1, -1, -1, 1] ∧ (∀ n, Ph.eq (phpow (n + 1)) ⟨qfib n, qfib (n + 1)⟩)) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 2)) (qf 1 3)) (qf 11 6)) ∧
    (((List.range 8).filter fun v => v != 0).length = 7) ∧
    (Q.eq (Q.add (qf 1 5) (qf 1 7)) (qf 12 35) ∧ Q.eq (Q.div sa2 sr2) (qi 12) ∧ nfib 5 * 7 = 35) ∧
    (Q.eq (Q.mul (Q.mul (qf 3 4) (qf 15 16)) (qf 35 36)) (qf 175 256) ∧ Q.eq (Q.div (qi (3 * 1)) (qi (2 ^ 2))) (qf 3 4) ∧ Q.eq (Q.div (qi (5 * 3)) (qi (4 ^ 2))) (qf 15 16) ∧ Q.eq (Q.div (qi (7 * 5)) (qi (6 ^ 2))) (qf 35 36)) ∧
    ([(-1 : Int), -1, 0, 1] = [-1, -1, 0, 1] ∧ Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one)) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (Ph.eq (Ph.mul (Ph.mul phi phi) (Ph.mul phiInv phiInv)) Ph.one) ∧
    (Q.eq (Q.add (Q.add (Q.add (Q.mul (qi 0) (qf 1 2)) (qf 1 4)) (qf 1 8)) (Q.mul (qi 0) (qf 1 16))) (qf 3 8) ∧ Q.eq (qf 3 8) (Q.div (qi 3) (qpow (qi 2) 3)) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (fano.length = 7) ∧
    ((∀ p : Pt, Pt.eq (turn (turn (turn p))) p) ∧ Pt.eq (turn pA) pB) ∧
    ([pA, pB, pC].length + [pMa, pMb, pMc].length + [pO].length = 7) ∧
    (1 * 1000 + 2 * 100 + 3 * 10 + 7 = 1237) ∧
    (Ph.eq phiInv (Ph.sub phi Ph.one) ∧ Ph.eq (Ph.sub (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one) Ph.zero) ∧
    (Ph.eq phi (Ph.add Ph.one phiInv) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one) ∧
    (Ph.eq (phpow 6) ⟨qfib 5, qfib 6⟩ ∧ Ph.eq (phpow 7) ⟨qfib 6, qfib 7⟩) ∧
    ((∀ n, Ph.eq (phpow (n + 1)) ⟨qfib n, qfib (n + 1)⟩)) ∧
    (isort (rad.filter fun v => v != 0) = [1, 1, 1, 4, 4, 4] ∧ rad.getD 0 1 = 0 ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    ([(2 : Int), 3, 5, 7] = [2, 3, 5, 7] ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ Q.eq (Q.div sa2 sR2) (qi 3) ∧ (9 : Int) - 4 = 5 ∧ fano.length = 7) ∧
    ([pA, pB, pC].length = 3) ∧
    (Ph.eq (Ph.sub (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one) Ph.zero) ∧
    (Q.eq (Q.over 3 4) (Q.div (qi 3) (qi 5))) ∧
    ((∀ i : Fin 7, Q.eq (xi i) Q.zero)) ∧
    (Q.eq (Q.div sa2 sR2) (qi 3)) ∧
    (Q.eq (Q.div (Q.sub Q.one (qf 1 3)) (qf 1 3)) (qi 2) ∧ Q.eq (Q.mul (qf 1 3) (qf 1 3)) (Q.div sr2 sm2) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (Q.eq (Q.mul (Q.mul (Q.sub Q.one (qf 1 2)) (Q.sub Q.one (qf 1 6))) (Q.sub Q.one (qf 1 42))) (qf 205 504) ∧ Q.eq (Q.mul (Q.mul (qf 1 2) (qf 5 6)) (qf 41 42)) (qf 205 504)) ∧
    ((List.range 11).all (fun n => decide (n < 3) || nfib (n + 1) % nfib n == nfib (n - 1)) = true) ∧
    (2 ^ 3 - 1 = 7) ∧
    (Ph.eq phi (Ph.add Ph.one phiInv)) ∧
    (Ph.eq (Ph.mul phiInv phi) Ph.one ∧ Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one) ∧
    (Q.eq (Q.mul (qf 4 3) (Q.mul (qf 4 3) (qf 4 3))) (qf 64 27) ∧ Q.eq (Q.div sR2 (Q.div sa2 (qi 4))) (qf 4 3)) ∧
    (3 + 3 + 1 = 7) ∧
    (((subs [1, 2, 3]).filter fun s => s != []).length = 7 ∧ 2 ^ 3 - 1 = 7) ∧
    (Q.eq sa2 (qi 12) ∧ Q.eq sR2 (qi 4) ∧ Q.eq sr2 (qi 1) ∧ Q.eq sm2 (qi 9)) ∧
    (2 * 3 * 7 = 42) ∧
    (Q.eq (Q.add (Q.add (qf 1 2) (qf 1 4)) (Q.mul (qi 0) (qf 1 8))) (qf 3 4) ∧ Q.eq (Q.div (Q.div sa2 (qi 4)) sR2) (qf 3 4)) ∧
    (Q.eq (Q.add (Q.add (Q.div Q.one (qfib 1)) (Q.div Q.one (qfib 2))) (Q.div Q.one (qfib 3))) (qf 5 2) ∧ nfib 5 = 5) ∧
    (Q.eq (qsum ((List.range 7).map fun i => Q.mul (xi i) (xi i))) Q.zero) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (Q.eq (Q.div sR2 sr2) (qi 4) ∧ Q.eq (Q.div sm2 sr2) (qi 9)) ∧
    ((∀ i : Fin 7, Q.eq (xi i) Q.zero)) ∧
    (Ph.eq (Ph.sub (Ph.mul (phc (qi 2)) phi) Ph.one) (Ph.add phi phiInv)) ∧
    ([12, 4, 1, 9].all (fun v => dl.contains v) = true) ∧
    (Q.eq (d2 pO pA) (d2 pO pB)) ∧
    (1 * (1 * 2) * (1 * 2 * 3) = 12 ∧ Q.eq (Q.div sa2 sr2) (qi 12)) ∧
    (fano.length = 7 ∧ fano.all (fun l => l.length == 3) = true ∧ fanoPairs.length = 21) ∧
    (Q.eq (Q.add (Q.add (qf 1 2) (qf 1 4)) (qf 1 16)) (qf 13 16)) ∧
    (fano.length = 7 ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (fanoB.length = 7 ∧ fanoPairs.length = 21) ∧
    (Ph.eq (Ph.sub (Ph.sub (Ph.mul phi phi) phi) Ph.one) Ph.zero) ∧
    ((∀ n, ∀ i : Fin 7, lrot (lrot (lrot (seven n i))) = seven n i) ∧ lrot (2, 0) = (0, 2)) ∧
    ((List.range 8).all (fun d => decide (d ≤ 1) || !(2 % d == 0 && 3 % d == 0 && 7 % d == 0)) = true) ∧
    ([nfib 1, nfib 3, nfib 4, nfib 5] = [1, 2, 3, 5] ∧ fano.length = 7) ∧
    ((∀ n, Ph.eq (phpow (n + 1)) ⟨qfib n, qfib (n + 1)⟩)) ∧
    (Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one) ∧
    (sigmaN 12 = 28 ∧ 28 = 4 * 7 ∧ Q.eq sR2 (qi 4)) ∧
    ((∀ i : Fin 7, Q.eq (xi i) Q.zero)) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ Q.eq (Q.mul (qi 3) (qi 3)) (Q.div sm2 sr2)) ∧
    ((1 : Int) ^ 1 - 1 = 0 ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ Q.eq (Q.mul (qi 3) (qi 3)) (Q.div sm2 sr2)) ∧
    (Q.eq (Q.add (Q.add (Q.add (qf 1 4) (qf 1 8)) (qf 1 32)) (qf 1 128)) (qf 53 128)) ∧
    ((1 : Int) ^ 4 * 2 ^ 2 * 3 ^ 1 = 12 ∧ Q.eq (Q.div sa2 sr2) (qi 12)) ∧
    ((1 + 1) ^ 2 = 4 ∧ Q.eq (Q.div sR2 sr2) (qi 4)) ∧
    (Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (iprod (List.replicate 7 1) = 1) ∧
    (Q.eq (Q.add Q.one (qf 1 2)) (qf 3 2) ∧ Q.eq (Q.div (qi 3) (qi 2)) (qf 3 2) ∧ Q.eq (Q.add (Q.add Q.one (qf 1 2)) (qf 1 3)) (qf 11 6)) ∧
    (Q.eq (Q.mul (qf 1 2) (qf 1 2)) (Q.div sr2 sR2) ∧ Q.eq (qf (-1) 12) (Q.neg (Q.div sr2 sa2)) ∧ Q.eq (qf 1 24) (qf 1 24)) ∧
    (Q.eq (Q.mul (qf (-1) 2) (qf (-1) 2)) (Q.div sr2 sR2) ∧ Q.eq (qf 1 6) (Q.div Q.one (qi (2 * 3)))) ∧
    (Pt.eq (turn pA) pB ∧ Pt.eq (turn pB) pC ∧ Pt.eq (turn pC) pA ∧ Pt.eq (padd3 pA pB pC) (pt 0 0)) ∧
    (Q.eq (Q.div sR2 (Q.div sa2 (qi 4))) (qf 4 3)) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 1 4)) (qf 1 9)) (qf 49 36) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2)) ∧
    (Q.eq (Q.div sa2 sR2) (qi 3) ∧ Q.eq (Q.div sR2 sr2) (qi 4)) ∧
    (Q.eq (Q.add (qf 1 5) (qf 1 7)) (qf 12 35)) ∧
    (1 * 16 + 1 * 8 + 0 * 4 + 1 * 2 + 1 * 1 = 27 ∧ 3 * 3 * 3 = 27) ∧
    (Q.eq (Q.sub (Q.div sm2 sr2) (Q.div (Q.div sR2 sr2) Q.one)) (qi 5) ∧ Ph.eq (Ph.mul (Ph.sub (Ph.mul (phc (qi 2)) phi) Ph.one) (Ph.sub (Ph.mul (phc (qi 2)) phi) Ph.one)) (phc (qi 5))) ∧
    (Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one) ∧
    (Q.eq (Q.div Q.one (Q.mul (qi 2) (qpow (qi 3) 2))) (qf 1 18)) ∧
    (Q.eq (Q.mul (qi 4) (Q.div sr2 sR2)) Q.one ∧ Q.eq (Q.div sa2 sR2) (qi 3) ∧ Q.eq (Q.mul (qi 2) (qi 2)) (Q.div sR2 sr2) ∧ Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one) ∧ Ph.eq (Ph.add (Ph.sub (Ph.mul (Ph.add phi Ph.one) (Ph.add phi Ph.one)) (Ph.mul (phc (qi 3)) (Ph.add phi Ph.one))) Ph.one) Ph.zero ∧ Ph.eq (Ph.add (Ph.sub (Ph.mul (Ph.add phi (phc (qi 2))) (Ph.add phi (phc (qi 2)))) (Ph.mul (phc (qi 5)) (Ph.add phi (phc (qi 2))))) (phc (qi 5))) Ph.zero) ∧
    (Q.eq (Q.add (Q.add Q.one (qf 3 2)) (qf 11 6)) (qf 13 3) ∧ nfib 7 = 13) ∧
    (Q.eq (Q.div sa2 sR2) (qi 3) ∧ Q.eq (angCos2 pA pO pB) (qf 3 4)) ∧
    (Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one) ∧ (List.range 6).all (fun k => decide (Ex2.eq (epow (qi 2) ⟨Q.one, Q.one⟩ (k + 1)) (eadd (emul (qi 2) ⟨qi (pell (k + 1)), Q.zero⟩ ⟨Q.one, Q.one⟩) ⟨qi (pell k), Q.zero⟩))) = true ∧ (List.range 6).map pell = [0, 1, 2, 5, 12, 29]) ∧
    (Q.eq (Q.div sm2 sr2) (qi 9) ∧ Q.eq (Q.div sR2 sr2) (qi 4) ∧ (1 : Int) * 4 * 27 = 108 ∧ (12 : Int) * 9 = 108 ∧ (1 : Int) * 4 * 3 = 12 ∧ 27 = 3 * 3 * 3 ∧ nfib 7 = 13) ∧
    (2 ^ 3 - 1 = 7 ∧ iprod (List.replicate 7 1) = 1 ∧ (∀ i : Fin 7, Q.eq (xi i) Q.zero) ∧ fanoPairs.length = 21) ∧
    (Ph.eq (phpow 1) (Ph.add (Ph.mul (phc (qi 1)) phi) (phc (qi 0))) ∧ Ph.eq (phpow 2) (Ph.add (Ph.mul (phc (qi 1)) phi) (phc (qi 1))) ∧ Ph.eq (phpow 3) (Ph.add (Ph.mul (phc (qi 2)) phi) (phc (qi 1))) ∧ Ph.eq (phpow 4) (Ph.add (Ph.mul (phc (qi 3)) phi) (phc (qi 2))) ∧ Ph.eq (phpow 5) (Ph.add (Ph.mul (phc (qi 5)) phi) (phc (qi 3)))) ∧
    (Q.eq sa2 (qi 12) ∧ Q.eq sR2 (qi 4) ∧ Q.eq sr2 (qi 1) ∧ Q.eq sm2 (qi 9) ∧ Q.eq (Q.div sR2 (Q.div sa2 (qi 4))) (qf 4 3) ∧ Q.eq (qpow (qf 4 3) 3) (qf 64 27) ∧ Q.eq (Q.div sR2 (Q.mul (qi 2) sr2)) (qi 2)) ∧
    (Q.eq (Q.add (qf 23129 100000) (qf 76871 100000)) Q.one) ∧
    (Ph.eq (Ph.mul (Ph.sub (Ph.add phi phi) Ph.one) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 5)) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧ Ph.eq (Ph.mul (Ph.add Ph.one (Ph.sub (Ph.add phi phi) Ph.one)) phiInv) (phc (qi 2)) ∧ Ph.eq (Ph.mul (phc (qi 2)) phiInv) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) ∧
    (∀ (α K : Type) (ip : α → α → K) (cj : K → K) (O : α → α), (∀ x y, ip x y = cj (ip y x)) → (∀ x y, ip (O x) y = ip x (O y)) → ∀ x, ip x (O x) = cj (ip x (O x))) ∧
    (∀ y : Pt, Q.eq (dot (⟨Q.zero, Q.zero⟩ : Pt) y) Q.zero) ∧
    (pos49.all (fun p => decide (Q.le Q.zero (d2 (loc p.1) (loc p.2))) && ((decide (Q.eq (d2 (loc p.1) (loc p.2)) Q.zero)) == (p.1 == p.2))) = true) ∧
    (∀ p q : Pt, Q.eq (dot ((fun r : Pt => r) p) q) (dot p ((fun r : Pt => r) q)) ∧ Q.eq (dot p ((fun r : Pt => r) p)) (dot p p)) ∧
    ((∀ p q : Pt, Q.eq (dot (turn p) (turn q)) (dot p q)) ∧ (∀ p q : Pt, Q.eq (dot ⟨Q.neg p.x, Q.neg p.y⟩ ⟨Q.neg q.x, Q.neg q.y⟩) (dot p q)) ∧ (∀ p q : Pt, Pt.eq (turn ⟨Q.add p.x q.x, Q.add p.y q.y⟩) ⟨Q.add (turn p).x (turn q).x, Q.add (turn p).y (turn q).y⟩) ∧ (List.range 7).all (fun i => decide (Pt.eq ⟨Q.neg (loc i).x, Q.neg (loc i).y⟩ (loc i)) == (i == 0)) = true) ∧
    ((List.range 3).all (fun k => decide (Pt.eq (rep k pA) (loc (k + 1)))) = true ∧ (List.range 3).all (fun k => decide (Pt.eq (rep k pMa) (loc (k + 4)))) = true ∧ (List.range 3).all (fun k => decide (Q.eq (d2 pO (rep k pA)) (d2 pO pA))) = true) ∧
    (Pt.eq (([] : List Pt).foldl (fun a b => (⟨Q.add a.x b.x, Q.add a.y b.y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt) ∧ Q.eq (qsum []) Q.zero) ∧
    ((List.range 6).all (fun k => decide (Q.eq (Q.add (Q.mul (Q.div (dot (loc (k + 1)) ⟨Q.one, Q.zero⟩) (dot (loc (k + 1)) (loc (k + 1)))) (loc (k + 1)).x) (Q.mul (Q.div (dot (loc (k + 1)) ⟨Q.zero, Q.one⟩) (dot (loc (k + 1)) (loc (k + 1)))) (loc (k + 1)).y)) Q.one)) = true) ∧
    ((∀ p : Pt, Pt.eq (pscl Q.zero p) (⟨Q.zero, Q.zero⟩ : Pt)) ∧ (∀ t : Q, Q.eq (Q.add (Q.sub (Q.mul (Q.sub (Q.mul (t) (t)) (Q.one)) (Q.sub (Q.mul (t) (t)) (Q.one))) (Q.mul (Q.sub (Q.mul (t) (t)) (Q.one)) (Q.sub (Q.mul (t) (t)) (Q.add (t) (t))))) (Q.mul (Q.sub (Q.mul (t) (t)) (Q.add (t) (t))) (Q.sub (Q.mul (t) (t)) (Q.add (t) (t))))) (Q.mul (Q.add (Q.sub (Q.mul (t) (t)) (t)) (Q.one)) (Q.add (Q.sub (Q.mul (t) (t)) (t)) (Q.one))))) ∧
    (¬ Pt.eq pA pB ∧ ¬ Pt.eq pB pC ∧ ¬ Pt.eq pC pA ∧ Q.eq (d2 pA pB) (d2 pB pC) ∧ Q.eq (d2 pB pC) (d2 pC pA)) ∧
    ((List.range 3).all (fun k => decide (Pt.eq (rep k pA) (loc (k + 1)))) = true) ∧
    ((List.range 7).all (fun i => decide (Q.eq (qsum (((List.range 7).filter (fun j => !decide (Q.eq (kern i j) Q.zero))).map (fun j => kern i j))) Q.one)) = true) ∧
    (∀ p q a b c : Q, Q.eq (Q.mul (Q.add (p) (q)) (Q.add (Q.mul (p) (Q.mul (Q.sub (a) (c)) (Q.sub (a) (c)))) (Q.mul (q) (Q.mul (Q.sub (b) (c)) (Q.sub (b) (c)))))) (Q.add (Q.mul (Q.mul (p) (q)) (Q.mul (Q.sub (a) (b)) (Q.sub (a) (b)))) (Q.mul (Q.sub (Q.mul (Q.add (p) (q)) (c)) (Q.add (Q.mul (p) (a)) (Q.mul (q) (b)))) (Q.sub (Q.mul (Q.add (p) (q)) (c)) (Q.add (Q.mul (p) (a)) (Q.mul (q) (b))))))) ∧
    ((List.range 7).all (fun i => decide (Q.eq (qsum ((List.range 7).map fun j => Q.mul (kern i j) (Q.mul (Q.sub (qi (tbl i j)) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j))))) (Q.sub (qi (tbl i j)) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j)))))))) (Q.sub (qsum ((List.range 7).map fun j => Q.mul (kern i j) (Q.mul (qi (tbl i j)) (qi (tbl i j))))) (Q.mul (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j)))) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j))))))) && decide (Q.le (Q.sub (qsum ((List.range 7).map fun j => Q.mul (kern i j) (Q.mul (qi (tbl i j)) (qi (tbl i j))))) (Q.mul (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j)))) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j)))))) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (Q.mul (qi (tbl i j)) (qi (tbl i j)))))) && decide (Q.le (qsum ((List.range 7).map fun j => Q.mul (kern i j) (Q.mul (qi (tbl i j)) (qi (tbl i j))))) (Q.mul (qi 12) (qi 12)))) = true) ∧
    (∀ (σ : Type) (f : σ → σ) (n : Nat) (a b : σ), a = b → Nat.repeat f n a = Nat.repeat f n b) ∧
    ((List.range 27).all (fun code => (List.range 3).all (fun s => (List.range 4).any (fun i => (List.range 4).any (fun j => decide (i < j) && (Nat.repeat (fun x => ap [code % 3, code / 3 % 3, code / 9 % 3] x) i s == Nat.repeat (fun x => ap [code % 3, code / 3 % 3, code / 9 % 3] x) j s))))) = true) ∧
    ((List.range 16).all (fun m => decide (((1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) + (1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int)) + (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) - (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int))) * ((1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) + (1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int)) + (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) - (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int))) ≤ 4)) = true ∧ Q.eq (Q.mul (qi 16) (Q.inv 1)) (qi 8) ∧ (4 : Int) < 8) ∧
    (∀ (α K : Type) (ip : α → α → K) (f g : α → α), (∀ x y, ip (f x) (f y) = ip x y) → (∀ x y, ip (g x) (g y) = ip x y) → ∀ x y, ip (g (f x)) (g (f y)) = ip x y) ∧
    (∀ (α β : Type) (b₀ : β) (L : α → Prop) (D : α → Bool), (∀ x, D x = true ↔ L x) → ∀ x, (∃ c : β, (fun (y : α) (_ : β) => D y) x c = true) ↔ L x) ∧
    (∀ (F : Type) (R : List F → F → Prop) (X : F → Prop) (φ : F), X φ → Cn R X φ) ∧
    (∀ (F : Type) (R : List F → F → Prop) (X : F → Prop) (φ : F), Cn R (Cn R X) φ ↔ Cn R X φ) ∧
    (functional (graphOf turn) = true ∧ functional (symRel (deg1 3)) = false ∧ functional ((List.range 7).map fun i => (i, (loc i).x.den)) = true) ∧
    (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.neg (w.getD 0 Q.zero)) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.neg (w.getD 0 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero))) ∧
    ((List.range 7).all (fun i => decide (Q.le (qi (((List.range 7).filter (fun j => !decide (Q.eq (kern i j) Q.zero))).foldl (fun a j => min a (tbl i j)) 12)) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j)))))) = true) ∧
    (∀ ax ay bx by m : Q, Q.eq (Q.sub (Q.add (Q.sub (Q.mul (Q.neg (by)) (Q.neg (by))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (by)) (Q.sub (bx) (by))) (Q.mul (Q.sub (bx) (by)) (Q.neg (by)))))) (Q.mul (Q.sub (bx) (by)) (Q.sub (bx) (by)))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (Q.neg (ay)) (Q.neg (ay))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (ay)) (Q.sub (ax) (ay))) (Q.mul (Q.sub (ax) (ay)) (Q.neg (ay)))))) (Q.mul (Q.sub (ax) (ay)) (Q.sub (ax) (ay)))))) (Q.sub (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay)))))) ∧
    ((List.range 7).all (fun i => decide (Pt.eq (rep 3 (loc i)) (loc i))) = true ∧ ¬ Pt.eq (turn pA) pA ∧ ¬ Pt.eq (rep 2 pA) pA ∧ (List.range 4).all (fun a => (List.range 4).all fun b => (List.range 7).all fun i => decide (Pt.eq (rep (3 * a + 3 * b) (loc i)) (loc i))) = true) ∧
    ((3 * 2 * 1) / (2 * 1) = 3 ∧ (1 : Int) - 0 + 1 - 0 + 1 = 3) ∧
    (∀ nf : Q, Q.eq (Q.sub (Q.mul (qf 11 3) (qi 3)) (Q.mul (Q.mul (qf 4 3) (Q.inv 1)) (nf))) (Q.sub (qi 11) (Q.mul (qf 2 3) (nf)))) ∧
    ((List.range 4).all (fun k => decide ((4 : Int) - ((5 + k : Nat) : Int) < 0)) = true ∧ (4 : Int) - 4 = 0) ∧
    (∀ a b c d : Q, Pt.eq ⟨Q.add (Q.mul a Q.zero) (Q.mul b Q.zero), Q.add (Q.mul c Q.zero) (Q.mul d Q.zero)⟩ (⟨Q.zero, Q.zero⟩ : Pt)) ∧
    ((List.range 7).all (fun i => decide (Q.le Q.zero (qsum ((List.range 7).map fun j => Q.mul (kern i j) (Q.mul (Q.sub (qi (tbl i j)) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j))))) (Q.sub (qi (tbl i j)) (qsum ((List.range 7).map fun j => Q.mul (kern i j) (qi (tbl i j)))))))))) = true) ∧
    (∀ p q ka kb c : Q, Q.eq (Q.mul (Q.add (p) (q)) (Q.add (Q.mul (p) (Q.mul (Q.sub (ka) (c)) (Q.sub (ka) (c)))) (Q.mul (q) (Q.mul (Q.sub (kb) (c)) (Q.sub (kb) (c)))))) (Q.add (Q.mul (Q.mul (p) (q)) (Q.mul (Q.sub (ka) (kb)) (Q.sub (ka) (kb)))) (Q.mul (Q.sub (Q.mul (Q.add (p) (q)) (c)) (Q.add (Q.mul (p) (ka)) (Q.mul (q) (kb)))) (Q.sub (Q.mul (Q.add (p) (q)) (c)) (Q.add (Q.mul (p) (ka)) (Q.mul (q) (kb))))))) ∧
    (∀ (α : Type) (f : α → α) (R : α → α → Prop) (tf tR : Nat), tf ≠ tR → (∀ a b, ((tf = tf ∧ b = f a) ∨ (tf = tR ∧ R a b)) ↔ b = f a) ∧ (∀ a b, ((tR = tf ∧ b = f a) ∨ (tR = tR ∧ R a b)) ↔ R a b)) ∧
    (∀ (α β : Type) (f : α → β) (a : α), (∃ b, b = f a) ∧ ∀ b b', b = f a → b' = f a → b = b') ∧
    ((∀ (α : Type) (M : Nat → Nat → α) (i j : Nat) (v : α), ((fun t : Nat × Nat × α => t.2.2 = M t.1 t.2.1) (i, j, v)) ↔ v = M i j) ∧ readW relW = wmat ∧ relW.length = 49) ∧
    (∀ (α β γ δ : Type) (R : α → β → Prop) (S : β → γ → Prop) (T : γ → δ → Prop) (a : α) (d : δ), (∃ c, (∃ b, R a b ∧ S b c) ∧ T c d) ↔ (∃ b, R a b ∧ ∃ c, S b c ∧ T c d)) ∧
    (∀ (α β γ : Type) (f : α → β) (g : β → γ) (a : α) (c : γ), (∃ b, b = f a ∧ c = g b) ↔ c = g (f a)) ∧
    ((∀ (α β γ : Type) (f : α → β) (g : β → γ), (∀ a b, f a = f b → a = b) → (∀ a b, g a = g b → a = b) → ∀ a b, g (f a) = g (f b) → a = b) ∧ (∀ (α β γ : Type) (f : α → β) (f' : β → α) (g : β → γ) (g' : γ → β), (∀ a, f' (f a) = a) → (∀ b, f (f' b) = b) → (∀ b, g' (g b) = b) → (∀ c, g (g' c) = c) → (∀ a, f' (g' (g (f a))) = a) ∧ (∀ c, g (f (f' (g' c))) = c))) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E U : F → Prop), (∀ u, U u → Cn R E u) → (∀ e, E e → Cn R U e) → ∀ φ, Cn R E φ ↔ Cn R U φ) ∧
    (∀ (A B : Type) (DA : A → Prop) (DB : B → Prop) (τ : A → B) (σ : B → A), (∀ φ, DA φ ↔ DB (τ φ)) → (∀ ψ, DB ψ ↔ DA (σ ψ)) → (∀ φ, DA (σ (τ φ)) ↔ DA φ) → (∀ ψ, DB (τ (σ ψ)) ↔ DB ψ) → (∀ φ, DA φ → DB (τ φ)) ∧ (∀ ψ, DB ψ → DA (σ ψ) ∧ DB (τ (σ ψ))) ∧ (∀ φ, DA φ → DA (σ (τ φ))) ∧ (∀ ψ, DB ψ → DB (τ (σ ψ)))) ∧
    (∀ (α β : Type) (f : α → β), (∀ a, (fun b : β => b) ((fun a : α => f a) a) = f a) ∧ (∀ b b' : β, (fun b : β => b) b = (fun b : β => b) b' → b = b') ∧ (∀ a a' : α, (fun a : α => f a) a = (fun a : α => f a) a' ↔ f a = f a')) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E X : F → Prop) (φ : F), (∀ x, X x → Cn R E x) → Cn R X φ → Cn R E φ) ∧
    (∀ (k : Nat) (f : Nat → Nat), (∀ t, t < k → f (t + 1) < f t) → f k = f 0 → k = 0) ∧
    (∀ (α β : Type) (r : α → β) (q : β → α), (∀ p, q (r p) = p) → ∀ p₁ p₂, r p₁ = r p₂ → p₁ = p₂) ∧
    (∀ (α β γ : Type) (f : α → β) (g : β → γ) (a₁ a₂ : α), f a₁ = f a₂ → g (f a₁) = g (f a₂)) ∧
    (dgN - dgDeps.length = 12 ∧ dgDeps.length = 40 ∧ dgN = 52 ∧ dgEdges = 111 ∧ dgMissing = 0 ∧ dgBack = true ∧ dgClosed = 52 ∧ dgTopo.length = 52) ∧
    (Pt.eq (([] : List Pt).foldl (fun a b => (⟨Q.add a.x b.x, Q.add a.y b.y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) ∧
    (∀ a b c d : Q, Pt.eq (⟨Q.add (Q.mul a (⟨Q.zero, Q.zero⟩ : Pt).x) (Q.mul b (⟨Q.zero, Q.zero⟩ : Pt).y), Q.add (Q.mul c (⟨Q.zero, Q.zero⟩ : Pt).x) (Q.mul d (⟨Q.zero, Q.zero⟩ : Pt).y)⟩ : Pt) (⟨Q.zero, Q.zero⟩ : Pt)) ∧
    (∀ a b c d : Q, Q.eq (dot (⟨Q.zero, Q.zero⟩ : Pt) (⟨Q.add (Q.mul a (⟨Q.zero, Q.zero⟩ : Pt).x) (Q.mul b (⟨Q.zero, Q.zero⟩ : Pt).y), Q.add (Q.mul c (⟨Q.zero, Q.zero⟩ : Pt).x) (Q.mul d (⟨Q.zero, Q.zero⟩ : Pt).y)⟩ : Pt)) Q.zero) ∧
    (∃ P : Pt, ∀ a b c d : Q, Q.eq (dot P (⟨Q.add (Q.mul a P.x) (Q.mul b P.y), Q.add (Q.mul c P.x) (Q.mul d P.y)⟩ : Pt)) Q.zero) ∧
    ((∀ x y : Q, Q.eq (Q.mul (qi 4) (Q.add (Q.sub (Q.mul x x) (Q.mul x y)) (Q.mul y y))) (Q.add (Q.mul (Q.sub (Q.add x x) y) (Q.sub (Q.add x x) y)) (Q.mul (qi 3) (Q.mul y y)))) ∧ (List.range 7).all (fun i => decide (Q.eq (dot (loc i) (loc i)) Q.zero) == (i == 0)) = true) ∧
    (Pt.eq (turn (⟨Q.zero, Q.zero⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt) ∧ Pt.eq ⟨Q.neg (Q.zero), Q.neg (Q.zero)⟩ (⟨Q.zero, Q.zero⟩ : Pt) ∧ (List.range 7).all (fun k => decide (Pt.eq (rep k pO) pO)) = true) ∧
    ((List.range 7).all (fun i => decide (Pt.eq (turn (loc i)) (loc i)) == (i == 0)) = true ∧ (List.range 7).all (fun i => decide (Pt.eq ⟨Q.neg (loc i).x, Q.neg (loc i).y⟩ (loc i)) == (i == 0)) = true) ∧
    (Q.eq (dot (⟨Q.zero, Q.zero⟩ : Pt) (⟨Q.zero, Q.zero⟩ : Pt)) Q.zero ∧ (List.range 6).all (fun k => !decide (Q.eq (dot (loc (k + 1)) (loc (k + 1))) Q.zero) && decide (Q.eq (Q.div (dot (loc (k + 1)) (loc (k + 1))) (dot (loc (k + 1)) (loc (k + 1)))) Q.one)) = true) ∧
    (∀ p : Pt, Pt.eq (pscl Q.zero p) (⟨Q.zero, Q.zero⟩ : Pt)) ∧
    (∀ (α K : Type) (zero : α) (ip : α → α → K) (k0 : K) (Obs : (α → α) → Prop), (∀ y, ip zero y = k0) → (∀ O, Obs O → O zero = zero) → ∃ P, ∀ O, Obs O → ip P (O P) = k0) ∧
    (∃ P : Pt, ∀ a b c d : Q, Q.eq (dot P (⟨Q.add (Q.mul a P.x) (Q.mul b P.y), Q.add (Q.mul c P.x) (Q.mul d P.y)⟩ : Pt)) Q.zero) ∧
    ((List.range 6).all (fun k => !decide (Pt.eq (loc (k + 1)) pO)) = true) ∧
    (∀ (σ : Type) (P : σ) (law : Nat → σ → σ) (hist : Nat → σ), hist 0 = P → (∀ n, law n P = P) → (∀ n, hist (n + 1) = law n (hist n)) → ∀ n, hist n = P) ∧
    (∀ (σ : Type) (P : σ) (hist : Nat → σ), hist 0 = P → (∀ n, hist (n + 1) = hist n) → ∀ n, hist n = P) ∧
    (∀ (σ : Type) (P : σ) (hist : Nat → σ), (∃ n, hist n ≠ P) → (∀ n, hist n = P) → False) ∧
    ((List.range 7).all (fun k => decide (Pt.eq (rep k pO) pO)) = true ∧ Pt.eq (rep 3 pO) pO) ∧
    (∀ (σ : Type) [DecidableEq σ] (P : σ) (hist : Nat → σ), hist 0 = P → (∃ n, hist n ≠ P) → ∃ m, hist m = P ∧ hist (m + 1) ≠ P ∧ ∀ law : σ → σ, law P = P → hist (m + 1) ≠ law (hist m)) ∧
    (∀ (σ : Type) [DecidableEq σ] (P : σ) (hist : Nat → σ), (¬ ∃ m, hist m = P ∧ hist (m + 1) ≠ P) → hist 0 = P → ∀ n, hist n = P) ∧
    (∀ (G α : Type) (act : G → α → α) (F : α → α) (P : α), (∀ g, act g P = P) → (∀ g x, F (act g x) = act g (F x)) → (∀ x, (∀ g, act g x = x) → x = P) → (∀ g, act g (F P) = F P) ∧ F P = P) ∧
    (∀ (G α : Type) (act : G → α → α) (F : α → α) (P : α), (∀ g, act g P = P) → (∀ g x, F (act g x) = act g (F x)) → (∀ x, (∀ g, act g x = x) → x = P) → ∀ y, (∃ g, act g y ≠ y) → F P ≠ y) ∧
    ((List.range 3).all (fun k => decide (Pt.eq (rep k pA) (loc (k + 1)))) = true ∧ (List.range 3).all (fun k => decide (Q.eq (dot (rep k pA) (rep k pA)) (dot pA pA))) = true) ∧
    ((List.range 6).all (fun k => !decide (Pt.eq (loc (k + 1)) ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩) && decide (Q.lt Q.zero (Q.add (Q.mul (Q.inv 1) (dot (loc (k + 1)) (loc (k + 1)))) (Q.mul (Q.inv 1) (dot ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩ ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩))))) = true) ∧
    (∀ p : Prop, p → ¬ p → False) ∧
    (∀ (K : Nat → Nat) (c : Nat), (∀ n, n ≤ K n + c) → (∀ b, ∃ n, K n + b < n) → False) ∧
    (∀ (K : Nat → Nat) (c0 : Nat), (∀ n, n ≤ K n + c0) → ∀ B, ∃ n, B < K n) ∧
    ((List.range 16).all (fun m => decide (((1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) + (1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int)) + (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) - (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int))) * ((1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) + (1 - 2 * ((m % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int)) + (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 4 % 2 : Nat) : Int)) - (1 - 2 * ((m / 2 % 2 : Nat) : Int)) * (1 - 2 * ((m / 8 % 2 : Nat) : Int))) ≤ 4)) = true ∧ Q.eq (Q.mul (qi 16) (Q.inv 1)) (qi 8) ∧ (4 : Int) < 8) ∧
    (∀ (σ : Type) (S : σ → Prop) (P : σ) (fixes : σ → Prop), (∀ s, S s → s = P) → ¬ fixes P → ∀ s, S s → ¬ fixes s) ∧
    (((List.range 6).all (fun k => !decide (Pt.eq (loc (k + 1)) ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩) && decide (Q.lt Q.zero (Q.add (Q.mul (Q.inv 1) (dot (loc (k + 1)) (loc (k + 1)))) (Q.mul (Q.inv 1) (dot ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩ ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩))))) = true) ∧ (∀ (K : Nat → Nat) (c0 : Nat), (∀ n, n ≤ K n + c0) → ∀ B, ∃ n, B < K n) ∧ (∀ (K : Nat → Nat) (c : Nat), (∀ n, n ≤ K n + c) → (∀ b, ∃ n, K n + b < n) → False)) ∧
    (∀ (G α : Type) (act : G → α → α) (F : α → α) (P : α), (∀ g, act g P = P) → (∀ g x, F (act g x) = act g (F x)) → (∀ x, (∀ g, act g x = x) → x = P) → (∀ g, act g (F P) = F P) ∧ F P = P) ∧
    (∀ (G α : Type) (act : G → α → α) (F : α → α) (P : α), (∀ g, act g P = P) → (∀ g x, F (act g x) = act g (F x)) → (∀ x, (∀ g, act g x = x) → x = P) → ∀ y, (∃ g, act g y ≠ y) → F P ≠ y) ∧
    ((∀ p : Prop, p → ¬ p → False) ∧ (∀ (K : Nat → Nat) (c : Nat), (∀ n, n ≤ K n + c) → (∀ b, ∃ n, K n + b < n) → False) ∧ (∀ (K : Nat → Nat) (c0 : Nat), (∀ n, n ≤ K n + c0) → ∀ B, ∃ n, B < K n) ∧ ((List.range 6).all (fun k => !decide (Pt.eq (loc (k + 1)) ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩) && decide (Q.lt Q.zero (Q.add (Q.mul (Q.inv 1) (dot (loc (k + 1)) (loc (k + 1)))) (Q.mul (Q.inv 1) (dot ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩ ⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩))))) = true)) ∧
    ((∀ p : Prop, p → ¬ p → False) ∧ (∀ (K : Nat → Nat) (c : Nat), (∀ n, n ≤ K n + c) → (∀ b, ∃ n, K n + b < n) → False)) ∧
    (∀ (α : Type) (Ev : α → Prop) (c : α → Q → Prop), (∀ e v, c e v → Ev e) → ∀ e, ¬ Ev e → ∀ v, ¬ c e v) ∧
    ((∀ (α : Type) (div : α → Q) (flux : (α → Prop) → Q), (∀ x, flux (fun y => y = x) = div x) → (∀ V, flux V = Q.zero) → ∀ x, div x = Q.zero) ∧ (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (w.getD 0 Q.zero) (w.getD 1 Q.zero)) (w.getD 2 Q.zero)) (w.getD 3 Q.zero)) (w.getD 4 Q.zero)) (w.getD 5 Q.zero)) (Q.neg (w.getD 0 Q.zero))) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.neg (w.getD 3 Q.zero))) (Q.neg (w.getD 8 Q.zero))) (Q.neg (w.getD 12 Q.zero))) (Q.neg (w.getD 15 Q.zero))) (w.getD 18 Q.zero)) (w.getD 19 Q.zero)) (Q.neg (w.getD 4 Q.zero))) (Q.neg (w.getD 9 Q.zero))) (Q.neg (w.getD 13 Q.zero))) (Q.neg (w.getD 16 Q.zero))) (Q.neg (w.getD 18 Q.zero))) (w.getD 20 Q.zero)) (Q.neg (w.getD 5 Q.zero))) (Q.neg (w.getD 10 Q.zero))) (Q.neg (w.getD 14 Q.zero))) (Q.neg (w.getD 17 Q.zero))) (Q.neg (w.getD 19 Q.zero))) (Q.neg (w.getD 20 Q.zero))) Q.zero)) ∧
    (∀ l h D r : Q, Q.eq (Q.sub (Q.add (Q.mul (Q.add (l) (h)) (D)) (r)) (Q.add (Q.mul (l) (D)) (r))) (Q.mul (h) (D))) ∧
    ((∀ a b w : Q, Q.eq (Q.neg (Q.sub (Q.add (Q.mul (a) (Q.neg (Q.mul (w) (a)))) (Q.mul (Q.neg (b)) (Q.mul (w) (b)))) (Q.add (Q.mul (a) (Q.mul (w) (a))) (Q.mul (b) (Q.mul (w) (b)))))) (Q.mul (Q.mul (qi 2) (w)) (Q.add (Q.mul (a) (a)) (Q.mul (b) (b))))) ∧ (∀ a b w : Q, Q.eq (Q.sub (Q.sub (Q.mul (a) (Q.mul (w) (b))) (Q.mul (Q.neg (b)) (Q.neg (Q.mul (w) (a))))) (Q.sub (Q.mul (a) (Q.mul (w) (b))) (Q.mul (b) (Q.mul (w) (a))))) (Q.zero)) ∧ (∀ ax ay bx by m : Q, Q.eq (Q.sub (Q.add (Q.sub (Q.mul (Q.neg (by)) (Q.neg (by))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (by)) (Q.sub (bx) (by))) (Q.mul (Q.sub (bx) (by)) (Q.neg (by)))))) (Q.mul (Q.sub (bx) (by)) (Q.sub (bx) (by)))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (Q.neg (ay)) (Q.neg (ay))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (ay)) (Q.sub (ax) (ay))) (Q.mul (Q.sub (ax) (ay)) (Q.neg (ay)))))) (Q.mul (Q.sub (ax) (ay)) (Q.sub (ax) (ay)))))) (Q.sub (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay))))))) ∧
    (((∀ (α : Type) (div : α → Q) (flux : (α → Prop) → Q), (∀ x, flux (fun y => y = x) = div x) → (∀ V, flux V = Q.zero) → ∀ x, div x = Q.zero) ∧ (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (w.getD 0 Q.zero) (w.getD 1 Q.zero)) (w.getD 2 Q.zero)) (w.getD 3 Q.zero)) (w.getD 4 Q.zero)) (w.getD 5 Q.zero)) (Q.neg (w.getD 0 Q.zero))) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.neg (w.getD 3 Q.zero))) (Q.neg (w.getD 8 Q.zero))) (Q.neg (w.getD 12 Q.zero))) (Q.neg (w.getD 15 Q.zero))) (w.getD 18 Q.zero)) (w.getD 19 Q.zero)) (Q.neg (w.getD 4 Q.zero))) (Q.neg (w.getD 9 Q.zero))) (Q.neg (w.getD 13 Q.zero))) (Q.neg (w.getD 16 Q.zero))) (Q.neg (w.getD 18 Q.zero))) (w.getD 20 Q.zero)) (Q.neg (w.getD 5 Q.zero))) (Q.neg (w.getD 10 Q.zero))) (Q.neg (w.getD 14 Q.zero))) (Q.neg (w.getD 17 Q.zero))) (Q.neg (w.getD 19 Q.zero))) (Q.neg (w.getD 20 Q.zero))) Q.zero)) ∧ (∀ l h D r : Q, Q.eq (Q.sub (Q.add (Q.mul (Q.add (l) (h)) (D)) (r)) (Q.add (Q.mul (l) (D)) (r))) (Q.mul (h) (D))) ∧ ((∀ a b w : Q, Q.eq (Q.neg (Q.sub (Q.add (Q.mul (a) (Q.neg (Q.mul (w) (a)))) (Q.mul (Q.neg (b)) (Q.mul (w) (b)))) (Q.add (Q.mul (a) (Q.mul (w) (a))) (Q.mul (b) (Q.mul (w) (b)))))) (Q.mul (Q.mul (qi 2) (w)) (Q.add (Q.mul (a) (a)) (Q.mul (b) (b))))) ∧ (∀ a b w : Q, Q.eq (Q.sub (Q.sub (Q.mul (a) (Q.mul (w) (b))) (Q.mul (Q.neg (b)) (Q.neg (Q.mul (w) (a))))) (Q.sub (Q.mul (a) (Q.mul (w) (b))) (Q.mul (b) (Q.mul (w) (a))))) (Q.zero)) ∧ (∀ ax ay bx by m : Q, Q.eq (Q.sub (Q.add (Q.sub (Q.mul (Q.neg (by)) (Q.neg (by))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (by)) (Q.sub (bx) (by))) (Q.mul (Q.sub (bx) (by)) (Q.neg (by)))))) (Q.mul (Q.sub (bx) (by)) (Q.sub (bx) (by)))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (Q.neg (ay)) (Q.neg (ay))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (ay)) (Q.sub (ax) (ay))) (Q.mul (Q.sub (ax) (ay)) (Q.neg (ay)))))) (Q.mul (Q.sub (ax) (ay)) (Q.sub (ax) (ay)))))) (Q.sub (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay)))))))) ∧
    (((∀ (α : Type) (div : α → Q) (flux : (α → Prop) → Q), (∀ x, flux (fun y => y = x) = div x) → (∀ V, flux V = Q.zero) → ∀ x, div x = Q.zero) ∧ (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (w.getD 0 Q.zero) (w.getD 1 Q.zero)) (w.getD 2 Q.zero)) (w.getD 3 Q.zero)) (w.getD 4 Q.zero)) (w.getD 5 Q.zero)) (Q.neg (w.getD 0 Q.zero))) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.neg (w.getD 3 Q.zero))) (Q.neg (w.getD 8 Q.zero))) (Q.neg (w.getD 12 Q.zero))) (Q.neg (w.getD 15 Q.zero))) (w.getD 18 Q.zero)) (w.getD 19 Q.zero)) (Q.neg (w.getD 4 Q.zero))) (Q.neg (w.getD 9 Q.zero))) (Q.neg (w.getD 13 Q.zero))) (Q.neg (w.getD 16 Q.zero))) (Q.neg (w.getD 18 Q.zero))) (w.getD 20 Q.zero)) (Q.neg (w.getD 5 Q.zero))) (Q.neg (w.getD 10 Q.zero))) (Q.neg (w.getD 14 Q.zero))) (Q.neg (w.getD 17 Q.zero))) (Q.neg (w.getD 19 Q.zero))) (Q.neg (w.getD 20 Q.zero))) Q.zero)) ∧ (∀ l h D r : Q, Q.eq (Q.sub (Q.add (Q.mul (Q.add (l) (h)) (D)) (r)) (Q.add (Q.mul (l) (D)) (r))) (Q.mul (h) (D))) ∧ ((∀ a b w : Q, Q.eq (Q.neg (Q.sub (Q.add (Q.mul (a) (Q.neg (Q.mul (w) (a)))) (Q.mul (Q.neg (b)) (Q.mul (w) (b)))) (Q.add (Q.mul (a) (Q.mul (w) (a))) (Q.mul (b) (Q.mul (w) (b)))))) (Q.mul (Q.mul (qi 2) (w)) (Q.add (Q.mul (a) (a)) (Q.mul (b) (b))))) ∧ (∀ a b w : Q, Q.eq (Q.sub (Q.sub (Q.mul (a) (Q.mul (w) (b))) (Q.mul (Q.neg (b)) (Q.neg (Q.mul (w) (a))))) (Q.sub (Q.mul (a) (Q.mul (w) (b))) (Q.mul (b) (Q.mul (w) (a))))) (Q.zero)) ∧ (∀ ax ay bx by m : Q, Q.eq (Q.sub (Q.add (Q.sub (Q.mul (Q.neg (by)) (Q.neg (by))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (by)) (Q.sub (bx) (by))) (Q.mul (Q.sub (bx) (by)) (Q.neg (by)))))) (Q.mul (Q.sub (bx) (by)) (Q.sub (bx) (by)))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (Q.neg (ay)) (Q.neg (ay))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.neg (ay)) (Q.sub (ax) (ay))) (Q.mul (Q.sub (ax) (ay)) (Q.neg (ay)))))) (Q.mul (Q.sub (ax) (ay)) (Q.sub (ax) (ay)))))) (Q.sub (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by))) (Q.mul (Q.mul (m) (m)) (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay)))))))) ∧
    (∀ (α : Type) (R : α → α → Prop), (∀ a : α, False) → ∀ a b, ¬ R a b) ∧
    (∀ (α β : Type) (f : α → β), (∀ a : α, False) → ∀ (a : α) (b : β), ¬ (f a = b)) ∧
    (∀ (α : Type) (E happened : α → Prop), (∀ e, E e → happened e) → (∀ e, E e → happened e) ∧ (∀ e, ¬ happened e → ¬ E e)) ∧
    (∀ (α : Type) (E : α → Prop) (C : (α → Q → Prop) → Prop), (∀ c, C c → ∀ e v, c e v → E e) → ∀ c, C c → ∀ e, ¬ E e → ∀ v, ¬ c e v) ∧
    (∀ (α : Type) (E : α → Prop) (C : (α → Q → Prop) → Prop), (∀ c, C c → ∀ e v, c e v → E e) → ¬ (∃ c, C c ∧ ∃ e v, ¬ E e ∧ c e v)) ∧
    ([([] : List Nat), [1], [1, 2], [1, 2, 3]].length = 4 ∧ (List.range 4).all (fun i => ([([] : List Nat), [1], [1, 2], [1, 2, 3]].getD i []).all fun d => decide (d < i + 1) && d != i + 1) = true) ∧
    (4 + 1 + 2 + 1 = 8 ∧ 1 + 2 + 1 = 4) ∧
    ((∀ m : List Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (m.getD 0 Q.zero) (Q.add (Q.sub (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 6 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 10 Q.zero)))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 9 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 9 Q.zero)))))) (Q.mul (m.getD 1 Q.zero) (Q.neg (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 6 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 10 Q.zero)))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 8 Q.zero)))))))) (Q.mul (m.getD 2 Q.zero) (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 9 Q.zero)))) (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 9 Q.zero)) (Q.mul (m.getD 5 Q.zero) (m.getD 8 Q.zero))))))) (Q.mul (m.getD 3 Q.zero) (Q.neg (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 9 Q.zero)))) (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 9 Q.zero)) (Q.mul (m.getD 5 Q.zero) (m.getD 8 Q.zero)))))))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.add (Q.mul (m.getD 4 Q.zero) (Q.add (Q.sub (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 6 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 10 Q.zero)))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 9 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 9 Q.zero)))))) (Q.mul (m.getD 5 Q.zero) (Q.neg (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 6 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 10 Q.zero)))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 8 Q.zero)))))))) (Q.mul (m.getD 6 Q.zero) (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 9 Q.zero)))) (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 9 Q.zero)) (Q.mul (m.getD 5 Q.zero) (m.getD 8 Q.zero))))))) (Q.mul (m.getD 7 Q.zero) (Q.neg (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 9 Q.zero)))) (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 9 Q.zero)) (Q.mul (m.getD 5 Q.zero) (m.getD 8 Q.zero)))))))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.add (Q.mul (m.getD 8 Q.zero) (Q.add (Q.sub (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 6 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 10 Q.zero)))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 9 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 9 Q.zero)))))) (Q.mul (m.getD 9 Q.zero) (Q.neg (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 6 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 10 Q.zero)))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 8 Q.zero)))))))) (Q.mul (m.getD 10 Q.zero) (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 9 Q.zero)))) (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 11 Q.zero)) (Q.mul (m.getD 7 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 3 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 9 Q.zero)) (Q.mul (m.getD 5 Q.zero) (m.getD 8 Q.zero))))))) (Q.mul (m.getD 11 Q.zero) (Q.neg (Q.add (Q.sub (Q.mul (m.getD 0 Q.zero) (Q.sub (Q.mul (m.getD 5 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 9 Q.zero)))) (Q.mul (m.getD 1 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 10 Q.zero)) (Q.mul (m.getD 6 Q.zero) (m.getD 8 Q.zero))))) (Q.mul (m.getD 2 Q.zero) (Q.sub (Q.mul (m.getD 4 Q.zero) (m.getD 9 Q.zero)) (Q.mul (m.getD 5 Q.zero) (m.getD 8 Q.zero)))))))) Q.zero) ∧ 4 + 4 = 8) ∧
    (168 = 8 * 7 * 3) ∧
    ((List.range 20).all (fun k => decide (k + 1 ≤ (k + 1) * k / 2) == decide (3 ≤ k + 1)) = true ∧ (deg1 12).length = 3 ∧ Q.eq (d2 pA pB) (d2 pB pC) ∧ Q.eq (d2 pB pC) (d2 pC pA)) ∧
    (((List.range 512).filter fun m => (fun m : Nat => (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 0 * ((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1) - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 1 * ((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 2 * ((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1 - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0)) m % 2 != 0).length = 168 ∧ (List.range 7).length = 7 ∧ ((List.range 7).flatMap fun p => ((List.range 7).filter fun q => p < q).map fun q => [p + 1, q + 1, (fun (u v : Nat) => (u % 2 + v % 2) % 2 + 2 * ((u / 2 % 2 + v / 2 % 2) % 2) + 4 * ((u / 4 % 2 + v / 4 % 2) % 2)) (p + 1) (q + 1)]).length = 21 ∧ (((List.range 512).filter fun m => (fun m : Nat => (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 0 * ((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1) - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 1 * ((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 2 * ((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1 - (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0)) m % 2 != 0).filter fun m => (fun (m v : Nat) => (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat + 2 * (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat + 4 * (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat) m 1 == 1 && [1, 2, 3].contains ((fun (m v : Nat) => (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat + 2 * (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat + 4 * (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat) m 2) && [1, 2, 3].contains ((fun (m v : Nat) => (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 0 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat + 2 * (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 1 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat + 4 * (((fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 0 * ((v % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 1 * ((v / 2 % 2 : Nat) : Int) + (fun (m r c : Nat) => ((m / (2 ^ (3 * r + c)) % 2 : Nat) : Int)) m 2 2 * ((v / 4 % 2 : Nat) : Int)) % 2).toNat) m 3)).length = 8 ∧ 7 * 3 = 21 ∧ 168 = 7 * 3 * 8) ∧
    (((List.range 2401).filter fun t => (t % 7 * (t / 343 % 7) + 7 * 49 - (t / 7 % 7) * (t / 49 % 7)) % 7 == 1).length = 336 ∧ 336 / 2 = 168 ∧ (((List.range 2401).filter fun t => (t % 7 * (t / 343 % 7) + 7 * 49 - (t / 7 % 7) * (t / 49 % 7)) % 7 == 1).filter fun t => t / 49 % 7 == 0).length = 42 ∧ 42 / 2 = 21 ∧ 168 = 8 * 21 ∧ (List.range 7).all (fun x => ((List.range 2401).filter fun t => (t % 7 * (t / 343 % 7) + 7 * 49 - (t / 7 % 7) * (t / 49 % 7)) % 7 == 1).any fun t => t / 49 % 7 != 0 && (t % 7 * ap [0, 1, 4, 5, 2, 3, 6] (t / 49 % 7)) % 7 == x) = true ∧ ((List.range 2401).filter fun t => (t % 7 * (t / 343 % 7) + 7 * 49 - (t / 7 % 7) * (t / 49 % 7)) % 7 == 1).any (fun t => t / 49 % 7 == 0) = true) ∧
    ((24 : Int) - 84 + 56 = -4 ∧ 3 * 56 = 2 * 84 ∧ 7 * 24 = 2 * 84 ∧ 56 * 3 = 168 ∧ 84 * (3 - 1) = 168 ∧ (2 : Int) - 2 * 3 = -4) ∧
    (((List.range 256).filter fun f => (List.range 8).all fun x => (List.range 3).all fun b => x / (2 ^ b) % 2 == 1 || f / (2 ^ x) % 2 ≤ f / (2 ^ (x + 2 ^ b)) % 2).length = 20 ∧ (((List.range 256).filter fun f => (List.range 8).all fun x => (List.range 3).all fun b => x / (2 ^ b) % 2 == 1 || f / (2 ^ x) % 2 ≤ f / (2 ^ (x + 2 ^ b)) % 2).flatMap fun g => ((List.range 256).filter fun f => (List.range 8).all fun x => (List.range 3).all fun b => x / (2 ^ b) % 2 == 1 || f / (2 ^ x) % 2 ≤ f / (2 ^ (x + 2 ^ b)) % 2).filter fun h => (List.range 8).all fun x => g / (2 ^ x) % 2 ≤ h / (2 ^ x) % 2).length = 168) ∧
    ((List.range 7).all (fun i => decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) 6 (loc i)) (loc i))) = true ∧ (List.range 5).all (fun k => !decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (k + 1) pA) pA)) = true ∧ (List.range 6).all (fun k => (List.range 7).all fun i => decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (6 * k) (loc i)) (loc i))) = true) ∧
    (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt))) ∧
    ((∀ c : Q, Q.eq (qsum ((List.range 6).map fun _ => c)) (Q.mul (qi 6) c)) ∧ (∀ g : Q, Q.eq (Q.mul (Q.mul g (Q.recip (qi 6))) (qi 6)) g)) ∧
    ((List.range 6).all (fun n => (List.range 6).all fun k => decide (Pt.eq ((fun (n k : Nat) => (⟨Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).x), Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).y)⟩ : Pt)) n k) (pscl (qi (ap [0, 1, 3, 4, 3, 1] n)) (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA)))) = true) ∧
    (4 + 1 + 2 + 1 = 8 ∧ (List.range 7).length = 7) ∧
    ((∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 9 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 11 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 12 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 13 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 14 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 15 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 16 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 17 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 18 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 19 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 20 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 21 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 22 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 23 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 24 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 25 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 26 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 27 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 28 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 29 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 30 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 31 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 32 Q.zero)) (Q.mul (z.getD 11 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 33 Q.zero)) (Q.mul (z.getD 11 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (qi 2) (z.getD 34 Q.zero)) (Q.mul (z.getD 12 Q.zero) (z.getD 13 Q.zero)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 0 Q.zero) (z.getD 14 Q.zero)) (z.getD 15 Q.zero)) (z.getD 16 Q.zero)) (z.getD 17 Q.zero)) (z.getD 18 Q.zero)) (z.getD 19 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 1 Q.zero) (z.getD 14 Q.zero)) (z.getD 20 Q.zero)) (z.getD 21 Q.zero)) (z.getD 22 Q.zero)) (z.getD 23 Q.zero)) (z.getD 24 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 2 Q.zero) (z.getD 15 Q.zero)) (z.getD 20 Q.zero)) (z.getD 25 Q.zero)) (z.getD 26 Q.zero)) (z.getD 27 Q.zero)) (z.getD 28 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 3 Q.zero) (z.getD 16 Q.zero)) (z.getD 21 Q.zero)) (z.getD 25 Q.zero)) (z.getD 29 Q.zero)) (z.getD 30 Q.zero)) (z.getD 31 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 4 Q.zero) (z.getD 17 Q.zero)) (z.getD 22 Q.zero)) (z.getD 26 Q.zero)) (z.getD 29 Q.zero)) (z.getD 32 Q.zero)) (z.getD 33 Q.zero)) (Q.mul (z.getD 11 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 5 Q.zero) (z.getD 18 Q.zero)) (z.getD 23 Q.zero)) (z.getD 27 Q.zero)) (z.getD 30 Q.zero)) (z.getD 32 Q.zero)) (z.getD 34 Q.zero)) (Q.mul (z.getD 12 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 6 Q.zero) (z.getD 19 Q.zero)) (z.getD 24 Q.zero)) (z.getD 28 Q.zero)) (z.getD 31 Q.zero)) (z.getD 33 Q.zero)) (z.getD 34 Q.zero)) (Q.mul (z.getD 13 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (Q.add (z.getD 7 Q.zero) (z.getD 8 Q.zero)) (Q.add (z.getD 7 Q.zero) (z.getD 8 Q.zero))))) (Q.mul (z.getD 15 Q.zero) (Q.mul (Q.add (z.getD 7 Q.zero) (z.getD 9 Q.zero)) (Q.add (z.getD 7 Q.zero) (z.getD 9 Q.zero))))) (Q.mul (z.getD 16 Q.zero) (Q.mul (Q.add (z.getD 7 Q.zero) (z.getD 10 Q.zero)) (Q.add (z.getD 7 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (z.getD 17 Q.zero) (Q.mul (Q.add (z.getD 7 Q.zero) (z.getD 11 Q.zero)) (Q.add (z.getD 7 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 18 Q.zero) (Q.mul (Q.add (z.getD 7 Q.zero) (z.getD 12 Q.zero)) (Q.add (z.getD 7 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 19 Q.zero) (Q.mul (Q.add (z.getD 7 Q.zero) (z.getD 13 Q.zero)) (Q.add (z.getD 7 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 20 Q.zero) (Q.mul (Q.add (z.getD 8 Q.zero) (z.getD 9 Q.zero)) (Q.add (z.getD 8 Q.zero) (z.getD 9 Q.zero))))) (Q.mul (z.getD 21 Q.zero) (Q.mul (Q.add (z.getD 8 Q.zero) (z.getD 10 Q.zero)) (Q.add (z.getD 8 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (z.getD 22 Q.zero) (Q.mul (Q.add (z.getD 8 Q.zero) (z.getD 11 Q.zero)) (Q.add (z.getD 8 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 23 Q.zero) (Q.mul (Q.add (z.getD 8 Q.zero) (z.getD 12 Q.zero)) (Q.add (z.getD 8 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 24 Q.zero) (Q.mul (Q.add (z.getD 8 Q.zero) (z.getD 13 Q.zero)) (Q.add (z.getD 8 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 25 Q.zero) (Q.mul (Q.add (z.getD 9 Q.zero) (z.getD 10 Q.zero)) (Q.add (z.getD 9 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (z.getD 26 Q.zero) (Q.mul (Q.add (z.getD 9 Q.zero) (z.getD 11 Q.zero)) (Q.add (z.getD 9 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 27 Q.zero) (Q.mul (Q.add (z.getD 9 Q.zero) (z.getD 12 Q.zero)) (Q.add (z.getD 9 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 28 Q.zero) (Q.mul (Q.add (z.getD 9 Q.zero) (z.getD 13 Q.zero)) (Q.add (z.getD 9 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 29 Q.zero) (Q.mul (Q.add (z.getD 10 Q.zero) (z.getD 11 Q.zero)) (Q.add (z.getD 10 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 30 Q.zero) (Q.mul (Q.add (z.getD 10 Q.zero) (z.getD 12 Q.zero)) (Q.add (z.getD 10 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 31 Q.zero) (Q.mul (Q.add (z.getD 10 Q.zero) (z.getD 13 Q.zero)) (Q.add (z.getD 10 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 32 Q.zero) (Q.mul (Q.add (z.getD 11 Q.zero) (z.getD 12 Q.zero)) (Q.add (z.getD 11 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 33 Q.zero) (Q.mul (Q.add (z.getD 11 Q.zero) (z.getD 13 Q.zero)) (Q.add (z.getD 11 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 34 Q.zero) (Q.mul (Q.add (z.getD 12 Q.zero) (z.getD 13 Q.zero)) (Q.add (z.getD 12 Q.zero) (z.getD 13 Q.zero)))))) ∧ (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 9 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 11 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 12 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 13 Q.zero) (z.getD 13 Q.zero)))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 14 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 15 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 9 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 16 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 10 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 17 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 11 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 18 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 12 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 19 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 20 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 9 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 21 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 10 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 22 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 23 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 12 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 24 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 13 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 25 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 10 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 26 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 11 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 27 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 12 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 28 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 13 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 29 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 11 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 30 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 12 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 31 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 13 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 32 Q.zero)) (Q.mul (z.getD 11 Q.zero) (z.getD 12 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 33 Q.zero)) (Q.mul (z.getD 11 Q.zero) (z.getD 13 Q.zero))))) (Q.neg (Q.mul (Q.mul (qi 2) (z.getD 34 Q.zero)) (Q.mul (z.getD 12 Q.zero) (z.getD 13 Q.zero))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 0 Q.zero) (z.getD 14 Q.zero)) (z.getD 15 Q.zero)) (z.getD 16 Q.zero)) (z.getD 17 Q.zero)) (z.getD 18 Q.zero)) (z.getD 19 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 1 Q.zero) (z.getD 14 Q.zero)) (z.getD 20 Q.zero)) (z.getD 21 Q.zero)) (z.getD 22 Q.zero)) (z.getD 23 Q.zero)) (z.getD 24 Q.zero)) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 2 Q.zero) (z.getD 15 Q.zero)) (z.getD 20 Q.zero)) (z.getD 25 Q.zero)) (z.getD 26 Q.zero)) (z.getD 27 Q.zero)) (z.getD 28 Q.zero)) (Q.mul (z.getD 9 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 3 Q.zero) (z.getD 16 Q.zero)) (z.getD 21 Q.zero)) (z.getD 25 Q.zero)) (z.getD 29 Q.zero)) (z.getD 30 Q.zero)) (z.getD 31 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 4 Q.zero) (z.getD 17 Q.zero)) (z.getD 22 Q.zero)) (z.getD 26 Q.zero)) (z.getD 29 Q.zero)) (z.getD 32 Q.zero)) (z.getD 33 Q.zero)) (Q.mul (z.getD 11 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 5 Q.zero) (z.getD 18 Q.zero)) (z.getD 23 Q.zero)) (z.getD 27 Q.zero)) (z.getD 30 Q.zero)) (z.getD 32 Q.zero)) (z.getD 34 Q.zero)) (Q.mul (z.getD 12 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (Q.sub (z.getD 6 Q.zero) (z.getD 19 Q.zero)) (z.getD 24 Q.zero)) (z.getD 28 Q.zero)) (z.getD 31 Q.zero)) (z.getD 33 Q.zero)) (z.getD 34 Q.zero)) (Q.mul (z.getD 13 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 8 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 8 Q.zero))))) (Q.mul (z.getD 15 Q.zero) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 9 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 9 Q.zero))))) (Q.mul (z.getD 16 Q.zero) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 10 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (z.getD 17 Q.zero) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 11 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 18 Q.zero) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 19 Q.zero) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 20 Q.zero) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 9 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 9 Q.zero))))) (Q.mul (z.getD 21 Q.zero) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 10 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (z.getD 22 Q.zero) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 11 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 23 Q.zero) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 24 Q.zero) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 25 Q.zero) (Q.mul (Q.sub (z.getD 9 Q.zero) (z.getD 10 Q.zero)) (Q.sub (z.getD 9 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (z.getD 26 Q.zero) (Q.mul (Q.sub (z.getD 9 Q.zero) (z.getD 11 Q.zero)) (Q.sub (z.getD 9 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 27 Q.zero) (Q.mul (Q.sub (z.getD 9 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 9 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 28 Q.zero) (Q.mul (Q.sub (z.getD 9 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 9 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 29 Q.zero) (Q.mul (Q.sub (z.getD 10 Q.zero) (z.getD 11 Q.zero)) (Q.sub (z.getD 10 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (z.getD 30 Q.zero) (Q.mul (Q.sub (z.getD 10 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 10 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 31 Q.zero) (Q.mul (Q.sub (z.getD 10 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 10 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 32 Q.zero) (Q.mul (Q.sub (z.getD 11 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 11 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (z.getD 33 Q.zero) (Q.mul (Q.sub (z.getD 11 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 11 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (z.getD 34 Q.zero) (Q.mul (Q.sub (z.getD 12 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 12 Q.zero) (z.getD 13 Q.zero))))))) ∧
    (∀ (g : Nat → Nat → Nat) (ξ : Nat → Nat), (∀ i, g i 0 = 0) → (∀ i a b, a < b → g i a < g i b) → ((∀ i, i < 7 → g i (ξ i) = 0) ↔ (∀ i, i < 7 → ξ i = 0))) ∧
    ((∀ c K s : Q, Q.eq (Q.sub (Q.mul (c) (s)) (Q.mul (K) (Q.mul (s) (s)))) (Q.mul (s) (Q.sub (c) (Q.mul (K) (s))))) ∧ (∀ c K s : Nat, 0 < s → K * s < c → K * s * s < c * s)) ∧
    (∀ (P : Nat → Prop) (Z : Prop), (∀ i, i < 7 → P i → Z) → (Z → ∀ i, i < 7 → P i) → (∀ i, i < 7 → (P i ↔ Z)) ∧ ((∀ i, i < 7 → P i) ↔ Z)) ∧
    ((∀ a0 a1 a2 a3 b0 b1 b2 b3 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b2))) (Q.add (Q.mul (a2) (b1)) (Q.mul (a3) (b3)))) (Q.mul (Q.add (Q.mul (a0) (b1)) (Q.mul (a1) (b3))) (Q.add (Q.mul (a2) (b0)) (Q.mul (a3) (b2))))) (Q.mul (Q.sub (Q.mul (a0) (a3)) (Q.mul (a1) (a2))) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2))))) ∧ (∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b = 1 → a = 1 ∧ b = 1)) ∧
    ([0, 1, 0, 0, 0, 0, 0].all (· == 0) = false ∧ [0, 0, 0, 0, 0, 0, 0].all (· == 0) = true ∧ [0, 1, 0, 0, 0, 0, 0].length = 7) ∧
    (∀ E g V W : Q, Q.eq (Q.add (Q.mul (Q.mul (g) (E)) (V)) (Q.mul (E) (W))) (Q.mul (E) (Q.add (W) (Q.mul (g) (V))))) ∧
    (∀ (σ : Type) (held Xi0 : σ → Prop), (∀ s, held s → Xi0 s) → (∃ s, held s) → ∃ s, Xi0 s) ∧
    (∀ (g : Nat → Nat → Nat) (ξ : Nat → Nat), (∀ i, g i 0 = 0) → (∀ i a b, a < b → g i a < g i b) → ((∀ i, i < 7 → g i (ξ i) = 0) ↔ (∀ i, i < 7 → ξ i = 0))) ∧
    (∀ c x r : Nat, 0 < c → 0 < x → 0 < r + c * x) ∧
    (∀ (P : Nat → Prop) (Z : Prop), (∀ i, i < 7 → P i → Z) → (Z → ∀ i, i < 7 → P i) → (∀ i, i < 7 → (P i ↔ Z)) ∧ ((∀ i, i < 7 → P i) ↔ Z)) ∧
    ((∀ a0 a1 a2 a3 b0 b1 b2 b3 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b2))) (Q.add (Q.mul (a2) (b1)) (Q.mul (a3) (b3)))) (Q.mul (Q.add (Q.mul (a0) (b1)) (Q.mul (a1) (b3))) (Q.add (Q.mul (a2) (b0)) (Q.mul (a3) (b2))))) (Q.mul (Q.sub (Q.mul (a0) (a3)) (Q.mul (a1) (a2))) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2))))) ∧ (∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b = 1 → a = 1 ∧ b = 1)) ∧
    (∀ (F : Type) (R : List F → F → Prop) (X Y : F → Prop) (φ : F), (∀ x, X x → Y x) → Cn R X φ → Cn R Y φ) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E : F → Prop) (L : Nat → F), (∀ n, E (L n) ∨ Cn R (fun φ => ∃ k, k < n ∧ φ = L k) (L n)) → ∀ n, Cn R E (L n)) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E U : F → Prop) (φ : F), (∀ e, E e → U e) → E φ → Cn R U φ) ∧
    (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt))) ∧
    ((∀ c : Q, Q.eq (qsum ((List.range 6).map fun _ => c)) (Q.mul (qi 6) c)) ∧ (∀ g : Q, Q.eq (Q.mul (Q.mul g (Q.recip (qi 6))) (qi 6)) g)) ∧
    (∀ c : Q, Q.eq (Q.mul (Q.recip (qi 6)) (qsum ((List.range 6).map fun _ => c))) c) ∧
    (((∀ c : Q, Q.eq (qsum ((List.range 6).map fun _ => c)) (Q.mul (qi 6) c)) ∧ (∀ g : Q, Q.eq (Q.mul (Q.mul g (Q.recip (qi 6))) (qi 6)) g)) ∧ (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt)))) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E U : F → Prop), (∀ u, U u → Cn R E u) → (∀ e, E e → Cn R U e) → ∀ φ, Cn R E φ ↔ Cn R U φ) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E U : F → Prop), (∀ u, U u → Cn R E u) → (∀ e, E e → Cn R U e) → ∀ φ, (Cn R (Cn R U) φ ↔ Cn R U φ) ∧ (Cn R U φ ↔ Cn R E φ)) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E : F → Prop), (∀ T : F → Prop, (∀ φ, T φ ↔ Cn R T φ) → (∀ φ, T φ → Cn R E φ) → (∀ e, E e → Cn R T e) → ∀ φ, T φ ↔ Cn R E φ) ∧ (∃ T : F → Prop, (∀ φ, T φ ↔ Cn R T φ) ∧ (∀ φ, T φ → Cn R E φ) ∧ (∀ e, E e → Cn R T e))) ∧
    (∀ (F : Type) (R : List F → F → Prop) (E T : F → Prop), (∀ φ, T φ ↔ Cn R T φ) → ¬ (∀ φ, T φ ↔ Cn R E φ) → ¬ ((∀ φ, T φ → Cn R E φ) ∧ (∀ e, E e → Cn R T e))) ∧
    ((List.range 13).all (fun i => ((([] : List Nat) :: (List.range 12).map (fun j => [j])).getD i []).all fun d => decide (d < i)) = true ∧ (([] : List Nat) :: (List.range 12).map (fun j => [j])).length = 13) ∧
    (∀ a b c d : Q, Q.eq (dot (⟨Q.zero, Q.zero⟩ : Pt) (⟨Q.add (Q.mul a (⟨Q.zero, Q.zero⟩ : Pt).x) (Q.mul b (⟨Q.zero, Q.zero⟩ : Pt).y), Q.add (Q.mul c (⟨Q.zero, Q.zero⟩ : Pt).x) (Q.mul d (⟨Q.zero, Q.zero⟩ : Pt).y)⟩ : Pt)) Q.zero) ∧
    (∀ (α β : Type) (C : α → β), (∀ x, C x = C x) ∧ (∀ x y, C x = C y → C y = C x) ∧ (∀ x y z, C x = C y → C y = C z → C x = C z)) ∧
    (∀ xs : List Nat, xs.foldr (fun x s => x * x + s) 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧
    ((List.range 6).all (fun k => decide (Q.eq (Q.div (dot (loc (k + 1)) (loc (k + 1))) (dot (loc (k + 1)) (loc (k + 1)))) Q.one)) = true ∧ pos49.all (fun p => decide (Q.le (Q.mul (dot (loc p.1) (loc p.2)) (dot (loc p.1) (loc p.2))) (Q.mul (dot (loc p.1) (loc p.1)) (dot (loc p.2) (loc p.2))))) = true) ∧
    (Q.eq (dot pA (pt 1 2)) Q.zero ∧ Q.eq (dot pB (pt 2 1)) Q.zero) ∧
    ((List.range 6).all (fun k => decide (Q.eq (Q.div (dot (loc (k + 1)) (⟨Q.neg (loc (k + 1)).x, Q.neg (loc (k + 1)).y⟩ : Pt)) (dot (loc (k + 1)) (loc (k + 1)))) (Q.neg Q.one))) = true) ∧
    (∀ G m1 m2 r : Q, Q.eq (Q.mul (Q.neg (Q.mul (G) (Q.mul (m1) (m2)))) (Q.mul (Q.one) (Q.recip r))) (Q.mul (Q.neg (Q.mul (G) (Q.mul (m1) (m2)))) (Q.recip r))) ∧
    (∀ (α : Type) (R : α → Prop) (n : α), (∀ x, R x → (R x ∨ x = n)) ∧ (R n ∨ n = n)) ∧
    (∀ xs : List Nat, xs.foldr nmax 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧
    (∀ m v : Q, Q.eq (Q.mul (Q.neg (Q.mul (Q.mul (Q.inv 1) (m)) (qi (-1)))) (Q.mul (v) (v))) (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (v) (v)))) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 22 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 7 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 8 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 9 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 11 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 12 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 13 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 15 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 16 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 17 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 18 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 19 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 20 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 22 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 7 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 8 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 9 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 11 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 12 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 13 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 7 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 11 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 15 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 16 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 17 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 8 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 12 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 15 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 18 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 19 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 9 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 13 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 16 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 18 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 20 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 17 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 19 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 20 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 26 Q.zero)))))) ∧
    (∀ z : List Q, Q.eq (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.add (z.getD 28 Q.zero) (Q.zero)) (Q.mul (z.getD 21 Q.zero) (z.getD 21 Q.zero))) (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (Q.add (z.getD 29 Q.zero) (Q.zero)) (Q.mul (z.getD 22 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 7 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 8 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 9 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (Q.add (z.getD 30 Q.zero) (Q.zero)) (Q.mul (z.getD 23 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 11 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 12 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 13 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 7 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 11 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (Q.add (z.getD 31 Q.zero) (Q.zero)) (Q.mul (z.getD 24 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 15 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 16 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 17 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 8 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 12 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 15 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (Q.add (z.getD 32 Q.zero) (Q.zero)) (Q.mul (z.getD 25 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 18 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 19 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 9 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 13 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 16 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 18 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (Q.add (z.getD 33 Q.zero) (Q.zero)) (Q.mul (z.getD 26 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 20 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 21 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 17 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 19 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 20 Q.zero) (Q.mul (z.getD 27 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (Q.add (z.getD 34 Q.zero) (Q.zero)) (Q.mul (z.getD 27 Q.zero) (z.getD 27 Q.zero))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.mul (Q.inv 1) (z.getD 28 Q.zero)) (Q.mul (z.getD 21 Q.zero) (z.getD 21 Q.zero))) (Q.mul (Q.mul (Q.inv 1) (z.getD 29 Q.zero)) (Q.mul (z.getD 22 Q.zero) (z.getD 22 Q.zero)))) (Q.mul (Q.mul (Q.inv 1) (z.getD 30 Q.zero)) (Q.mul (z.getD 23 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (Q.mul (Q.inv 1) (z.getD 31 Q.zero)) (Q.mul (z.getD 24 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (Q.mul (Q.inv 1) (z.getD 32 Q.zero)) (Q.mul (z.getD 25 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (Q.mul (Q.inv 1) (z.getD 33 Q.zero)) (Q.mul (z.getD 26 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (Q.mul (Q.inv 1) (z.getD 34 Q.zero)) (Q.mul (z.getD 27 Q.zero) (z.getD 27 Q.zero)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 22 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 3 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 4 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 5 Q.zero) (Q.mul (z.getD 21 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 6 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 23 Q.zero)))) (Q.mul (z.getD 7 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 8 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 9 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.mul (z.getD 22 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 11 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 24 Q.zero)))) (Q.mul (z.getD 12 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 13 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 14 Q.zero) (Q.mul (z.getD 23 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 15 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 25 Q.zero)))) (Q.mul (z.getD 16 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 17 Q.zero) (Q.mul (z.getD 24 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 18 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 26 Q.zero)))) (Q.mul (z.getD 19 Q.zero) (Q.mul (z.getD 25 Q.zero) (z.getD 27 Q.zero)))) (Q.mul (z.getD 20 Q.zero) (Q.mul (z.getD 26 Q.zero) (z.getD 27 Q.zero)))))) ∧
    (∀ m00 m01 m02 m11 m12 m22 x0 x1 x2 h : Q, Q.eq (Q.sub (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (m00) (Q.mul (Q.add (x0) (h)) (Q.add (x0) (h)))) (Q.mul (m01) (Q.mul (Q.add (x0) (h)) (x1)))) (Q.mul (m02) (Q.mul (Q.add (x0) (h)) (x2)))) (Q.mul (m01) (Q.mul (x1) (Q.add (x0) (h))))) (Q.mul (m11) (Q.mul (x1) (x1)))) (Q.mul (m12) (Q.mul (x1) (x2)))) (Q.mul (m02) (Q.mul (x2) (Q.add (x0) (h))))) (Q.mul (m12) (Q.mul (x2) (x1)))) (Q.mul (m22) (Q.mul (x2) (x2))))) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (m00) (Q.mul (x0) (x0))) (Q.mul (m01) (Q.mul (x0) (x1)))) (Q.mul (m02) (Q.mul (x0) (x2)))) (Q.mul (m01) (Q.mul (x1) (x0)))) (Q.mul (m11) (Q.mul (x1) (x1)))) (Q.mul (m12) (Q.mul (x1) (x2)))) (Q.mul (m02) (Q.mul (x2) (x0)))) (Q.mul (m12) (Q.mul (x2) (x1)))) (Q.mul (m22) (Q.mul (x2) (x2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.mul (m00) (x0)) (Q.mul (m01) (x1))) (Q.mul (m02) (x2)))) (Q.mul (Q.mul (Q.inv 1) (m00)) (Q.mul (h) (h))))) ∧
    ((∀ S P m k S0 A h : Q, Q.eq (Q.sub (Q.sub (Q.sub (Q.neg (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (P) (P)))) (Q.mul (Q.mul (Q.inv 1) (k)) (Q.mul (Q.sub (Q.add (S) (h)) (S0)) (Q.sub (Q.add (S) (h)) (S0))))) (Q.mul (Q.add (S) (h)) (A))) (Q.sub (Q.sub (Q.neg (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (P) (P)))) (Q.mul (Q.mul (Q.inv 1) (k)) (Q.mul (Q.sub (S) (S0)) (Q.sub (S) (S0))))) (Q.mul (S) (A)))) (Q.sub (Q.mul (h) (Q.sub (Q.neg (Q.mul (k) (Q.sub (S) (S0)))) (A))) (Q.mul (Q.mul (Q.inv 1) (k)) (Q.mul (h) (h))))) ∧ (∀ S P m k S0 A h : Q, Q.eq (Q.sub (Q.sub (Q.sub (Q.neg (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (Q.add (P) (h)) (Q.add (P) (h))))) (Q.mul (Q.mul (Q.inv 1) (k)) (Q.mul (Q.sub (S) (S0)) (Q.sub (S) (S0))))) (Q.mul (S) (A))) (Q.sub (Q.sub (Q.neg (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (P) (P)))) (Q.mul (Q.mul (Q.inv 1) (k)) (Q.mul (Q.sub (S) (S0)) (Q.sub (S) (S0))))) (Q.mul (S) (A)))) (Q.sub (Q.mul (h) (Q.neg (Q.mul (m) (P)))) (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (h) (h)))))) ∧
    ((∀ m Sd G V L D : Q, Q.eq (Q.sub (Q.mul (Q.mul (m) (Sd)) (Sd)) (Q.add (Q.sub (Q.sub (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (Sd) (Sd))) (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (G) (G)))) (V)) (Q.mul (L) (D)))) (Q.sub (Q.add (Q.add (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (Sd) (Sd))) (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (G) (G)))) (V)) (Q.mul (L) (D)))) ∧ (∀ m Sd : Q, Q.eq (Q.mul (Q.mul (m) (Sd)) (Q.mul (m) (Sd))) (Q.mul (Q.mul (qi 2) (m)) (Q.mul (Q.mul (Q.inv 1) (m)) (Q.mul (Sd) (Sd)))))) ∧
    ((0 : Int) * 0 - 1 * (-1) = 1) ∧
    (∀ Hq Hp Yq Yp : Q, Q.eq (Q.sub (Q.mul (Hp) (Yp)) (Q.mul (Q.neg (Hq)) (Yq))) (Q.add (Q.mul (Hq) (Yq)) (Q.mul (Hp) (Yp)))) ∧
    (∀ E H : Q, Q.eq (Q.sub (Q.add (Q.neg (E)) (H)) (Q.sub (H) (E))) (Q.zero)) ∧
    (∀ m v a Vp : Q, Q.eq (Q.add (Q.mul (Q.mul (m) (v)) (a)) (Q.mul (Vp) (v))) (Q.mul (v) (Q.add (Q.mul (m) (a)) (Vp)))) ∧
    (∀ L0 L1 L2 c0 c1 c2 : Q, Q.eq (Q.sub (Q.add (Q.mul (L1) (c1)) (Q.mul (L0) (c2))) (Q.add (Q.mul (L2) (c0)) (Q.mul (L1) (c1)))) (Q.sub (Q.mul (L0) (c2)) (Q.mul (L2) (c0)))) ∧
    (∀ xs : List Nat, xs.foldr (fun x s => x * x + s) 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧
    ((∀ P0 P1 P2 B0 B1 B2 h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.mul (Q.sub (P0) (Q.add (B0) (h))) (Q.sub (P0) (Q.add (B0) (h)))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2))))) (Q.add (Q.mul (Q.mul (qi 2) (h)) (Q.sub (B0) (P0))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (Q.add (B1) (h))) (Q.sub (P1) (Q.add (B1) (h))))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2))))) (Q.add (Q.mul (Q.mul (qi 2) (h)) (Q.sub (B1) (P1))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (Q.add (B2) (h))) (Q.sub (P2) (Q.add (B2) (h))))) (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2))))) (Q.add (Q.mul (Q.mul (qi 2) (h)) (Q.sub (B2) (P2))) (Q.mul (h) (h))))) ∧
    ((∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (Q.add (B0) (h))) (Q.sub (P0) (Q.add (B0) (h)))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (Q.add (B0) (h))) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (Q.add (B0) (h))) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (Q.add (B0) (h))) (Q.mul (A1) (B1))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B0) (P0))) (Q.mul (lm) (S0))) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (Q.add (B1) (h))) (Q.sub (P1) (Q.add (B1) (h))))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (Q.add (B1) (h)))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (Q.add (B1) (h)))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (Q.add (B1) (h)))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B1) (P1))) (Q.mul (lm) (S1))) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (Q.add (B2) (h))) (Q.sub (P2) (Q.add (B2) (h))))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (Q.add (B2) (h)))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (Q.add (B2) (h)))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (Q.add (B2) (h)))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B2) (P2))) (Q.mul (lm) (S2))) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))) (Q.mul (h) (h))))) ∧
    (∀ a b : Nat, a ≤ b → b ≤ a → a = b) ∧
    (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))))) (Q.sub (P0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0))))))) (Q.mul (Q.sub (P1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))))) (Q.sub (P1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))))))) (Q.mul (Q.sub (P2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))))) (Q.sub (P2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))))))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))))) (Q.mul (S1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1))))))) (Q.mul (S2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2))))))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))))) (Q.mul (T1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1))))))) (Q.mul (T2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2))))))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))))) (Q.mul (A1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1))))))) (Q.mul (A2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))))))))) (Q.add (Q.add (Q.mul (Q.sub (B0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))))) (Q.sub (B0) (Q.sub (P0) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S0)) (Q.mul (ls) (T0))) (Q.mul (la) (A0))))))) (Q.mul (Q.sub (B1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))))) (Q.sub (B1) (Q.sub (P1) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S1)) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))))))) (Q.mul (Q.sub (B2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))))) (Q.sub (B2) (Q.sub (P2) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (lm) (S2)) (Q.mul (ls) (T2))) (Q.mul (la) (A2))))))))) ∧
    (∀ P0 P1 P2 B0 B1 B2 : Q, Q.eq (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.add (Q.sub (Q.add (Q.add (Q.mul (B0) (B0)) (Q.mul (B1) (B1))) (Q.mul (B2) (B2))) (Q.mul (qi 2) (Q.add (Q.add (Q.mul (P0) (B0)) (Q.mul (P1) (B1))) (Q.mul (P2) (B2))))) (Q.add (Q.add (Q.mul (P0) (P0)) (Q.mul (P1) (P1))) (Q.mul (P2) (P2))))) ∧
    (∀ k z h : Q, Q.eq (Q.sub (Q.mul (k) (Q.add (z) (h))) (Q.mul (k) (z))) (Q.mul (k) (h))) ∧
    (∀ B x1 x2 : Q, Q.eq (Q.add (Q.mul (Q.inv 1) (Q.mul (Q.sub (Q.mul (B) (x1)) (Q.mul (Q.inv 1) (Q.add (Q.mul (B) (x1)) (Q.mul (B) (x2))))) (Q.sub (Q.mul (B) (x1)) (Q.mul (Q.inv 1) (Q.add (Q.mul (B) (x1)) (Q.mul (B) (x2))))))) (Q.mul (Q.inv 1) (Q.mul (Q.sub (Q.mul (B) (x2)) (Q.mul (Q.inv 1) (Q.add (Q.mul (B) (x1)) (Q.mul (B) (x2))))) (Q.sub (Q.mul (B) (x2)) (Q.mul (Q.inv 1) (Q.add (Q.mul (B) (x1)) (Q.mul (B) (x2)))))))) (Q.mul (Q.mul (B) (B)) (Q.add (Q.mul (Q.inv 1) (Q.mul (Q.sub (x1) (Q.mul (Q.inv 1) (Q.add (x1) (x2)))) (Q.sub (x1) (Q.mul (Q.inv 1) (Q.add (x1) (x2)))))) (Q.mul (Q.inv 1) (Q.mul (Q.sub (x2) (Q.mul (Q.inv 1) (Q.add (x1) (x2)))) (Q.sub (x2) (Q.mul (Q.inv 1) (Q.add (x1) (x2))))))))) ∧
    (∀ (g : Nat → Nat → Nat) (ξ : Nat → Nat), (∀ i, g i 0 = 0) → (∀ i a b, a < b → g i a < g i b) → ((∀ i, i < 7 → g i (ξ i) = 0) ↔ (∀ i, i < 7 → ξ i = 0))) ∧
    ((∀ xs : List Nat, xs.foldr nmax 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧ (∀ (g : Nat → Nat → Nat) (ξ : Nat → Nat), (∀ i, g i 0 = 0) → (∀ i a b, a < b → g i a < g i b) → ((∀ i, i < 7 → g i (ξ i) = 0) ↔ (∀ i, i < 7 → ξ i = 0)))) ∧
    (∀ m00 m01 m02 m11 m12 m22 x0 x1 x2 h : Q, Q.eq (Q.sub (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (m00) (Q.mul (Q.add (x0) (h)) (Q.add (x0) (h)))) (Q.mul (m01) (Q.mul (Q.add (x0) (h)) (x1)))) (Q.mul (m02) (Q.mul (Q.add (x0) (h)) (x2)))) (Q.mul (m01) (Q.mul (x1) (Q.add (x0) (h))))) (Q.mul (m11) (Q.mul (x1) (x1)))) (Q.mul (m12) (Q.mul (x1) (x2)))) (Q.mul (m02) (Q.mul (x2) (Q.add (x0) (h))))) (Q.mul (m12) (Q.mul (x2) (x1)))) (Q.mul (m22) (Q.mul (x2) (x2))))) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (m00) (Q.mul (x0) (x0))) (Q.mul (m01) (Q.mul (x0) (x1)))) (Q.mul (m02) (Q.mul (x0) (x2)))) (Q.mul (m01) (Q.mul (x1) (x0)))) (Q.mul (m11) (Q.mul (x1) (x1)))) (Q.mul (m12) (Q.mul (x1) (x2)))) (Q.mul (m02) (Q.mul (x2) (x0)))) (Q.mul (m12) (Q.mul (x2) (x1)))) (Q.mul (m22) (Q.mul (x2) (x2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.mul (m00) (x0)) (Q.mul (m01) (x1))) (Q.mul (m02) (x2)))) (Q.mul (Q.mul (Q.inv 1) (m00)) (Q.mul (h) (h))))) ∧
    ((∀ x0 x1 x2 x3 x4 x5 x6 L : Q, Q.eq (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (L) (Q.mul (x0) (x0))) (Q.mul (L) (Q.mul (x1) (x1)))) (Q.mul (L) (Q.mul (x2) (x2)))) (Q.mul (L) (Q.mul (x3) (x3)))) (Q.mul (L) (Q.mul (x4) (x4)))) (Q.mul (L) (Q.mul (x5) (x5)))) (Q.mul (L) (Q.mul (x6) (x6))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.add (x0) (h)) (Q.add (x0) (h))) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x0) (h))) (Q.mul (L) (Q.mul (h) (h))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (Q.add (x1) (h)) (Q.add (x1) (h)))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x1) (h))) (Q.mul (L) (Q.mul (h) (h))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (Q.add (x2) (h)) (Q.add (x2) (h)))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x2) (h))) (Q.mul (L) (Q.mul (h) (h))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (Q.add (x3) (h)) (Q.add (x3) (h)))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x3) (h))) (Q.mul (L) (Q.mul (h) (h))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (Q.add (x4) (h)) (Q.add (x4) (h)))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x4) (h))) (Q.mul (L) (Q.mul (h) (h))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (Q.add (x5) (h)) (Q.add (x5) (h)))) (Q.mul (x6) (x6)))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x5) (h))) (Q.mul (L) (Q.mul (h) (h))))) ∧ (∀ x0 x1 x2 x3 x4 x5 x6 L h : Q, Q.eq (Q.sub (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (Q.add (x6) (h)) (Q.add (x6) (h))))) (Q.mul (L) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6))))) (Q.add (Q.mul (Q.mul (qi 2) (L)) (Q.mul (x6) (h))) (Q.mul (L) (Q.mul (h) (h)))))) ∧
    (∀ c x r : Nat, 0 < c → 0 < x → 0 < r + c * x) ∧
    (∀ (P : Nat → Prop) (Z : Prop), (∀ i, i < 7 → P i → Z) → (Z → ∀ i, i < 7 → P i) → (∀ i, i < 7 → (P i ↔ Z)) ∧ ((∀ i, i < 7 → P i) ↔ Z)) ∧
    ((∀ a0 a1 a2 a3 b0 b1 b2 b3 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b2))) (Q.add (Q.mul (a2) (b1)) (Q.mul (a3) (b3)))) (Q.mul (Q.add (Q.mul (a0) (b1)) (Q.mul (a1) (b3))) (Q.add (Q.mul (a2) (b0)) (Q.mul (a3) (b2))))) (Q.mul (Q.sub (Q.mul (a0) (a3)) (Q.mul (a1) (a2))) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2))))) ∧ (∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b = 1 → a = 1 ∧ b = 1)) ∧
    ((∀ E g V W : Q, Q.eq (Q.add (Q.mul (Q.mul (g) (E)) (V)) (Q.mul (E) (W))) (Q.mul (E) (Q.add (W) (Q.mul (g) (V))))) ∧ (∀ s E : Q, Q.eq (Q.mul (Q.mul (s) (E)) (Q.mul (s) (E))) (Q.mul (Q.mul (s) (s)) (Q.mul (E) (E))))) ∧
    ((∀ (α : Type) (R : Nat → α → Prop) (r : Nat → α), (∀ n x, R (n + 1) x ↔ R n x ∨ x = r (n + 1)) → ∀ m k x, R m x → R (m + k) x) ∧ (∀ i : Nat, ¬ i < i) ∧ (∀ i j k : Nat, i < j → j < k → i < k) ∧ (∀ i j : Nat, i < j ∨ i = j ∨ j < i)) ∧
    (∀ a g v : Q, Q.eq (Q.sub (Q.add (a) (Q.mul (g) (Q.mul (v) (v)))) (Q.zero)) (Q.add (a) (Q.mul (g) (Q.mul (v) (v))))) ∧
    ((∀ m s : Q, Q.eq (Q.add (Q.mul (Q.inv 1) (Q.mul (Q.add (m) (s)) (Q.add (m) (s)))) (Q.mul (Q.inv 1) (Q.mul (Q.sub (m) (s)) (Q.sub (m) (s))))) (Q.add (Q.mul (m) (m)) (Q.mul (s) (s)))) ∧ (∀ m s g v : Q, Q.eq (Q.add (Q.mul (Q.inv 1) (Q.mul (g) (Q.mul (Q.add (v) (s)) (Q.add (v) (s))))) (Q.mul (Q.inv 1) (Q.mul (g) (Q.mul (Q.sub (v) (s)) (Q.sub (v) (s)))))) (Q.add (Q.mul (g) (Q.mul (v) (v))) (Q.mul (g) (Q.mul (s) (s)))))) ∧
    (∀ x0 x1 x2 x3 x4 x5 x6 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.zero) (x0)) (Q.mul (Q.zero) (x1))) (Q.mul (Q.zero) (x2))) (Q.mul (Q.zero) (x3))) (Q.mul (Q.zero) (x4))) (Q.mul (Q.zero) (x5))) (Q.mul (Q.zero) (x6))) (Q.zero)) ∧
    (Ph.eq (Ph.sub (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one) Ph.zero ∧ Ph.eq (Ph.sub (Ph.add (Ph.mul (Ph.sub Ph.zero phi) (Ph.sub Ph.zero phi)) (Ph.sub Ph.zero phi)) Ph.one) Ph.zero ∧ Ph.eq (Ph.add phiInv (Ph.sub Ph.zero phi)) (Ph.sub Ph.zero Ph.one) ∧ Ph.eq (Ph.mul phiInv (Ph.sub Ph.zero phi)) (Ph.sub Ph.zero Ph.one)) ∧
    (∀ g0 g1 g2 f0 f1 f2 x0 x1 y0 y1 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (Q.mul (x0) (x0))) (Q.mul (g1) (Q.mul (x0) (x1)))) (Q.mul (Q.zero) (Q.mul (x0) (y0)))) (Q.mul (Q.zero) (Q.mul (x0) (y1)))) (Q.mul (g1) (Q.mul (x1) (x0)))) (Q.mul (g2) (Q.mul (x1) (x1)))) (Q.mul (Q.zero) (Q.mul (x1) (y0)))) (Q.mul (Q.zero) (Q.mul (x1) (y1)))) (Q.mul (Q.zero) (Q.mul (y0) (x0)))) (Q.mul (Q.zero) (Q.mul (y0) (x1)))) (Q.mul (f0) (Q.mul (y0) (y0)))) (Q.mul (f1) (Q.mul (y0) (y1)))) (Q.mul (Q.zero) (Q.mul (y1) (x0)))) (Q.mul (Q.zero) (Q.mul (y1) (x1)))) (Q.mul (f1) (Q.mul (y1) (y0)))) (Q.mul (f2) (Q.mul (y1) (y1)))) (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (Q.mul (x0) (x0))) (Q.mul (g1) (Q.mul (x0) (x1)))) (Q.mul (g1) (Q.mul (x1) (x0)))) (Q.mul (g2) (Q.mul (x1) (x1)))) (Q.add (Q.add (Q.add (Q.mul (f0) (Q.mul (y0) (y0))) (Q.mul (f1) (Q.mul (y0) (y1)))) (Q.mul (f1) (Q.mul (y1) (y0)))) (Q.mul (f2) (Q.mul (y1) (y1)))))) ∧
    ((∀ c0 c1 c2 c3 c4 c5 : Q, Q.eq (Q.mul (Q.recip (qi 6)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi 2))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi 2))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi -2))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi 0)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi 2))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi -2))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi 2))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi 0)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi -2))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi 2))))) (Q.mul (c0) (qi 2))) ∧ (∀ c0 c1 c2 c3 c4 c5 : Q, Q.eq (Q.mul (Q.recip (qi 6)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi 0))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi 0)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi 2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi 2))))) (Q.mul (c0) (qi 0)))) ∧
    (∀ P R1 R2 R3 R4 : Q, Q.eq (Q.mul (Q.mul (Q.mul (Q.mul (qi 2) (P)) (R1)) (Q.mul (Q.mul (qi 2) (P)) (R2))) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (R3)) (Q.mul (Q.mul (qi 2) (P)) (R4)))) (Q.mul (Q.mul (qi 16) (Q.mul (Q.mul (P) (P)) (Q.mul (P) (P)))) (Q.mul (Q.mul (R1) (R2)) (Q.mul (R3) (R4))))) ∧
    (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt))) ∧
    (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt))) ∧
    (∀ g : Q, Q.eq (Q.mul (Q.neg (Q.mul (Q.inv 1) (g))) (Q.zero)) (Q.zero)) ∧
    (∀ g : Q, Q.eq (Q.mul (Q.neg (Q.mul (Q.inv 1) (g))) (Q.zero)) (Q.zero)) ∧
    (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt))) ∧
    ((∀ c : Q, Q.eq (qsum ((List.range 6).map fun _ => c)) (Q.mul (qi 6) c)) ∧ (∀ g : Q, Q.eq (Q.mul (Q.mul g (Q.recip (qi 6))) (qi 6)) g)) ∧
    ((∀ u0 u1 u2 u3 l : Q, Q.eq (Q.add (Q.sub (Q.mul (u0) (Q.sub (Q.mul (u3) (l)) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (u1) (Q.sub (Q.mul (u2) (l)) (Q.mul (Q.zero) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (u2) (Q.zero)) (Q.mul (u3) (Q.zero))))) (Q.mul (Q.sub (Q.mul (u0) (u3)) (Q.mul (u1) (u2))) (l))) ∧ (0 : Int) * (-1) - (-1) * 1 = 1) ∧
    ((1 : Int) - 0 + 1 - 0 + 1 = 3) ∧
    (Q.eq (Q.mul (qf 11 3) (qi 3)) (qi 11) ∧ Q.eq (Q.mul (qf 4 3) (Q.inv 1)) (qf 2 3) ∧ Q.eq (Q.sub (qi 11) (Q.mul (qf 2 3) (qi 6))) (qi 7)) ∧
    ((∀ c0 c1 c2 c3 c4 c5 : Q, Q.eq (Q.mul (Q.recip (qi 6)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi 2))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi 2))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi -2))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi 0)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi 2))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi -2))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi 2))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi 0)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 2)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi -2))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi 2))))) (Q.mul (c0) (qi 2))) ∧ (∀ c0 c1 c2 c3 c4 c5 : Q, Q.eq (Q.mul (Q.recip (qi 6)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi 0))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 2))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi -2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi 0))) (Q.mul (c2) (qi 0))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 0))) (Q.mul (c5) (qi 0)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi 2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi -2))) (Q.mul (c5) (qi 2)))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (c0) (qi 0)) (Q.mul (c1) (qi -2))) (Q.mul (c2) (qi -2))) (Q.mul (c3) (qi 0))) (Q.mul (c4) (qi 2))) (Q.mul (c5) (qi 2))))) (Q.mul (c0) (qi 0)))) ∧
    (((∀ c : Q, Q.eq (qsum ((List.range 6).map fun _ => c)) (Q.mul (qi 6) c)) ∧ (∀ g : Q, Q.eq (Q.mul (Q.mul g (Q.recip (qi 6))) (qi 6)) g)) ∧ (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt)))) ∧
    ((List.range 6).all (fun n => (List.range 6).all fun k => decide (Pt.eq ((fun (n k : Nat) => (⟨Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).x), Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).y)⟩ : Pt)) n k) (pscl (qi (ap [0, 1, 3, 4, 3, 1] n)) (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA)))) = true) ∧
    (∀ k x y : Q, Q.eq (Q.mul (k) (Q.add (Q.sub (Q.mul (Q.sub (x) (Q.zero)) (Q.sub (x) (Q.zero))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.sub (x) (Q.zero)) (Q.sub (y) (Q.zero))) (Q.mul (Q.sub (y) (Q.zero)) (Q.sub (x) (Q.zero)))))) (Q.mul (Q.sub (y) (Q.zero)) (Q.sub (y) (Q.zero))))) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y))))) ∧
    (∀ k x y : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y)))) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y))))) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y))))) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y))))) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y))))) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y))))) (Q.mul (qi 6) (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y)))))) ∧
    (∀ k P Ps h : Q, Q.eq (Q.sub (Q.neg (Q.mul (k) (Q.mul (Q.sub (Q.add (P) (h)) (Ps)) (Q.sub (Q.add (P) (h)) (Ps))))) (Q.neg (Q.mul (k) (Q.mul (Q.sub (P) (Ps)) (Q.sub (P) (Ps)))))) (Q.sub (Q.mul (h) (Q.neg (Q.mul (Q.mul (qi 2) (k)) (Q.sub (P) (Ps))))) (Q.mul (k) (Q.mul (h) (h))))) ∧
    (∀ aS aF gx gy : Q, Q.eq (Q.add (Q.sub (Q.mul (Q.mul (aS) (gx)) (Q.mul (aF) (gx))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.mul (aS) (gx)) (Q.mul (aF) (gy))) (Q.mul (Q.mul (aS) (gy)) (Q.mul (aF) (gx)))))) (Q.mul (Q.mul (aS) (gy)) (Q.mul (aF) (gy)))) (Q.mul (Q.mul (aS) (aF)) (Q.add (Q.sub (Q.mul (gx) (gx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (gx) (gy)) (Q.mul (gy) (gx))))) (Q.mul (gy) (gy))))) ∧
    ((List.range 6).all (fun k => decide (Q.eq (Q.mul (Q.div (Q.mul (qi 3) (dot pA (loc (k + 1)))) (dot (loc (k + 1)) (loc (k + 1)))) (dot (loc (k + 1)) (loc (k + 1)))) (Q.mul (qi 3) (dot pA (loc (k + 1)))))) = true) ∧
    (∀ l k : Nat, 4 * l = k → 0 < k → 0 < l) ∧
    (∀ k c x l : Q, Q.eq (Q.add (Q.mul (Q.sub (k) (c)) (x)) (Q.mul (l) (Q.mul (x) (x)))) (Q.add (Q.mul (Q.neg (Q.sub (c) (k))) (x)) (Q.mul (l) (Q.mul (x) (x))))) ∧
    ((∀ a b r : Q, Q.eq (Q.add (Q.mul (Q.mul (qi 2) (a)) (r)) (Q.mul (Q.mul (qi 4) (b)) (Q.mul (Q.mul (r) (r)) (r)))) (Q.mul (Q.mul (qi 2) (r)) (Q.add (a) (Q.mul (Q.mul (qi 2) (b)) (Q.mul (r) (r)))))) ∧ (∀ b r : Q, Q.eq (Q.mul (Q.mul (qi 2) (b)) (Q.mul __V2__ __V2__)) (Q.neg (Q.neg (Q.mul (Q.mul (qi 2) (b)) (Q.mul __V2__ __V2__)))))) ∧
    (∀ l v : Q, Q.eq (Q.mul (Q.mul (qi 2) (l)) (Q.mul (Q.mul (v) (v)) (Q.inv 1))) (Q.mul (l) (Q.mul (v) (v)))) ∧
    (∀ v : Q, Q.eq (Q.mul (Q.mul (Q.add (v) (Q.zero)) (Q.add (v) (Q.zero))) (Q.inv 1)) (Q.mul (Q.mul (v) (v)) (Q.inv 1))) ∧
    (∀ (D0 End V0 : Prop), (D0 → End) → ¬ End → (V0 → D0) → ¬ D0 ∧ ¬ V0) ∧
    ((∀ g X v h t : Q, Q.eq (Q.neg (Q.mul (Q.mul (g) (X)) (Q.mul (Q.add (v) (h)) (t)))) (Q.sub (Q.mul (Q.neg (Q.mul (Q.mul (g) (v)) (t))) (X)) (Q.mul (Q.mul (Q.mul (g) (h)) (t)) (X)))) ∧ (∀ g v l : Q, Q.eq (Q.mul (Q.mul (Q.mul (g) (g)) (Q.mul (Q.mul (l) (l)) (Q.inv 1))) (Q.mul (qi 2) __V5__)) (Q.mul (Q.mul (g) (g)) (Q.mul __V5__ (Q.mul (l) (l)))))) ∧
    ((∀ m l v h : Q, Q.eq (Q.add (Q.mul (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.add (v) (h)) (Q.add (v) (h)))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (Q.add (v) (h)) (Q.add (v) (h))) (Q.mul (Q.add (v) (h)) (Q.add (v) (h)))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (v) (v))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (v) (v)) (Q.mul (v) (v))))) (Q.mul (Q.add (Q.mul (Q.neg (m)) (v)) (Q.mul (l) (Q.mul (Q.mul (v) (v)) (v)))) (h))) (Q.mul (Q.add (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.mul (qf 3 2) (l)) (Q.mul (v) (v)))) (Q.mul (h) (h)))) (Q.mul (Q.mul (l) (v)) (Q.mul (Q.mul (h) (h)) (h)))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (h) (h)) (Q.mul (h) (h)))))) ∧ (∀ m l v : Q, Q.eq (Q.mul (qi 2) (Q.add (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.mul (qf 3 2) (l)) (Q.mul (v) (v))))) (Q.add (Q.neg (m)) (Q.mul (qi 3) (Q.mul (l) (Q.mul (v) (v)))))) ∧ (∀ M : Q, Q.eq (Q.add (Q.neg (M)) (Q.mul (qi 3) (M))) (Q.mul (qi 2) (M)))) ∧
    (Q.eq (Q.mul (Q.inv 1) (Q.mul (qf 626 5) (qf 626 5))) (Q.mul (Q.mul (qf 313 5) (qf 313 5)) (qi 2)) ∧ Q.eq (Q.div (qi 12520) (qi 100)) (qf 626 5) ∧ Q.eq (Q.div (Q.mul (qf 626 5) (qf 626 5)) (Q.mul (qi 2) (Q.mul (qf 12311 50) (qf 12311 50)))) (qf 19593800 151560721) ∧ Q.eq (Q.div (qi 24622) (qi 100)) (qf 12311 50)) ∧
    ((∀ M : Q, Q.eq (Q.add (Q.neg (Q.mul (qi 2) (M))) (Q.mul (qi 12) (Q.mul (M) (Q.inv 1)))) (Q.mul (qi 4) (M))) ∧ [0, 1, 0, 0, 0, 0, 0].any (· != 0) = true) ∧
    (∀ r : Q, Q.eq (Q.mul (Q.sub (Q.one) (r)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.one) (Q.mul (Q.one) (r))) (Q.mul (Q.mul (Q.one) (r)) (r))) (Q.mul (Q.mul (Q.mul (Q.one) (r)) (r)) (r))) (Q.mul (Q.mul (Q.mul (Q.mul (Q.one) (r)) (r)) (r)) (r))) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.one) (r)) (r)) (r)) (r)) (r))) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.one) (r)) (r)) (r)) (r)) (r)) (r)))) (Q.sub (Q.one) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (Q.one) (r)) (r)) (r)) (r)) (r)) (r)) (r)))) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.sub (z.getD 12 Q.zero) (z.getD 5 Q.zero)) (Q.sub (z.getD 21 Q.zero) (z.getD 12 Q.zero))) (Q.sub (z.getD 5 Q.zero) (z.getD 21 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 13 Q.zero) (z.getD 6 Q.zero)) (Q.sub (z.getD 31 Q.zero) (z.getD 13 Q.zero))) (Q.sub (z.getD 6 Q.zero) (z.getD 31 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 23 Q.zero) (z.getD 8 Q.zero)) (Q.sub (z.getD 32 Q.zero) (z.getD 23 Q.zero))) (Q.sub (z.getD 8 Q.zero) (z.getD 32 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 26 Q.zero) (z.getD 18 Q.zero)) (Q.sub (z.getD 35 Q.zero) (z.getD 26 Q.zero))) (Q.sub (z.getD 18 Q.zero) (z.getD 35 Q.zero))) Q.zero) ∧
    (∀ d0 d1 d2 d3 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (d0) (d1)) (d2)) (d3)) (Q.add (Q.add (Q.add (Q.zero) (Q.zero)) (Q.zero)) (Q.zero))) (Q.add (Q.add (Q.add (d0) (d1)) (d2)) (d3))) ∧
    (∀ z : List Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 0 Q.zero)) (Q.mul (Q.one) (z.getD 4 Q.zero))) (Q.mul (Q.one) (z.getD 7 Q.zero))) (Q.mul (Q.one) (z.getD 9 Q.zero))) (Q.mul (qi (-1)) (Q.add (Q.add (Q.add (z.getD 0 Q.zero) (z.getD 11 Q.zero)) (z.getD 22 Q.zero)) (z.getD 33 Q.zero)))) (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 0 Q.zero)) (Q.mul (Q.one) (z.getD 4 Q.zero))) (Q.mul (Q.one) (z.getD 7 Q.zero))) (Q.mul (Q.one) (z.getD 9 Q.zero))) (Q.mul (qi (-1)) (Q.add (Q.add (Q.add (z.getD 0 Q.zero) (z.getD 11 Q.zero)) (z.getD 22 Q.zero)) (z.getD 33 Q.zero)))) ∧ Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 10 Q.zero)) (Q.mul (Q.one) (z.getD 14 Q.zero))) (Q.mul (Q.one) (z.getD 17 Q.zero))) (Q.mul (Q.one) (z.getD 19 Q.zero))) (Q.mul (Q.one) (Q.add (Q.add (Q.add (z.getD 1 Q.zero) (z.getD 14 Q.zero)) (z.getD 25 Q.zero)) (z.getD 36 Q.zero)))) (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 10 Q.zero)) (Q.mul (Q.one) (z.getD 14 Q.zero))) (Q.mul (Q.one) (z.getD 17 Q.zero))) (Q.mul (Q.one) (z.getD 19 Q.zero))) (Q.mul (Q.one) (Q.add (Q.add (Q.add (z.getD 1 Q.zero) (z.getD 14 Q.zero)) (z.getD 25 Q.zero)) (z.getD 36 Q.zero)))) ∧ Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 20 Q.zero)) (Q.mul (Q.one) (z.getD 24 Q.zero))) (Q.mul (Q.one) (z.getD 27 Q.zero))) (Q.mul (Q.one) (z.getD 29 Q.zero))) (Q.mul (Q.one) (Q.add (Q.add (Q.add (z.getD 2 Q.zero) (z.getD 15 Q.zero)) (z.getD 27 Q.zero)) (z.getD 38 Q.zero)))) (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 20 Q.zero)) (Q.mul (Q.one) (z.getD 24 Q.zero))) (Q.mul (Q.one) (z.getD 27 Q.zero))) (Q.mul (Q.one) (z.getD 29 Q.zero))) (Q.mul (Q.one) (Q.add (Q.add (Q.add (z.getD 2 Q.zero) (z.getD 15 Q.zero)) (z.getD 27 Q.zero)) (z.getD 38 Q.zero)))) ∧ Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 30 Q.zero)) (Q.mul (Q.one) (z.getD 34 Q.zero))) (Q.mul (Q.one) (z.getD 37 Q.zero))) (Q.mul (Q.one) (z.getD 39 Q.zero))) (Q.mul (Q.one) (Q.add (Q.add (Q.add (z.getD 3 Q.zero) (z.getD 16 Q.zero)) (z.getD 28 Q.zero)) (z.getD 39 Q.zero)))) (Q.sub (Q.add (Q.add (Q.add (Q.mul (qi (-1)) (z.getD 30 Q.zero)) (Q.mul (Q.one) (z.getD 34 Q.zero))) (Q.mul (Q.one) (z.getD 37 Q.zero))) (Q.mul (Q.one) (z.getD 39 Q.zero))) (Q.mul (Q.one) (Q.add (Q.add (Q.add (z.getD 3 Q.zero) (z.getD 16 Q.zero)) (z.getD 28 Q.zero)) (z.getD 39 Q.zero))))) ∧
    (∀ z : List Q, Q.eq (Q.neg (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.mul (qi (-1)) (qi (-1))) (Q.mul (z.getD 0 Q.zero) (z.getD 0 Q.zero))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (z.getD 1 Q.zero) (z.getD 1 Q.zero)))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (z.getD 2 Q.zero) (z.getD 2 Q.zero)))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (z.getD 3 Q.zero) (z.getD 3 Q.zero)))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (z.getD 4 Q.zero) (z.getD 4 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 5 Q.zero) (z.getD 5 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 6 Q.zero) (z.getD 6 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero)))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 9 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 11 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (z.getD 12 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 13 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 14 Q.zero) (z.getD 14 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 15 Q.zero) (z.getD 15 Q.zero)))))) (Q.sub (Q.neg (Q.mul (qf 1 4) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.mul (qi (-1)) (qi (-1))) (Q.mul (Q.sub (z.getD 0 Q.zero) (z.getD 0 Q.zero)) (Q.sub (z.getD 0 Q.zero) (z.getD 0 Q.zero)))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (Q.sub (z.getD 1 Q.zero) (z.getD 4 Q.zero)) (Q.sub (z.getD 1 Q.zero) (z.getD 4 Q.zero))))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (Q.sub (z.getD 2 Q.zero) (z.getD 8 Q.zero)) (Q.sub (z.getD 2 Q.zero) (z.getD 8 Q.zero))))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (Q.sub (z.getD 3 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 3 Q.zero) (z.getD 12 Q.zero))))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (Q.sub (z.getD 4 Q.zero) (z.getD 1 Q.zero)) (Q.sub (z.getD 4 Q.zero) (z.getD 1 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 5 Q.zero) (z.getD 5 Q.zero)) (Q.sub (z.getD 5 Q.zero) (z.getD 5 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 6 Q.zero) (z.getD 9 Q.zero)) (Q.sub (z.getD 6 Q.zero) (z.getD 9 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 13 Q.zero))))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 2 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 2 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 9 Q.zero) (z.getD 6 Q.zero)) (Q.sub (z.getD 9 Q.zero) (z.getD 6 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 10 Q.zero) (z.getD 10 Q.zero)) (Q.sub (z.getD 10 Q.zero) (z.getD 10 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 11 Q.zero) (z.getD 14 Q.zero)) (Q.sub (z.getD 11 Q.zero) (z.getD 14 Q.zero))))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (Q.sub (z.getD 12 Q.zero) (z.getD 3 Q.zero)) (Q.sub (z.getD 12 Q.zero) (z.getD 3 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 13 Q.zero) (z.getD 7 Q.zero)) (Q.sub (z.getD 13 Q.zero) (z.getD 7 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 14 Q.zero) (z.getD 11 Q.zero)) (Q.sub (z.getD 14 Q.zero) (z.getD 11 Q.zero))))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (Q.sub (z.getD 15 Q.zero) (z.getD 15 Q.zero)) (Q.sub (z.getD 15 Q.zero) (z.getD 15 Q.zero))))))) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.mul (qi (-1)) (qi (-1))) (Q.mul (z.getD 0 Q.zero) (z.getD 0 Q.zero))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (z.getD 1 Q.zero) (z.getD 4 Q.zero)))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (z.getD 2 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (Q.mul (qi (-1)) (Q.one)) (Q.mul (z.getD 3 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (z.getD 4 Q.zero) (z.getD 1 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 5 Q.zero) (z.getD 5 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 6 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (z.getD 8 Q.zero) (z.getD 2 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 9 Q.zero) (z.getD 6 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 11 Q.zero) (z.getD 14 Q.zero)))) (Q.mul (Q.mul (Q.one) (qi (-1))) (Q.mul (z.getD 12 Q.zero) (z.getD 3 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 13 Q.zero) (z.getD 7 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 14 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.mul (Q.one) (Q.one)) (Q.mul (z.getD 15 Q.zero) (z.getD 15 Q.zero))))))) ∧
    (∀ z : List Q, Q.eq (Q.sub (Q.neg (Q.mul (qf 1 4) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (Q.add (z.getD 0 Q.zero) (Q.zero)) (Q.add (z.getD 0 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 0 Q.zero) (Q.zero)) (Q.add (z.getD 0 Q.zero) (Q.zero)))) (Q.mul (Q.sub (Q.add (z.getD 1 Q.zero) (z.getD 16 Q.zero)) (Q.add (z.getD 4 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 1 Q.zero) (z.getD 16 Q.zero)) (Q.add (z.getD 4 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 2 Q.zero) (Q.zero)) (Q.add (z.getD 8 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 2 Q.zero) (Q.zero)) (Q.add (z.getD 8 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 3 Q.zero) (Q.zero)) (Q.add (z.getD 12 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 3 Q.zero) (Q.zero)) (Q.add (z.getD 12 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 4 Q.zero) (Q.zero)) (Q.add (z.getD 1 Q.zero) (z.getD 16 Q.zero))) (Q.sub (Q.add (z.getD 4 Q.zero) (Q.zero)) (Q.add (z.getD 1 Q.zero) (z.getD 16 Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 5 Q.zero) (Q.zero)) (Q.add (z.getD 5 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 5 Q.zero) (Q.zero)) (Q.add (z.getD 5 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 6 Q.zero) (Q.zero)) (Q.add (z.getD 9 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 6 Q.zero) (Q.zero)) (Q.add (z.getD 9 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 7 Q.zero) (Q.zero)) (Q.add (z.getD 13 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 7 Q.zero) (Q.zero)) (Q.add (z.getD 13 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 8 Q.zero) (Q.zero)) (Q.add (z.getD 2 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 8 Q.zero) (Q.zero)) (Q.add (z.getD 2 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 9 Q.zero) (Q.zero)) (Q.add (z.getD 6 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 9 Q.zero) (Q.zero)) (Q.add (z.getD 6 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 10 Q.zero) (Q.zero)) (Q.add (z.getD 10 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 10 Q.zero) (Q.zero)) (Q.add (z.getD 10 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 11 Q.zero) (Q.zero)) (Q.add (z.getD 14 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 11 Q.zero) (Q.zero)) (Q.add (z.getD 14 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 12 Q.zero) (Q.zero)) (Q.add (z.getD 3 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 12 Q.zero) (Q.zero)) (Q.add (z.getD 3 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 13 Q.zero) (Q.zero)) (Q.add (z.getD 7 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 13 Q.zero) (Q.zero)) (Q.add (z.getD 7 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 14 Q.zero) (Q.zero)) (Q.add (z.getD 11 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 14 Q.zero) (Q.zero)) (Q.add (z.getD 11 Q.zero) (Q.zero))))) (Q.mul (Q.sub (Q.add (z.getD 15 Q.zero) (Q.zero)) (Q.add (z.getD 15 Q.zero) (Q.zero))) (Q.sub (Q.add (z.getD 15 Q.zero) (Q.zero)) (Q.add (z.getD 15 Q.zero) (Q.zero))))))) (Q.neg (Q.mul (qf 1 4) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (z.getD 0 Q.zero) (z.getD 0 Q.zero)) (Q.sub (z.getD 0 Q.zero) (z.getD 0 Q.zero))) (Q.mul (Q.sub (z.getD 1 Q.zero) (z.getD 4 Q.zero)) (Q.sub (z.getD 1 Q.zero) (z.getD 4 Q.zero)))) (Q.mul (Q.sub (z.getD 2 Q.zero) (z.getD 8 Q.zero)) (Q.sub (z.getD 2 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (Q.sub (z.getD 3 Q.zero) (z.getD 12 Q.zero)) (Q.sub (z.getD 3 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (Q.sub (z.getD 4 Q.zero) (z.getD 1 Q.zero)) (Q.sub (z.getD 4 Q.zero) (z.getD 1 Q.zero)))) (Q.mul (Q.sub (z.getD 5 Q.zero) (z.getD 5 Q.zero)) (Q.sub (z.getD 5 Q.zero) (z.getD 5 Q.zero)))) (Q.mul (Q.sub (z.getD 6 Q.zero) (z.getD 9 Q.zero)) (Q.sub (z.getD 6 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (Q.sub (z.getD 7 Q.zero) (z.getD 13 Q.zero)) (Q.sub (z.getD 7 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (Q.sub (z.getD 8 Q.zero) (z.getD 2 Q.zero)) (Q.sub (z.getD 8 Q.zero) (z.getD 2 Q.zero)))) (Q.mul (Q.sub (z.getD 9 Q.zero) (z.getD 6 Q.zero)) (Q.sub (z.getD 9 Q.zero) (z.getD 6 Q.zero)))) (Q.mul (Q.sub (z.getD 10 Q.zero) (z.getD 10 Q.zero)) (Q.sub (z.getD 10 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (Q.sub (z.getD 11 Q.zero) (z.getD 14 Q.zero)) (Q.sub (z.getD 11 Q.zero) (z.getD 14 Q.zero)))) (Q.mul (Q.sub (z.getD 12 Q.zero) (z.getD 3 Q.zero)) (Q.sub (z.getD 12 Q.zero) (z.getD 3 Q.zero)))) (Q.mul (Q.sub (z.getD 13 Q.zero) (z.getD 7 Q.zero)) (Q.sub (z.getD 13 Q.zero) (z.getD 7 Q.zero)))) (Q.mul (Q.sub (z.getD 14 Q.zero) (z.getD 11 Q.zero)) (Q.sub (z.getD 14 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (Q.sub (z.getD 15 Q.zero) (z.getD 15 Q.zero)) (Q.sub (z.getD 15 Q.zero) (z.getD 15 Q.zero))))))) (Q.sub (Q.mul (z.getD 16 Q.zero) (Q.neg (Q.sub (z.getD 1 Q.zero) (z.getD 4 Q.zero)))) (Q.mul (Q.inv 1) (Q.mul (z.getD 16 Q.zero) (z.getD 16 Q.zero))))) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.sub (z.getD 0 Q.zero) (z.getD 0 Q.zero)) (Q.sub (z.getD 21 Q.zero) (z.getD 4 Q.zero))) (Q.sub (z.getD 42 Q.zero) (z.getD 7 Q.zero))) (Q.sub (z.getD 63 Q.zero) (z.getD 9 Q.zero))) (Q.sub (z.getD 4 Q.zero) (z.getD 21 Q.zero))) (Q.sub (z.getD 30 Q.zero) (z.getD 30 Q.zero))) (Q.sub (z.getD 51 Q.zero) (z.getD 33 Q.zero))) (Q.sub (z.getD 72 Q.zero) (z.getD 35 Q.zero))) (Q.sub (z.getD 7 Q.zero) (z.getD 42 Q.zero))) (Q.sub (z.getD 33 Q.zero) (z.getD 51 Q.zero))) (Q.sub (z.getD 56 Q.zero) (z.getD 56 Q.zero))) (Q.sub (z.getD 77 Q.zero) (z.getD 58 Q.zero))) (Q.sub (z.getD 9 Q.zero) (z.getD 63 Q.zero))) (Q.sub (z.getD 35 Q.zero) (z.getD 72 Q.zero))) (Q.sub (z.getD 58 Q.zero) (z.getD 77 Q.zero))) (Q.sub (z.getD 79 Q.zero) (z.getD 79 Q.zero))) Q.zero) ∧
    ((∀ A d m : Q, Q.eq (Q.sub (Q.mul (Q.mul (Q.inv 1) (Q.mul (m) (m))) (Q.mul (Q.add (A) (d)) (Q.add (A) (d)))) (Q.mul (Q.mul (Q.inv 1) (Q.mul (m) (m))) (Q.mul (A) (A)))) (Q.add (Q.mul (Q.mul (m) (m)) (Q.mul (A) (d))) (Q.mul (Q.mul (Q.inv 1) (Q.mul (m) (m))) (Q.mul (d) (d))))) ∧ (∀ F x : Q, Q.eq (Q.sub (Q.sub (Q.add (F) (x)) (x)) (F)) (Q.zero))) ∧
    ((∀ x0 x1 x2 x3 x4 x5 x6 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (x0) (x1)) (x2)) (x3)) (x4)) (x5)) (x6)) (Q.add (Q.add (Q.add (Q.add (x0) (x1)) (x2)) (x3)) (Q.add (Q.add (x4) (x5)) (x6)))) ∧ (List.range 6).all (fun k => decide (Q.lt Q.zero (Q.mul (Q.inv 1) (dot (loc (k + 1)) (loc (k + 1)))))) = true) ∧
    (∀ (α : Type) (Rr D : α → Prop) (c : α → Q), (∀ x, ¬ Rr x → c x = Q.zero) → (∀ x, D x → ¬ Rr x) → ∀ x, D x → c x = Q.zero) ∧
    ((∀ s d E0 h : Q, Q.eq (Q.sub (Q.add (Q.mul (s) (Q.add (d) (h))) (E0)) (Q.add (Q.mul (s) (d)) (E0))) (Q.mul (s) (h))) ∧ Q.eq (Q.add (Q.mul (qi 2) (Q.div (Q.sub (Q.mul (qi 2) (qi 3)) (qi 1)) (qi 2))) (qi 1)) (Q.mul (qi 2) (qi 3))) ∧
    ((∀ c δ : Nat, (List.replicate δ c).foldr (· + ·) 0 = c * δ) ∧ (∀ c B : Nat, 1 ≤ c → B < c * (B + 1))) ∧
    ((∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (Q.add (B0) (h))) (Q.sub (P0) (Q.add (B0) (h)))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (Q.add (B0) (h))) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (Q.add (B0) (h))) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (Q.add (B0) (h))) (Q.mul (A1) (B1))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B0) (P0))) (Q.mul (lm) (S0))) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (Q.add (B1) (h))) (Q.sub (P1) (Q.add (B1) (h))))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (Q.add (B1) (h)))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (Q.add (B1) (h)))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (Q.add (B1) (h)))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B1) (P1))) (Q.mul (lm) (S1))) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (Q.add (B2) (h))) (Q.sub (P2) (Q.add (B2) (h))))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (Q.add (B2) (h)))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (Q.add (B2) (h)))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (Q.add (B2) (h)))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B2) (P2))) (Q.mul (lm) (S2))) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))) (Q.mul (h) (h))))) ∧
    ((∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (Q.add (B0) (h))) (Q.sub (P0) (Q.add (B0) (h)))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (Q.add (B0) (h))) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (Q.add (B0) (h))) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (Q.add (B0) (h))) (Q.mul (A1) (B1))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B0) (P0))) (Q.mul (lm) (S0))) (Q.mul (ls) (T0))) (Q.mul (la) (A0)))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (Q.add (B1) (h))) (Q.sub (P1) (Q.add (B1) (h))))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (Q.add (B1) (h)))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (Q.add (B1) (h)))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (Q.add (B1) (h)))) (Q.mul (A2) (B2))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B1) (P1))) (Q.mul (lm) (S1))) (Q.mul (ls) (T1))) (Q.mul (la) (A1)))) (Q.mul (h) (h)))) ∧ (∀ P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (Q.add (B2) (h))) (Q.sub (P2) (Q.add (B2) (h))))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (Q.add (B2) (h)))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (Q.add (B2) (h)))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (Q.add (B2) (h)))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (P0) (B0)) (Q.sub (P0) (B0))) (Q.mul (Q.sub (P1) (B1)) (Q.sub (P1) (B1)))) (Q.mul (Q.sub (P2) (B2)) (Q.sub (P2) (B2)))) (Q.mul (lm) (Q.add (Q.add (Q.mul (S0) (B0)) (Q.mul (S1) (B1))) (Q.mul (S2) (B2))))) (Q.mul (ls) (Q.add (Q.add (Q.mul (T0) (B0)) (Q.mul (T1) (B1))) (Q.mul (T2) (B2))))) (Q.mul (la) (Q.add (Q.add (Q.mul (A0) (B0)) (Q.mul (A1) (B1))) (Q.mul (A2) (B2)))))) (Q.add (Q.mul (h) (Q.add (Q.add (Q.add (Q.mul (qi 2) (Q.sub (B2) (P2))) (Q.mul (lm) (S2))) (Q.mul (ls) (T2))) (Q.mul (la) (A2)))) (Q.mul (h) (h))))) ∧
    (∀ s g u : Q, Q.eq (Q.mul (Q.mul (s) (Q.mul (g) (g))) (Q.mul (qf 1 8) (u))) (Q.mul (Q.mul (s) (qf 1 8)) (Q.mul (Q.mul (g) (g)) (u)))) ∧
    ((List.range 4).all (fun m => (List.range 4).all fun n => geq 4 (gplus 4 (gmm 4 (gam m) (gam n)) (gmm 4 (gam n) (gam m))) (gsc 4 ((2 * (((m == n).toNat : Nat) : Int) * (1 - 2 * (((m != 0).toNat : Nat) : Int))), 0) (gid 4))) = true ∧ geq 4 (gmm 4 (gam 4) (gam 4)) (gid 4) = true ∧ (List.range 4).all (fun m => geq 4 (gplus 4 (gmm 4 (gam m) (gam 4)) (gmm 4 (gam 4) (gam m))) (gsc 4 (0, 0) (gid 4))) = true ∧ geq 4 (gsc 4 (0, 1) (gmm 4 (gmm 4 (gam 0) (gam 1)) (gmm 4 (gam 2) (gam 3)))) (gam 4) = true) ∧
    (geq 4 (gmm 4 (gam 4) [[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]]) [[(-1,0),(0,0),(0,0),(0,0)],[(0,0),(-1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]] = true ∧ geq 4 (gmm 4 [[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]] [[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(1,0),(0,0)],[(0,0),(0,0),(0,0),(1,0)]]) (gsc 4 (0, 0) (gid 4)) = true ∧ geq 4 (gplus 4 (gid 4) (gsc 4 (-1, 0) (gam 4))) (gsc 4 (2, 0) [[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]]) = true) ∧
    (∀ k : Q, Q.eq (Q.mul (Q.zero) (k)) (Q.zero)) ∧
    ((∀ (α : Type) (P : Nat → α → Prop) (B : Nat → α), (∀ t x, P (t + 1) x ↔ P t x ∧ x ≠ B t) → (∀ T x, P T x → P 0 x) ∧ ∀ T, ¬ P (T + 1) (B T)) ∧ (∀ x : Q, Q.eq (Q.mul Q.one (Q.mul (Q.sub x x) (Q.sub x x))) Q.zero)) ∧
    ((∀ z : List Q, Q.eq (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 11 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 14 Q.zero)))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 11 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 14 Q.zero))))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 14 Q.zero))))) (Q.add (Q.add (Q.mul (z.getD 9 Q.zero) (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 0 Q.zero)) (Q.mul (z.getD 3 Q.zero) (z.getD 3 Q.zero))) (Q.mul (z.getD 6 Q.zero) (z.getD 6 Q.zero))) (z.getD 12 Q.zero)) (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 1 Q.zero)) (Q.mul (z.getD 3 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 6 Q.zero) (z.getD 7 Q.zero))) (z.getD 13 Q.zero))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 2 Q.zero)) (Q.mul (z.getD 3 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 6 Q.zero) (z.getD 8 Q.zero))) (z.getD 14 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 1 Q.zero) (z.getD 0 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 3 Q.zero))) (Q.mul (z.getD 7 Q.zero) (z.getD 6 Q.zero))) (z.getD 12 Q.zero)) (Q.mul (Q.add (Q.add (Q.mul (z.getD 1 Q.zero) (z.getD 1 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero))) (z.getD 13 Q.zero))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 1 Q.zero) (z.getD 2 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero))) (z.getD 14 Q.zero))))) (Q.mul (z.getD 11 Q.zero) (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 2 Q.zero) (z.getD 0 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 3 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 6 Q.zero))) (z.getD 12 Q.zero)) (Q.mul (Q.add (Q.add (Q.mul (z.getD 2 Q.zero) (z.getD 1 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 7 Q.zero))) (z.getD 13 Q.zero))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 2 Q.zero) (z.getD 2 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero))) (z.getD 14 Q.zero)))))) ∧ (∀ p q : Pt, Q.eq (dot (turn p) (turn q)) (dot p q))) ∧
    ((List.range 7).all (fun a => (List.range 7).all fun b => gtr 3 (gmm 3 (lam a) (lam b)) == ((2 * (((a == b).toNat : Nat) : Int)), (0 : Int))) = true ∧ gtr 3 (gmm 3 (lam 7) (lam 7)) = (6, 0) ∧ (6 : Int) / 3 = 2 ∧ (List.range 7).all (fun a => gtr 3 (gmm 3 (lam a) (lam 7)) == (0, 0)) = true ∧ 3 * 3 - 1 = 8 ∧ Q.eq (Q.mul (qf 1 4) (qi 2)) (Q.inv 1)) ∧
    (Q.eq (Q.sub (qi 11) (Q.mul (qf 2 3) (qi 6))) (qi 7) ∧ Q.eq (qf 11 3) (Q.sub (qi 4) (qf 1 3)) ∧ Q.lt Q.zero (qi 7) ∧ (∀ g b u : Q, Q.eq (Q.mul (Q.mul (g) (Q.mul (g) (b))) (Q.mul (u) (u))) (Q.mul (b) (Q.mul (Q.mul (g) (u)) (Q.mul (g) (u)))))) ∧
    ((∀ B W c s : Q, Q.eq (Q.add (Q.mul (Q.add (Q.mul (B) (c)) (Q.mul (W) (s))) (Q.add (Q.mul (B) (c)) (Q.mul (W) (s)))) (Q.mul (Q.add (Q.neg (Q.mul (B) (s))) (Q.mul (W) (c))) (Q.add (Q.neg (Q.mul (B) (s))) (Q.mul (W) (c))))) (Q.mul (Q.add (Q.mul (B) (B)) (Q.mul (W) (W))) (Q.add (Q.mul (c) (c)) (Q.mul (s) (s))))) ∧ (∀ g t : Q, Q.eq (Q.mul (Q.mul __V4__ __V4__) (Q.add (Q.one) (Q.mul __V5__ __V5__))) (Q.add (Q.mul __V4__ __V4__) (Q.mul (Q.mul __V5__ __V4__) (Q.mul __V5__ __V4__))))) ∧
    (Q.eq (Q.div (qf 23129 100000) (Q.sub Q.one (qf 23129 100000))) (qf 23129 76871) ∧ Q.eq (Q.sub Q.one (qf 23129 100000)) (qf 76871 100000)) ∧
    (3 * 3 = 9 ∧ 2 * 3 - 1 = 5 ∧ 9 - 5 = 4 ∧ 3 * 2 / 2 = 3 ∧ 2 * 1 / 2 = 1 ∧ 2 * 1 / 2 + 1 * 0 / 2 = 1 ∧ (2 - 1) * (2 - 2) / 2 = 0 ∧ (∀ n : Q, Q.eq (Q.add (Q.mul (Q.mul (n) (Q.sub (n) (Q.one))) (Q.inv 1)) (Q.mul (Q.mul (Q.sub (n) (Q.one)) (Q.sub (n) (qi 2))) (Q.inv 1))) (Q.sub (Q.mul (n) (n)) (Q.sub (Q.mul (qi 2) (n)) (Q.one))))) ∧
    ((∀ s12 s23 s13 c12 c23 c13 cd sd : Q, Q.eq (Q.add (Q.mul (Q.sub (Q.mul (Q.mul (s12) (c13)) (Q.mul (s23) (c13))) (Q.mul (Q.zero) (Q.zero))) (Q.add (Q.mul (Q.mul (s13) (cd)) (Q.mul (Q.mul (s12) (s23)) (Q.mul (s13) (sd)))) (Q.mul (Q.mul (s13) (sd)) (Q.sub (Q.mul (c12) (c23)) (Q.mul (Q.mul (s12) (s23)) (Q.mul (s13) (cd))))))) (Q.mul (Q.add (Q.mul (Q.mul (s12) (c13)) (Q.zero)) (Q.mul (Q.zero) (Q.mul (s23) (c13)))) (Q.sub (Q.mul (Q.mul (s13) (cd)) (Q.sub (Q.mul (c12) (c23)) (Q.mul (Q.mul (s12) (s23)) (Q.mul (s13) (cd))))) (Q.mul (Q.mul (s13) (sd)) (Q.mul (Q.mul (s12) (s23)) (Q.mul (s13) (sd))))))) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (c12) (c23)) (Q.mul (c13) (c13))) (s12)) (s23)) (Q.mul (s13) (sd)))) ∧ (∀ au ac bs bb : Q, Q.eq (Q.sub (Q.sub (Q.add (Q.sub (au) (bs)) (Q.sub (ac) (bb))) (Q.sub (au) (bb))) (Q.sub (ac) (bs))) (Q.zero))) ∧
    (Q.le (Q.mul (qf 300 10000000) (qf 300 10000000)) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qf 22501 100000) (qf 22501 100000)) (Q.mul (qf 4183 100000) (qf 4183 100000))) (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.mul (Q.mul (Q.sub Q.one (Q.mul (qf 22501 100000) (qf 22501 100000))) (Q.sub Q.one (Q.mul (qf 4183 100000) (qf 4183 100000)))) (Q.mul (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000)))))) (Q.mul (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.sub (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 5040) (Q.mul (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (qf 1147 1000))) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))) (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.sub (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 5040) (Q.mul (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (qf 1147 1000))) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))))) ∧ Q.le (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qf 22501 100000) (qf 22501 100000)) (Q.mul (qf 4183 100000) (qf 4183 100000))) (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.mul (Q.mul (Q.sub Q.one (Q.mul (qf 22501 100000) (qf 22501 100000))) (Q.sub Q.one (Q.mul (qf 4183 100000) (qf 4183 100000)))) (Q.mul (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000)))))) (Q.mul (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000)))))) (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000)))))))) (Q.mul (qf 325 10000000) (qf 325 10000000)) ∧ Q.le (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.sub (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 5040) (Q.mul (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (qf 1147 1000))) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))) (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))) ∧
    (6 / 2 = 3 ∧ 8 - 4 = 4 ∧ (1 : Int) - 0 + 1 - 0 + 1 = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v).length = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v) = [[1,0,0],[0,1,0],[0,0,1]]) ∧
    (6 / 2 = 3 ∧ 8 - 4 = 4 ∧ (1 : Int) - 0 + 1 - 0 + 1 = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v).length = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v) = [[1,0,0],[0,1,0],[0,0,1]]) ∧
    (Q.eq (Q.sub (qi 3) (qf 29963 10000)) (qf 37 10000) ∧ Q.le (qf 37 10000) (qf 74 10000) ∧ 37 * 2 = 74) ∧
    (Q.eq (Q.mul (qi 4) (qi 1)) (qi 4) ∧ Q.eq (Q.add (Q.add (qf 3 2) (qf 3 2)) (qi 1)) (qi 4) ∧ Q.eq (Q.mul (qi 2) (Q.add (qi 1) (qi 1))) (qi 4) ∧ Q.eq (Q.add (Q.add (qf 3 2) (qi 1)) (qf 3 2)) (qi 4)) ∧
    (2 + 2 + 2 = 6 ∧ 4 < 6) ∧
    (∀ xs : List Nat, xs.foldr (fun x s => x * x + s) 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧
    ((∀ M m s : Q, Q.eq (Q.mul (qi 4) (Q.sub (Q.sub (Q.mul (Q.mul (Q.inv 1) (Q.add (M) (s))) (Q.mul (Q.inv 1) (Q.add (M) (s)))) (Q.mul (M) (Q.mul (Q.inv 1) (Q.add (M) (s))))) (Q.mul (m) (m)))) (Q.sub (Q.mul (s) (s)) (Q.add (Q.mul (M) (M)) (Q.mul (qi 4) (Q.mul (m) (m)))))) ∧ (∀ M m s : Q, Q.eq (Q.mul (Q.mul (Q.inv 1) (Q.sub (M) (s))) (Q.add (M) (s))) (Q.mul (Q.inv 1) (Q.sub (Q.mul (M) (M)) (Q.mul (s) (s))))) ∧ (10 : Nat) ^ 28 + 4 * 10 ^ 4 = 10 ^ 4 * (10 ^ 24 + 4) ∧ Q.eq (Q.mul (Q.div (Q.mul (qi 100) (qi 100)) (qi (10 ^ 14))) (qi (10 ^ 9))) (qf 1 10)) ∧
    (((∀ m l v h : Q, Q.eq (Q.add (Q.mul (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.add (v) (h)) (Q.add (v) (h)))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (Q.add (v) (h)) (Q.add (v) (h))) (Q.mul (Q.add (v) (h)) (Q.add (v) (h)))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (v) (v))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (v) (v)) (Q.mul (v) (v))))) (Q.mul (Q.add (Q.mul (Q.neg (m)) (v)) (Q.mul (l) (Q.mul (Q.mul (v) (v)) (v)))) (h))) (Q.mul (Q.add (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.mul (qf 3 2) (l)) (Q.mul (v) (v)))) (Q.mul (h) (h)))) (Q.mul (Q.mul (l) (v)) (Q.mul (Q.mul (h) (h)) (h)))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (h) (h)) (Q.mul (h) (h)))))) ∧ (∀ m l v : Q, Q.eq (Q.mul (qi 2) (Q.add (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.mul (qf 3 2) (l)) (Q.mul (v) (v))))) (Q.add (Q.neg (m)) (Q.mul (qi 3) (Q.mul (l) (Q.mul (v) (v)))))) ∧ (∀ M : Q, Q.eq (Q.add (Q.neg (M)) (Q.mul (qi 3) (M))) (Q.mul (qi 2) (M)))) ∧ (∀ z : List Q, Q.eq (Q.add (Q.add (Q.sub (z.getD 12 Q.zero) (z.getD 5 Q.zero)) (Q.sub (z.getD 21 Q.zero) (z.getD 12 Q.zero))) (Q.sub (z.getD 5 Q.zero) (z.getD 21 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 13 Q.zero) (z.getD 6 Q.zero)) (Q.sub (z.getD 31 Q.zero) (z.getD 13 Q.zero))) (Q.sub (z.getD 6 Q.zero) (z.getD 31 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 23 Q.zero) (z.getD 8 Q.zero)) (Q.sub (z.getD 32 Q.zero) (z.getD 23 Q.zero))) (Q.sub (z.getD 8 Q.zero) (z.getD 32 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 26 Q.zero) (z.getD 18 Q.zero)) (Q.sub (z.getD 35 Q.zero) (z.getD 26 Q.zero))) (Q.sub (z.getD 18 Q.zero) (z.getD 35 Q.zero))) Q.zero) ∧ (Q.eq (Q.sub (qi 11) (Q.mul (qf 2 3) (qi 6))) (qi 7) ∧ Q.eq (qf 11 3) (Q.sub (qi 4) (qf 1 3)) ∧ Q.lt Q.zero (qi 7) ∧ (∀ g b u : Q, Q.eq (Q.mul (Q.mul (g) (Q.mul (g) (b))) (Q.mul (u) (u))) (Q.mul (b) (Q.mul (Q.mul (g) (u)) (Q.mul (g) (u)))))) ∧ ((∀ B W c s : Q, Q.eq (Q.add (Q.mul (Q.add (Q.mul (B) (c)) (Q.mul (W) (s))) (Q.add (Q.mul (B) (c)) (Q.mul (W) (s)))) (Q.mul (Q.add (Q.neg (Q.mul (B) (s))) (Q.mul (W) (c))) (Q.add (Q.neg (Q.mul (B) (s))) (Q.mul (W) (c))))) (Q.mul (Q.add (Q.mul (B) (B)) (Q.mul (W) (W))) (Q.add (Q.mul (c) (c)) (Q.mul (s) (s))))) ∧ (∀ g t : Q, Q.eq (Q.mul (Q.mul __V4__ __V4__) (Q.add (Q.one) (Q.mul __V5__ __V5__))) (Q.add (Q.mul __V4__ __V4__) (Q.mul (Q.mul __V5__ __V4__) (Q.mul __V5__ __V4__))))) ∧ (6 / 2 = 3 ∧ 8 - 4 = 4 ∧ (1 : Int) - 0 + 1 - 0 + 1 = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v).length = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v) = [[1,0,0],[0,1,0],[0,0,1]]) ∧ ((∀ M m s : Q, Q.eq (Q.mul (qi 4) (Q.sub (Q.sub (Q.mul (Q.mul (Q.inv 1) (Q.add (M) (s))) (Q.mul (Q.inv 1) (Q.add (M) (s)))) (Q.mul (M) (Q.mul (Q.inv 1) (Q.add (M) (s))))) (Q.mul (m) (m)))) (Q.sub (Q.mul (s) (s)) (Q.add (Q.mul (M) (M)) (Q.mul (qi 4) (Q.mul (m) (m)))))) ∧ (∀ M m s : Q, Q.eq (Q.mul (Q.mul (Q.inv 1) (Q.sub (M) (s))) (Q.add (M) (s))) (Q.mul (Q.inv 1) (Q.sub (Q.mul (M) (M)) (Q.mul (s) (s))))) ∧ (10 : Nat) ^ 28 + 4 * 10 ^ 4 = 10 ^ 4 * (10 ^ 24 + 4) ∧ Q.eq (Q.mul (Q.div (Q.mul (qi 100) (qi 100)) (qi (10 ^ 14))) (qi (10 ^ 9))) (qf 1 10)) ∧ ((∀ g X v h t : Q, Q.eq (Q.neg (Q.mul (Q.mul (g) (X)) (Q.mul (Q.add (v) (h)) (t)))) (Q.sub (Q.mul (Q.neg (Q.mul (Q.mul (g) (v)) (t))) (X)) (Q.mul (Q.mul (Q.mul (g) (h)) (t)) (X)))) ∧ (∀ g v l : Q, Q.eq (Q.mul (Q.mul (Q.mul (g) (g)) (Q.mul (Q.mul (l) (l)) (Q.inv 1))) (Q.mul (qi 2) __V5__)) (Q.mul (Q.mul (g) (g)) (Q.mul __V5__ (Q.mul (l) (l))))))) ∧
    ((∀ a b r : Q, Q.eq (Q.add (Q.mul (Q.mul (qi 2) (a)) (r)) (Q.mul (Q.mul (qi 4) (b)) (Q.mul (Q.mul (r) (r)) (r)))) (Q.mul (Q.mul (qi 2) (r)) (Q.add (a) (Q.mul (Q.mul (qi 2) (b)) (Q.mul (r) (r)))))) ∧ (∀ b r : Q, Q.eq (Q.mul (Q.mul (qi 2) (b)) (Q.mul __V2__ __V2__)) (Q.neg (Q.neg (Q.mul (Q.mul (qi 2) (b)) (Q.mul __V2__ __V2__)))))) ∧
    (∀ l v : Q, Q.eq (Q.mul (Q.mul (qi 2) (l)) (Q.mul (Q.mul (v) (v)) (Q.inv 1))) (Q.mul (l) (Q.mul (v) (v)))) ∧
    ((∀ g X v h t : Q, Q.eq (Q.neg (Q.mul (Q.mul (g) (X)) (Q.mul (Q.add (v) (h)) (t)))) (Q.sub (Q.mul (Q.neg (Q.mul (Q.mul (g) (v)) (t))) (X)) (Q.mul (Q.mul (Q.mul (g) (h)) (t)) (X)))) ∧ (∀ g v l : Q, Q.eq (Q.mul (Q.mul (Q.mul (g) (g)) (Q.mul (Q.mul (l) (l)) (Q.inv 1))) (Q.mul (qi 2) __V5__)) (Q.mul (Q.mul (g) (g)) (Q.mul __V5__ (Q.mul (l) (l)))))) ∧
    ((∀ m l v h : Q, Q.eq (Q.add (Q.mul (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.add (v) (h)) (Q.add (v) (h)))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (Q.add (v) (h)) (Q.add (v) (h))) (Q.mul (Q.add (v) (h)) (Q.add (v) (h)))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (v) (v))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (v) (v)) (Q.mul (v) (v))))) (Q.mul (Q.add (Q.mul (Q.neg (m)) (v)) (Q.mul (l) (Q.mul (Q.mul (v) (v)) (v)))) (h))) (Q.mul (Q.add (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.mul (qf 3 2) (l)) (Q.mul (v) (v)))) (Q.mul (h) (h)))) (Q.mul (Q.mul (l) (v)) (Q.mul (Q.mul (h) (h)) (h)))) (Q.mul (Q.mul (qf 1 4) (l)) (Q.mul (Q.mul (h) (h)) (Q.mul (h) (h)))))) ∧ (∀ m l v : Q, Q.eq (Q.mul (qi 2) (Q.add (Q.neg (Q.mul (Q.inv 1) (m))) (Q.mul (Q.mul (qf 3 2) (l)) (Q.mul (v) (v))))) (Q.add (Q.neg (m)) (Q.mul (qi 3) (Q.mul (l) (Q.mul (v) (v)))))) ∧ (∀ M : Q, Q.eq (Q.add (Q.neg (M)) (Q.mul (qi 3) (M))) (Q.mul (qi 2) (M)))) ∧
    (Q.eq (Q.mul (Q.inv 1) (Q.mul (qf 626 5) (qf 626 5))) (Q.mul (Q.mul (qf 313 5) (qf 313 5)) (qi 2)) ∧ Q.eq (Q.div (qi 12520) (qi 100)) (qf 626 5) ∧ Q.eq (Q.div (Q.mul (qf 626 5) (qf 626 5)) (Q.mul (qi 2) (Q.mul (qf 12311 50) (qf 12311 50)))) (qf 19593800 151560721) ∧ Q.eq (Q.div (qi 24622) (qi 100)) (qf 12311 50)) ∧
    (∀ l k : Nat, 4 * l = k → 0 < k → 0 < l) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.sub (z.getD 12 Q.zero) (z.getD 5 Q.zero)) (Q.sub (z.getD 21 Q.zero) (z.getD 12 Q.zero))) (Q.sub (z.getD 5 Q.zero) (z.getD 21 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 13 Q.zero) (z.getD 6 Q.zero)) (Q.sub (z.getD 31 Q.zero) (z.getD 13 Q.zero))) (Q.sub (z.getD 6 Q.zero) (z.getD 31 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 23 Q.zero) (z.getD 8 Q.zero)) (Q.sub (z.getD 32 Q.zero) (z.getD 23 Q.zero))) (Q.sub (z.getD 8 Q.zero) (z.getD 32 Q.zero))) Q.zero ∧ Q.eq (Q.add (Q.add (Q.sub (z.getD 26 Q.zero) (z.getD 18 Q.zero)) (Q.sub (z.getD 35 Q.zero) (z.getD 26 Q.zero))) (Q.sub (z.getD 18 Q.zero) (z.getD 35 Q.zero))) Q.zero) ∧
    (Q.eq (Q.div (qf 23129 100000) (Q.sub Q.one (qf 23129 100000))) (qf 23129 76871) ∧ Q.eq (Q.sub Q.one (qf 23129 100000)) (qf 76871 100000)) ∧
    (3 * 3 - 1 = 8 ∧ 2 * 2 = 4 ∧ 8 - 4 = 4) ∧
    (((List.range 27).filter fun c => c % 3 != c / 3 % 3 && c % 3 != c / 9 % 3 && c / 3 % 3 != c / 9 % 3).length = 6 ∧ ((List.range 4).filter fun c => c % 2 != c / 2 % 2).length = 2 ∧ 3 * 2 * 1 = 6) ∧
    (6 / 2 = 3 ∧ 8 - 4 = 4 ∧ (1 : Int) - 0 + 1 - 0 + 1 = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v).length = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v) = [[1,0,0],[0,1,0],[0,0,1]]) ∧
    ((1 : Int) - 0 + 1 - 0 + 1 = 3) ∧
    (6 / 2 = 3 ∧ 8 - 4 = 4 ∧ (1 : Int) - 0 + 1 - 0 + 1 = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v).length = 3 ∧ ([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]].filter fun v => (fun (u : List Pt) (v : List Nat) => (List.range 3).all fun i => (List.range 3).all fun j => decide (Pt.eq (emul (u.getD i pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD j 0))) (emul (u.getD j pO) ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD i 0))))) ((fun v : List Nat => [turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 0 0)), turn (turn ((fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 1 0))), (fun n : Nat => (⟨qi (n : Int), Q.zero⟩ : Pt)) (v.getD 2 0)]) v) v) = [[1,0,0],[0,1,0],[0,0,1]]) ∧
    (Q.eq (Q.sub (qi 3) (qf 29963 10000)) (qf 37 10000) ∧ Q.le (qf 37 10000) (qf 74 10000) ∧ 37 * 2 = 74) ∧
    ((∀ (α : Type) [DecidableEq α] (C : α → α) (x : α), (C x = x ∨ C x ≠ x) ∧ ¬ (C x = x ∧ C x ≠ x)) ∧ ((List.range 7).filter fun i => decide (Pt.eq (turn (loc i)) (loc i))) = [0]) ∧
    ((∀ c δ : Nat, (List.replicate δ c).foldr (· + ·) 0 = c * δ) ∧ (∀ c B : Nat, 1 ≤ c → B < c * (B + 1))) ∧
    (Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89) ∧ Q.lt Q.zero (qf 75 89)) ∧
    (∀ (α : Type) (Rr D : α → Prop) (c : α → Q), (∀ x, ¬ Rr x → c x = Q.zero) → (∀ x, D x → ¬ Rr x) → ∀ x, D x → c x = Q.zero) ∧
    ((∀ r : Q, Q.eq (Q.mul (Q.zero) (r)) (Q.zero)) ∧ Q.lt Q.zero (Q.mul (qi 1) (dot pA pA))) ∧
    (Q.eq (Q.div (Q.sub Q.one (qf 14 89)) (qf 14 89)) (qf 75 14) ∧ Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89) ∧ Q.eq (Q.div (qf 75 89) (qf 14 89)) (qf 75 14)) ∧
    (Q.eq (Q.mul (Q.recip (Q.mul (qi 2) (qi 3))) (Q.mul (qi 2) (qi 3))) Q.one ∧ Q.eq (Q.recip (Q.recip (qi 6))) (qi 6)) ∧
    (Q.eq (Q.mul (qi 2) (Q.recip (Q.mul (qi 2) (qi 3)))) (Q.recip (qi 3))) ∧
    (Q.eq (Q.mul (Q.div (Q.mul (qi 1) (qi 6)) (qi 1)) (Q.recip (Q.mul (qi 1) (qi 6)))) Q.one ∧ Q.eq (Q.div (qi 1) (qi 1)) Q.one) ∧
    (Q.eq (Q.div (Q.recip (qi 6)) (qi 6)) (Q.mul (Q.recip (qi 6)) (Q.recip (qi 6)))) ∧
    (Q.eq (Q.mul (Q.mul (qf 125663706212 100000000000) (qf 1 1000000)) (qi 299792458)) (qf 4709128920835668637 12500000000000000)) ∧
    ((List.range 128).all (fun a => (List.range 128).all fun b => !((fun (a b : Nat) => (List.range 7).all fun i => a / (2 ^ i) % 2 ≤ b / (2 ^ i) % 2) a b) || decide ((fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a ≤ (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) b)) = true ∧ (List.range 128).all (fun a => (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a + (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) (127 - a) == 7) = true) ∧
    ((∀ c a b : Q, Q.eq (Q.sub (Q.mul (c) (a)) (Q.mul (c) (b))) (Q.mul (c) (Q.sub (a) (b)))) ∧ (∀ c a b : Nat, a ≤ b → c * a ≤ c * b)) ∧
    (Q.eq (Q.div (qi 9) (Q.mul (Q.mul (qi 4) (qi 3)) (Q.mul (qi 6) (qi 1)))) (Q.div (qi 9) (Q.mul (qi 4) (Q.mul (qi 3) (qi 6))))) ∧
    (∀ a : Q, Q.eq (Q.sub (a) (a)) (Q.zero)) ∧
    (∀ P G X : Q, Q.eq (Q.add (Q.mul (Q.neg (Q.mul (Q.mul (qf 4 3) (P)) (G))) (X)) (Q.mul (qf 1 3) (Q.mul (Q.mul (Q.mul (qi 4) (P)) (G)) (X)))) (Q.zero)) ∧
    (Q.eq (qsum []) Q.zero ∧ (∀ s : Q, Q.eq (Q.mul (s) (Q.zero)) (Q.zero))) ∧
    ((∀ r : Q, Q.eq (Q.mul (Q.zero) (r)) (Q.zero)) ∧ Q.lt Q.zero (Q.mul (qi 1) (dot pA pA))) ∧
    ((List.range 128).all (fun a => (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) (127 - a) == 7 - (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a) = true ∧ Q.eq (Q.div (Q.sub (qi 7) (qi 1)) (qi 1)) (Q.div (Q.sub Q.one (qf 1 7)) (qf 1 7))) ∧
    (Q.eq (Q.div (qf 120 1000) (qf 224 10000)) (qf 75 14) ∧ Q.eq (Q.recip (Q.add Q.one (qf 75 14))) (qf 14 89) ∧ Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89)) ∧
    ((List.range 30).all (fun N => (List.range (N + 1)).all fun k => decide (Q.eq (Q.div (Q.sub Q.one (Q.div (qi ((k + 1 : Nat) : Int)) (qi ((N + 1 : Nat) : Int)))) (Q.div (qi ((k + 1 : Nat) : Int)) (qi ((N + 1 : Nat) : Int)))) (Q.div (Q.sub (qi ((N : Nat) : Int)) (qi ((k : Nat) : Int))) (qi ((k + 1 : Nat) : Int))))) = true) ∧
    (∀ P G a b : Q, Q.eq (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (Q.add (a) (b))) (Q.add (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (a)) (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (b)))) ∧
    (∀ P G Gm T r : Q, Q.eq (Q.mul (Q.mul (Q.mul (qi 16) (P)) (G)) (Q.sub (Q.mul (Gm) (r)) (Q.mul (Q.inv 1) (T)))) (Q.sub (Q.mul (Q.mul (Q.mul (Q.mul (qi 16) (P)) (G)) (r)) (Gm)) (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (T)))) ∧
    (∀ c2 ci P G rho : Q, Q.eq (Q.mul (Q.mul (c2) (Q.inv 1)) (Q.mul (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (ci)) (Q.mul (rho) (c2)))) (Q.mul (Q.mul (Q.mul (Q.mul (qi 4) (P)) (G)) (rho)) (Q.mul (Q.mul (c2) (c2)) (ci)))) ∧
    (∀ P G8 T vi : Q, Q.eq (Q.mul (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G8)) (T)) (vi)) (Q.mul (Q.mul (Q.mul (qi 8) (P)) (Q.mul (G8) (vi))) (T))) ∧
    (∀ s : Q, Q.eq (Q.add (Q.mul (Q.inv 1) (Q.mul (Q.sub (s) (Q.zero)) (Q.sub (s) (Q.zero)))) (Q.mul (Q.inv 1) (Q.mul (Q.sub (Q.neg (s)) (Q.zero)) (Q.sub (Q.neg (s)) (Q.zero))))) (Q.mul (s) (s))) ∧
    (∀ r C u : Q, Q.eq (Q.mul (r) (Q.sub (Q.one) (Q.sub (Q.one) (Q.mul (C) (u))))) (Q.mul (C) (Q.mul (r) (u)))) ∧
    (Q.eq (Q.mul (Q.sub Q.one (qf 1 3)) Q.one) (Q.sub Q.one (qf 1 3)) ∧ Q.eq (Q.div (Q.sub Q.one (qf 1 3)) (Q.sub Q.one (qf 1 6))) (qf 4 5)) ∧
    (Q.eq (Q.div (Q.mul (qi 2) (qi 132712440000000000000)) (Q.mul (qi 299792458) (qi 299792458))) (qf 9479460000000000000 3209839924060063)) ∧
    ((∀ P G M ci : Q, Q.eq (Q.mul (Q.mul (qi 4) (P)) (Q.mul (Q.mul (Q.mul (qi 2) (G)) (Q.mul (M) (ci))) (Q.mul (Q.mul (qi 2) (G)) (Q.mul (M) (ci))))) (Q.mul (Q.mul (Q.mul (Q.mul (qi 16) (P)) (Q.mul (G) (G))) (Q.mul (M) (M))) (Q.mul (ci) (ci)))) ∧ (∀ M h : Q, Q.eq (Q.sub (Q.mul (Q.add __V2__ __V4__) (Q.add __V2__ __V4__)) (Q.mul __V2__ __V2__)) (Q.add (Q.mul (Q.mul (qi 2) __V2__) __V4__) (Q.mul __V4__ __V4__)))) ∧
    ((∀ a b : Q, Q.eq (Q.neg (a)) (Q.add (Q.neg (Q.add (a) (b))) (b))) ∧ (∀ o i H : Q, Q.eq (Q.add (Q.sub (H) __V3__) __V4__) (Q.sub (Q.add (H) __V4__) __V3__))) ∧
    ((∀ z : List Q, Q.eq (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 11 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 14 Q.zero)))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 11 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 14 Q.zero))))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 14 Q.zero))))) (Q.add (Q.add (Q.mul (z.getD 9 Q.zero) (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 0 Q.zero)) (Q.mul (z.getD 3 Q.zero) (z.getD 3 Q.zero))) (Q.mul (z.getD 6 Q.zero) (z.getD 6 Q.zero))) (z.getD 12 Q.zero)) (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 1 Q.zero)) (Q.mul (z.getD 3 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 6 Q.zero) (z.getD 7 Q.zero))) (z.getD 13 Q.zero))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 2 Q.zero)) (Q.mul (z.getD 3 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 6 Q.zero) (z.getD 8 Q.zero))) (z.getD 14 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 1 Q.zero) (z.getD 0 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 3 Q.zero))) (Q.mul (z.getD 7 Q.zero) (z.getD 6 Q.zero))) (z.getD 12 Q.zero)) (Q.mul (Q.add (Q.add (Q.mul (z.getD 1 Q.zero) (z.getD 1 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 7 Q.zero) (z.getD 7 Q.zero))) (z.getD 13 Q.zero))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 1 Q.zero) (z.getD 2 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero))) (z.getD 14 Q.zero))))) (Q.mul (z.getD 11 Q.zero) (Q.add (Q.add (Q.mul (Q.add (Q.add (Q.mul (z.getD 2 Q.zero) (z.getD 0 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 3 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 6 Q.zero))) (z.getD 12 Q.zero)) (Q.mul (Q.add (Q.add (Q.mul (z.getD 2 Q.zero) (z.getD 1 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 7 Q.zero))) (z.getD 13 Q.zero))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 2 Q.zero) (z.getD 2 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 8 Q.zero))) (z.getD 14 Q.zero)))))) ∧ (∀ p q : Pt, Q.eq (dot (turn p) (turn q)) (dot p q))) ∧
    (2 + 2 = 4 ∧ (0 : Int) - 2 = -2) ∧
    ((2 : Int) - 8 = -6 ∧ 6 + 2 = 8 ∧ (-6 : Int) + 4 = -2 ∧ (-6 : Int) - (-4) = -2) ∧
    (∀ P G rho p L : Q, Q.eq (Q.mul (Q.neg (Q.inv 1)) (Q.add (Q.mul (qf 1 3) (Q.add (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (rho)) (L))) (Q.sub (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (p)) (L)))) (Q.add (Q.mul (Q.neg (Q.mul (Q.mul (qf 4 3) (P)) (G))) (Q.add (rho) (Q.mul (qi 3) (p)))) (Q.mul (qf 1 3) (L)))) ∧
    (∀ k x y ci : Q, Q.eq (Q.mul (Q.mul (k) (Q.add (Q.sub (Q.mul (Q.sub (x) (Q.zero)) (Q.sub (x) (Q.zero))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.sub (x) (Q.zero)) (Q.sub (y) (Q.zero))) (Q.mul (Q.sub (y) (Q.zero)) (Q.sub (x) (Q.zero)))))) (Q.mul (Q.sub (y) (Q.zero)) (Q.sub (y) (Q.zero))))) (ci)) (Q.mul (Q.mul (k) (Q.add (Q.sub (Q.mul (x) (x)) (Q.mul (Q.inv 1) (Q.add (Q.mul (x) (y)) (Q.mul (y) (x))))) (Q.mul (y) (y)))) (ci))) ∧
    (Q.eq (Q.mul (qf 14 89) (qf 315 1000)) (qf 441 8900) ∧ Q.eq (Q.mul (qf 75 89) (qf 315 1000)) (qf 189 712) ∧ Q.eq (Q.add (qf 441 8900) (qf 189 712)) (qf 315 1000) ∧ Q.eq (Q.add (qf 315 1000) (qf 685 1000)) Q.one) ∧
    ((∀ P G M ci : Q, Q.eq (Q.mul (Q.mul (qi 4) (P)) (Q.mul (Q.mul (Q.mul (qi 2) (G)) (Q.mul (M) (ci))) (Q.mul (Q.mul (qi 2) (G)) (Q.mul (M) (ci))))) (Q.mul (Q.mul (Q.mul (Q.mul (qi 16) (P)) (Q.mul (G) (G))) (Q.mul (M) (M))) (Q.mul (ci) (ci)))) ∧ (∀ M h : Q, Q.eq (Q.sub (Q.mul (Q.add __V2__ __V4__) (Q.add __V2__ __V4__)) (Q.mul __V2__ __V2__)) (Q.add (Q.mul (Q.mul (qi 2) __V2__) __V4__) (Q.mul __V4__ __V4__)))) ∧
    (∀ xs : List Nat, (xs.all (· == 0) = true ∨ xs.any (· != 0) = true) ∧ ¬ (xs.all (· == 0) = true ∧ xs.any (· != 0) = true)) ∧
    ((∀ xs : List Nat, xs.foldr (· + ·) 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧ (∀ (M : Nat) (xs : List Nat), (∀ x, x ∈ xs → x ≤ M) → xs.foldr (· + ·) 0 ≤ xs.length * M)) ∧
    (∀ X : Q, Q.eq (Q.add (Q.sub (Q.one) (X)) (X)) (Q.one)) ∧
    ((∀ P x : Q, Q.eq (P) (Q.add (Q.mul (P) (Q.sub (Q.one) (x))) (Q.mul (P) (x)))) ∧ (∀ P x : Q, Q.eq (Q.mul (Q.mul (P) (Q.sub (Q.one) (x))) (x)) (Q.mul (Q.mul (P) (x)) (Q.sub (Q.one) (x))))) ∧
    (∀ x0 x1 x2 x3 x4 x5 x6 d0 d1 d2 d3 d4 d5 d6 h : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.add (x0) (Q.mul (h) (d0))) (Q.add (x0) (Q.mul (h) (d0)))) (Q.mul (Q.add (x1) (Q.mul (h) (d1))) (Q.add (x1) (Q.mul (h) (d1))))) (Q.mul (Q.add (x2) (Q.mul (h) (d2))) (Q.add (x2) (Q.mul (h) (d2))))) (Q.mul (Q.add (x3) (Q.mul (h) (d3))) (Q.add (x3) (Q.mul (h) (d3))))) (Q.mul (Q.add (x4) (Q.mul (h) (d4))) (Q.add (x4) (Q.mul (h) (d4))))) (Q.mul (Q.add (x5) (Q.mul (h) (d5))) (Q.add (x5) (Q.mul (h) (d5))))) (Q.mul (Q.add (x6) (Q.mul (h) (d6))) (Q.add (x6) (Q.mul (h) (d6))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (x0)) (Q.mul (x1) (x1))) (Q.mul (x2) (x2))) (Q.mul (x3) (x3))) (Q.mul (x4) (x4))) (Q.mul (x5) (x5))) (Q.mul (x6) (x6)))) (Q.add (Q.mul (Q.mul (qi 2) (h)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (x0) (d0)) (Q.mul (x1) (d1))) (Q.mul (x2) (d2))) (Q.mul (x3) (d3))) (Q.mul (x4) (d4))) (Q.mul (x5) (d5))) (Q.mul (x6) (d6)))) (Q.mul (Q.mul (h) (h)) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (d0) (d0)) (Q.mul (d1) (d1))) (Q.mul (d2) (d2))) (Q.mul (d3) (d3))) (Q.mul (d4) (d4))) (Q.mul (d5) (d5))) (Q.mul (d6) (d6)))))) ∧
    ((∀ x y : Q, Q.eq (Q.sub (Q.add (Q.mul (x) (Q.mul (Q.sub (Q.one) (x)) (y))) (x)) (Q.one)) (Q.mul (Q.sub (Q.one) (x)) (Q.sub (Q.mul (x) (y)) (Q.one)))) ∧ Ph.eq (Ph.sub (Ph.add (Ph.mul phiInv (Ph.mul (Ph.sub Ph.one phiInv) phi)) phiInv) Ph.one) Ph.zero) ∧
    (Ph.eq (Ph.mul phiInv phiInv) (Ph.sub Ph.one phiInv) ∧ Ph.eq (Ph.mul phiInv (Ph.add phiInv Ph.one)) Ph.one ∧ Ph.eq (Ph.mul (Ph.sub Ph.one phiInv) phi) phiInv ∧ Ph.eq (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) phiInv ∧ Ph.eq (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub Ph.zero Ph.one) (Ph.sub (Ph.add phi phi) Ph.one))) (Ph.sub Ph.zero phi)) ∧
    ([qf 1 1, qf 1 2, qf 2 3, qf 3 5, qf 5 8, qf 8 13, qf 13 21].length = 7 ∧ (List.range 39).all (fun n => decide (Q.eq (Q.recip (Q.add Q.one (qf ((fun n : Nat => (Nat.repeat (fun p : Nat × Nat => (p.2, p.1 + p.2)) n (0, 1)).1) (n + 1) : Int) ((fun n : Nat => (Nat.repeat (fun p : Nat × Nat => (p.2, p.1 + p.2)) n (0, 1)).1) (n + 2))))) (qf ((fun n : Nat => (Nat.repeat (fun p : Nat × Nat => (p.2, p.1 + p.2)) n (0, 1)).1) (n + 2) : Int) ((fun n : Nat => (Nat.repeat (fun p : Nat × Nat => (p.2, p.1 + p.2)) n (0, 1)).1) (n + 3))))) = true ∧ (List.range 7).all (fun n => decide (Q.eq (qf ((fun n : Nat => (Nat.repeat (fun p : Nat × Nat => (p.2, p.1 + p.2)) n (0, 1)).1) (n + 1) : Int) ((fun n : Nat => (Nat.repeat (fun p : Nat × Nat => (p.2, p.1 + p.2)) n (0, 1)).1) (n + 2))) ([qf 1 1, qf 1 2, qf 2 3, qf 3 5, qf 5 8, qf 8 13, qf 13 21].getD n Q.zero))) = true) ∧
    (Ph.eq (Ph.sub (Ph.sub (Ph.mul phi phi) phi) Ph.one) Ph.zero ∧ Ph.eq (Ph.add Ph.one phiInv) phi ∧ Ph.eq (Ph.mul phi phiInv) Ph.one) ∧
    (Ph.eq (Ph.mul phiInv (Ph.add Ph.one phiInv)) Ph.one) ∧
    (Ph.eq (Ph.mul (Ph.sub (Ph.add phi phi) Ph.one) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 5)) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧ Ph.eq (Ph.mul (Ph.add Ph.one (Ph.sub (Ph.add phi phi) Ph.one)) phiInv) (phc (qi 2)) ∧ Ph.eq (Ph.mul (phc (qi 2)) phiInv) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) ∧
    (Q.eq (Q.recip (qi 3)) (qf 1 3) ∧ Q.eq (Q.recip (qi 2)) (qf 1 2) ∧ 3 ≠ 1 ∧ 2 ≠ 1) ∧
    (Q.lt (qi 2) (Q.div (qi 4669201609102990671853203820466) (qi (10 ^ 30))) ∧ Q.lt (qi 2) (Q.div (qi 2502907875095892822283902873218) (qi (10 ^ 30))) ∧ (5 : Nat) < 9 ∧ Ph.eq (Ph.mul (Ph.sub (Ph.add phi phi) Ph.one) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 5))) ∧
    (Q.lt (qi 2) (Q.div (qi 4669201609102990671853203820466) (qi (10 ^ 30))) ∧ Q.lt (qi 2) (Q.div (qi 2502907875095892822283902873218) (qi (10 ^ 30))) ∧ (5 : Nat) < 9 ∧ Ph.eq (Ph.mul (Ph.sub (Ph.add phi phi) Ph.one) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 5))) ∧
    (Ph.eq (Ph.sub Ph.one (Ph.mul (phc (qf 6124 10000)) phi)) (Ph.mul (phc (qf 1 5000)) (Ph.sub (phc (qi 3469)) (Ph.mul (phc (qi 1531)) (Ph.sub (Ph.add phi phi) Ph.one)))) ∧ Ph.eq (Ph.mul (Ph.sub phiInv (phc (qf 6124 10000))) phi) (Ph.sub Ph.one (Ph.mul (phc (qf 6124 10000)) phi)) ∧ 3469 * 3469 = 12033961 ∧ 1531 * 1531 * 5 = 11719805 ∧ (11719805 : Nat) < 12033961 ∧ 3469 - 50 = 3419 ∧ 3419 * 3419 = 11689561 ∧ (11689561 : Nat) < 11719805) ∧
    (Ph.eq (Ph.sub (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one) Ph.zero ∧ (1 : Nat) < 5 ∧ (5 : Nat) < 9 ∧ Ph.eq (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) phiInv) ∧
    (Ph.eq (Ph.mul phiInv (Ph.add Ph.one phiInv)) Ph.one) ∧
    ((∀ H : Q, Q.eq (Q.sub (Q.mul (Q.mul (qi 3) (H)) (Q.mul (qi 3) (H))) (Q.mul (qi 3) (Q.mul (H) (H)))) (Q.mul (qi 6) (Q.mul (H) (H)))) ∧ (∀ H m P G : Q, Q.eq (Q.mul (Q.mul (Q.mul (qi 3) (Q.mul (H) (H))) (m)) (Q.mul (Q.mul (qi 16) (P)) (G))) (Q.mul (Q.mul (qi 6) (Q.mul (H) (H))) (Q.mul (m) (Q.mul (Q.mul (qi 8) (P)) (G)))))) ∧
    (∀ u X : Q, Q.eq (Q.add (Q.mul (Q.mul (qi 3) (u)) (X)) (Q.mul (Q.mul (qi 3) (Q.sub (Q.one) (u))) (X))) (Q.mul (qi 3) (X))) ∧
    (Q.eq (Q.sub Q.one (qf 315 1000)) (qf 685 1000) ∧ Q.eq (qf 685 1000) (qf 137 200)) ∧
    (Q.eq (Q.div (qi 67400) (Q.mul (qi 1000000) (Q.mul (qi 648000) (qi 149597870700)))) (qf 337 484697101068000000000) ∧ Q.eq (Q.div (Q.mul (qf 662607015 (10 ^ 42)) (qf 337 (2 * 484697101068000000000))) (Q.mul (qf 1602176634 (10 ^ 28)) (qi (10 ^ 9)))) (Q.mul (qf 46520534178125000000 32357098745778585213) (qf 1 (10 ^ 42)))) ∧
    ((∀ h c r e : Q, Q.eq (Q.mul (Q.mul (Q.mul (h) (c)) (r)) (Q.mul (Q.mul (Q.mul (c) (c)) (Q.mul (c) (c))) __V4__)) (Q.mul (Q.mul (h) (Q.mul (Q.mul (Q.mul (c) (c)) (Q.mul (c) (c))) (c))) (Q.mul (r) __V4__))) ∧ Q.eq (qf 667430 (10 ^ 16)) (Q.div (qi 667430) (qi (10 ^ 16)))) ∧
    (Q.eq (Q.mul (qf 137 200) (qi 3)) (qf 411 200) ∧ (∀ h H e K : Q, Q.eq (Q.mul (Q.mul (Q.mul (Q.mul (h) (H)) (e)) (Q.mul (Q.mul (h) (H)) (e))) (Q.mul (h) (K))) (Q.mul (Q.mul (Q.mul (h) (h)) (h)) (Q.mul (Q.mul (H) (H)) (Q.mul (Q.mul (e) (e)) (K)))))) ∧
    (Q.eq (Q.mul (qi 3) (qf 685 1000)) (qf 2055 1000) ∧ Q.eq (Q.mul (qi 3) (qf 2 3)) (qi 2) ∧ Q.eq (Q.sub (qf 2055 1000) (qi 2)) (qf 55 1000)) ∧
    (Ph.eq (Ph.sub Ph.one phiInv) (Ph.mul phiInv phiInv) ∧ Ph.eq (Ph.mul (phc (Q.inv 1)) (Ph.sub (phc (qi 3)) (Ph.sub (Ph.add phi phi) Ph.one))) (Ph.mul phiInv phiInv) ∧ Ph.eq (Ph.mul phi (Ph.mul phiInv phiInv)) phiInv ∧ Ph.eq (Ph.add phiInv (Ph.mul phiInv phiInv)) Ph.one) ∧
    (Ph.eq (Ph.mul (phc (qi 3)) (Ph.sub Ph.one phiInv)) (Ph.mul (phc (qi 3)) (Ph.mul phiInv phiInv))) ∧
    ((Q.eq (Q.sub Q.one (qf 315 1000)) (qf 685 1000) ∧ Q.eq (qf 685 1000) (qf 137 200)) ∧ (Ph.eq (Ph.mul (Ph.sub (Ph.add phi phi) Ph.one) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 5)) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧ Ph.eq (Ph.mul (Ph.add Ph.one (Ph.sub (Ph.add phi phi) Ph.one)) phiInv) (phc (qi 2)) ∧ Ph.eq (Ph.mul (phc (qi 2)) phiInv) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one))) ∧
    (∀ z : List Q, Q.eq (Q.mul (z.getD 40 Q.zero) (Q.sub (Q.mul (z.getD 0 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 4 Q.zero)))) (Q.neg (Q.mul (z.getD 40 Q.zero) (Q.sub (Q.mul (z.getD 1 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 5 Q.zero))))) ∧ Q.eq (Q.mul (z.getD 40 Q.zero) (Q.add (Q.add (Q.sub (Q.sub (Q.add (Q.mul (z.getD 12 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 32 Q.zero))) (Q.mul (z.getD 16 Q.zero) (z.getD 5 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 28 Q.zero))) (Q.sub (Q.sub (Q.add (Q.mul (z.getD 17 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 25 Q.zero))) (Q.mul (z.getD 9 Q.zero) (z.getD 6 Q.zero))) (Q.mul (z.getD 0 Q.zero) (z.getD 33 Q.zero)))) (Q.sub (Q.sub (Q.add (Q.mul (z.getD 10 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 30 Q.zero))) (Q.mul (z.getD 14 Q.zero) (z.getD 4 Q.zero))) (Q.mul (z.getD 1 Q.zero) (z.getD 26 Q.zero))))) (Q.mul (z.getD 40 Q.zero) (Q.sub (Q.add (Q.add (Q.mul (Q.sub (z.getD 12 Q.zero) (z.getD 9 Q.zero)) (z.getD 6 Q.zero)) (Q.mul (Q.sub (z.getD 17 Q.zero) (z.getD 14 Q.zero)) (z.getD 4 Q.zero))) (Q.mul (Q.sub (z.getD 10 Q.zero) (z.getD 16 Q.zero)) (z.getD 5 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.sub (z.getD 33 Q.zero) (z.getD 30 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.sub (z.getD 26 Q.zero) (z.getD 32 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.sub (z.getD 28 Q.zero) (z.getD 25 Q.zero))))))) ∧
    (∀ P G c4 EF u w : Q, Q.eq (Q.mul (Q.mul (Q.mul (Q.mul (qi 16) (P)) (Q.mul (G) (G))) (Q.mul (Q.mul (c4) (EF)) (u))) (w)) (Q.mul (Q.mul (Q.mul (qi 4) (G)) (EF)) (Q.mul (Q.mul (Q.mul (Q.mul (qi 4) (P)) (G)) (u)) (Q.mul (c4) (w))))) ∧
    ((∀ G : Q, Q.eq (Q.mul (Q.mul (qi 4) (G)) (Q.zero)) (Q.zero)) ∧ (∀ c x r : Nat, 0 < c → 0 < x → 0 < r + c * x)) ∧
    (∀ G EF r : Q, Q.eq (Q.mul (Q.mul (Q.mul (qi 4) (G)) (EF)) (r)) (Q.mul (EF) (Q.mul (Q.mul (qi 4) (G)) (r)))) ∧
    ((∀ (α : Type) (div : α → Q) (flux : (α → Prop) → Q), (∀ x, flux (fun y => y = x) = div x) → (∀ V, flux V = Q.zero) → ∀ x, div x = Q.zero) ∧ (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (w.getD 0 Q.zero) (w.getD 1 Q.zero)) (w.getD 2 Q.zero)) (w.getD 3 Q.zero)) (w.getD 4 Q.zero)) (w.getD 5 Q.zero)) (Q.neg (w.getD 0 Q.zero))) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.neg (w.getD 3 Q.zero))) (Q.neg (w.getD 8 Q.zero))) (Q.neg (w.getD 12 Q.zero))) (Q.neg (w.getD 15 Q.zero))) (w.getD 18 Q.zero)) (w.getD 19 Q.zero)) (Q.neg (w.getD 4 Q.zero))) (Q.neg (w.getD 9 Q.zero))) (Q.neg (w.getD 13 Q.zero))) (Q.neg (w.getD 16 Q.zero))) (Q.neg (w.getD 18 Q.zero))) (w.getD 20 Q.zero)) (Q.neg (w.getD 5 Q.zero))) (Q.neg (w.getD 10 Q.zero))) (Q.neg (w.getD 14 Q.zero))) (Q.neg (w.getD 17 Q.zero))) (Q.neg (w.getD 19 Q.zero))) (Q.neg (w.getD 20 Q.zero))) Q.zero)) ∧
    ((∀ rho uk kk : Q, Q.eq (Q.add (Q.mul (Q.add (rho) (Q.zero)) (Q.mul (uk) (uk))) (Q.mul (Q.zero) (kk))) (Q.mul (rho) (Q.mul (uk) (uk)))) ∧ (∀ r x : Nat, 0 ≤ r * (x * x))) ∧
    ((∀ P R1 R2 R3 R4 : Q, Q.eq (Q.mul (Q.mul (Q.mul (Q.mul (qi 2) (P)) (R1)) (Q.mul (Q.mul (qi 2) (P)) (R2))) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (R3)) (Q.mul (Q.mul (qi 2) (P)) (R4)))) (Q.mul (Q.mul (qi 16) (Q.mul (Q.mul (P) (P)) (Q.mul (P) (P)))) (Q.mul (Q.mul (R1) (R2)) (Q.mul (R3) (R4))))) ∧ ((List.range 6).all (fun n => (List.range 6).all fun k => decide (Pt.eq ((fun (n k : Nat) => (⟨Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).x), Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).y)⟩ : Pt)) n k) (pscl (qi (ap [0, 1, 3, 4, 3, 1] n)) (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA)))) = true)) ∧
    (∀ x0 x1 x2 x3 x4 x5 x6 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.mul (Q.zero) (Q.zero))) (Q.mul (Q.zero) (Q.zero))) (Q.mul (Q.zero) (Q.zero))) (Q.mul (Q.zero) (Q.zero))) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧
    ((∀ a b c d h1 h2 v1 v2 : Q, Q.eq (Q.sub (Q.add (Q.mul (a) (Q.add (h1) (v1))) (Q.mul (b) (Q.add (h2) (v2)))) (Q.add (Q.mul (a) (h1)) (Q.mul (b) (h2)))) (Q.add (Q.mul (a) (v1)) (Q.mul (b) (v2)))) ∧ (∀ h y : Q, Q.eq (Q.add (Q.mul (Q.one) (Q.zero)) (Q.mul (Q.zero) (y))) (Q.zero))) ∧
    (∀ g11 g12 g22 hx hy vx vy : Q, Q.eq (Q.add (Q.add (Q.mul (g11) (Q.mul (Q.add (hx) (vx)) (Q.add (hx) (vx)))) (Q.mul (g12) (Q.add (Q.mul (Q.add (hx) (vx)) (Q.add (hy) (vy))) (Q.mul (Q.add (hy) (vy)) (Q.add (hx) (vx)))))) (Q.mul (g22) (Q.mul (Q.add (hy) (vy)) (Q.add (hy) (vy))))) (Q.add (Q.add (Q.add (Q.add (Q.mul (g11) (Q.mul (hx) (hx))) (Q.mul (g12) (Q.add (Q.mul (hx) (hy)) (Q.mul (hy) (hx))))) (Q.mul (g22) (Q.mul (hy) (hy)))) (Q.mul (qi 2) (Q.add (Q.add (Q.mul (g11) (Q.mul (hx) (vx))) (Q.mul (g12) (Q.add (Q.mul (hx) (vy)) (Q.mul (hy) (vx))))) (Q.mul (g22) (Q.mul (hy) (vy)))))) (Q.add (Q.add (Q.mul (g11) (Q.mul (vx) (vx))) (Q.mul (g12) (Q.add (Q.mul (vx) (vy)) (Q.mul (vy) (vx))))) (Q.mul (g22) (Q.mul (vy) (vy)))))) ∧
    (∀ steps : List Nat, (∀ s, s ∈ steps → s = 0) → steps.foldr (· + ·) 0 = 0) ∧
    (∀ h : Q, Q.eq (Q.add (Q.mul (h) (h)) (Q.mul (Q.zero) (Q.zero))) (Q.mul (h) (h))) ∧
    ((∀ ax ay bx by : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay))) (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by)))) (Q.mul (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))) (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))))) (Q.mul (qf 3 4) (Q.mul (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx))) (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx)))))) ∧ (∀ a0 a1 a2 b0 b1 b2 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.add (Q.add (Q.mul (b0) (b0)) (Q.mul (b1) (b1))) (Q.mul (b2) (b2)))) (Q.mul (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))) (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))))) (Q.add (Q.add (Q.mul (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0))) (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0)))) (Q.mul (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))) (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))))) (Q.mul (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1))) (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1))))))) ∧
    (∀ A D0 J0 J1 J2 J3 : Q, Q.eq (Q.add (Q.mul (A) (Q.add (Q.mul (A) (Q.add (Q.mul (A) (Q.add (Q.mul (A) (D0)) (J0))) (J1))) (J2))) (J3)) (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.mul (Q.mul (A) (A)) (Q.mul (A) (A))) (D0)) (Q.mul (Q.mul (Q.mul (A) (A)) (A)) (J0))) (Q.mul (Q.mul (A) (A)) (J1))) (Q.mul (A) (J2))) (J3))) ∧
    (∀ D Dp h : Q, Q.eq (Q.sub (Q.mul (Q.add (D) (Q.mul (h) (Dp))) (Q.add (D) (Q.mul (h) (Dp)))) (Q.mul (D) (D))) (Q.add (Q.mul (Q.mul (qi 2) (h)) (Q.mul (D) (Dp))) (Q.mul (Q.mul (h) (h)) (Q.mul (Dp) (Dp))))) ∧
    (∀ (y j : Nat → Nat), (∀ n, y (n + 1) ≤ y n + j n) → ∀ n, y n ≤ y 0 + Nat.rec (motive := fun _ => Nat) 0 (fun k s => s + j k) n) ∧
    (∀ y : Nat → Nat, (∀ n, y (n + 1) ≤ y n + 0) → y 0 = 0 → ∀ n, y n = 0) ∧
    (∀ D Dp h : Q, Q.eq (Q.sub (Q.mul (Q.add (D) (Q.mul (h) (Dp))) (Q.add (D) (Q.mul (h) (Dp)))) (Q.mul (D) (D))) (Q.add (Q.mul (Q.mul (qi 2) (h)) (Q.mul (D) (Dp))) (Q.mul (Q.mul (h) (h)) (Q.mul (Dp) (Dp))))) ∧
    (∀ d0 d1 d2 d3 d4 d5 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (d0) (Q.add (Q.sub (d1) (Q.mul (qi 2) (d0))) (d5))) (Q.mul (d1) (Q.add (Q.sub (d2) (Q.mul (qi 2) (d1))) (d0)))) (Q.mul (d2) (Q.add (Q.sub (d3) (Q.mul (qi 2) (d2))) (d1)))) (Q.mul (d3) (Q.add (Q.sub (d4) (Q.mul (qi 2) (d3))) (d2)))) (Q.mul (d4) (Q.add (Q.sub (d5) (Q.mul (qi 2) (d4))) (d3)))) (Q.mul (d5) (Q.add (Q.sub (d0) (Q.mul (qi 2) (d5))) (d4)))) (Q.neg (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (d1) (d0)) (Q.sub (d1) (d0))) (Q.mul (Q.sub (d2) (d1)) (Q.sub (d2) (d1)))) (Q.mul (Q.sub (d3) (d2)) (Q.sub (d3) (d2)))) (Q.mul (Q.sub (d4) (d3)) (Q.sub (d4) (d3)))) (Q.mul (Q.sub (d5) (d4)) (Q.sub (d5) (d4)))) (Q.mul (Q.sub (d0) (d5)) (Q.sub (d0) (d5)))))) ∧
    (∀ l a b : Q, Q.eq (Q.sub (Q.add (Q.mul (Q.mul (l) (l)) (Q.mul (a) (a))) (Q.mul (b) (b))) (Q.mul (Q.mul (qi 2) (l)) (Q.mul (a) (b)))) (Q.mul (Q.sub (Q.mul (l) (a)) (b)) (Q.sub (Q.mul (l) (a)) (b)))) ∧
    ((List.range 6).all (fun n => (List.range 6).all fun k => decide (Pt.eq ((fun (n k : Nat) => (⟨Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).x), Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).y)⟩ : Pt)) n k) (pscl (qi (ap [0, 1, 3, 4, 3, 1] n)) (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA)))) = true) ∧
    (∀ E g V W : Q, Q.eq (Q.add (Q.mul (Q.mul (g) (E)) (V)) (Q.mul (E) (W))) (Q.mul (E) (Q.add (W) (Q.mul (g) (V))))) ∧
    (∀ l p q : Nat, p ≤ q → p * l ≤ (q + q) * l) ∧
    ((∀ k : Nat, 1 * 1 ≤ (k + 1) * (k + 1)) ∧ ((List.range 6).all (fun n => (List.range 6).all fun k => decide (Pt.eq ((fun (n k : Nat) => (⟨Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).x), Q.sub (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y) (Q.add (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 5)) pA).y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * (k + 1)) pA).y)⟩ : Pt)) n k) (pscl (qi (ap [0, 1, 3, 4, 3, 1] n)) (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA)))) = true)) ∧
    (∀ a0 l E : Q, Q.eq (Q.mul (a0) (Q.neg (Q.mul (l) (E)))) (Q.mul (Q.neg (l)) (Q.mul (a0) (E)))) ∧
    (∀ lk l1 t : Q, Q.eq (Q.sub (Q.neg (Q.mul (Q.mul (qi 2) (lk)) (t))) (Q.neg (Q.mul (Q.mul (qi 2) (l1)) (t)))) (Q.neg (Q.mul (Q.mul (qi 2) (Q.sub (lk) (l1))) (t)))) ∧
    (∀ a0 P l E : Q, Q.eq (Q.mul (a0) (Q.neg (Q.mul (Q.mul (P) (l)) (E)))) (Q.mul (Q.neg (Q.mul (P) (l))) (Q.mul (a0) (E)))) ∧
    (∀ l E J r : Q, Q.eq (Q.add (Q.add (Q.mul (Q.neg (l)) (Q.mul (qi 2) (E))) (Q.mul (Q.mul (Q.inv 1) (l)) (Q.mul (qi 2) (E)))) (Q.mul (Q.mul (J) (J)) (r))) (Q.add (Q.mul (Q.neg (l)) (E)) (Q.mul (Q.mul (J) (J)) (r)))) ∧
    (∀ l E0 c E : Q, Q.eq (Q.add (Q.mul (E0) (Q.neg (Q.mul (l) (E)))) (Q.mul (c) (Q.mul (l) (E)))) (Q.add (Q.mul (Q.neg (l)) (Q.add (Q.mul (E0) (E)) (Q.mul (c) (Q.sub (Q.one) (E))))) (Q.mul (l) (c)))) ∧
    ((∀ J0 b l Eb El u : Q, Q.eq (Q.mul (J0) (Q.mul (Q.add (Q.mul (Q.neg (b)) (Eb)) (Q.mul (l) (El))) (u))) (Q.add (Q.mul (Q.neg (l)) (Q.mul (J0) (Q.mul (Q.sub (Eb) (El)) (u)))) (Q.mul (Q.mul (J0) (Eb)) (Q.mul (Q.sub (l) (b)) (u))))) ∧ (∀ J0 u : Q, Q.eq (Q.mul (J0) (Q.mul (Q.sub (Q.one) (Q.one)) (u))) (Q.zero))) ∧
    ((List.range 7).all (fun i => decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) 6 (loc i)) (loc i))) = true ∧ (List.range 5).all (fun k => !decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (k + 1) pA) pA)) = true ∧ (List.range 6).all (fun k => (List.range 7).all fun i => decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (6 * k) (loc i)) (loc i))) = true) ∧
    (∀ P u w1 w2 w3 w4 : Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w1)) (u)) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w1)) (u))) (Q.mul (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w2)) (u)) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w2)) (u)))) (Q.mul (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w3)) (u)) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w3)) (u)))) (Q.mul (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w4)) (u)) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (w4)) (u)))) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (Q.mul (qi 2) (P))) (Q.mul (Q.add (Q.add (Q.add (Q.mul (w1) (w1)) (Q.mul (w2) (w2))) (Q.mul (w3) (w3))) (Q.mul (w4) (w4))) (Q.mul (u) (u))))) ∧
    (∀ P Ri ki Rj kj : Q, Q.eq (Q.mul (Q.mul (Q.mul (qi 2) (P)) (Q.mul (Ri) (ki))) (Q.mul (Rj) (kj))) (Q.mul (Q.mul (Q.mul (qi 2) (P)) (Q.mul (Rj) (kj))) (Q.mul (Ri) (ki)))) ∧
    (∀ e R1 R2 R3 R4 : Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (Q.mul (R1) (R1)) (Q.mul (e) (e))) (Q.mul (Q.mul (R2) (R2)) (Q.mul (e) (e)))) (Q.mul (Q.mul (R3) (R3)) (Q.mul (e) (e)))) (Q.mul (Q.mul (R4) (R4)) (Q.mul (e) (e)))) (Q.mul (Q.mul (e) (e)) (Q.add (Q.add (Q.add (Q.mul (R1) (R1)) (Q.mul (R2) (R2))) (Q.mul (R3) (R3))) (Q.mul (R4) (R4))))) ∧
    (4 + 1 = 5 ∧ 1 + 2 + 1 = 4 ∧ (List.range 10).all (fun n => decide (5 ≤ 4 + (n + 1))) = true) ∧
    ((∀ r5 ri5 b : Q, Q.eq (Q.mul (r5) (Q.mul (Q.neg (Q.mul (qi 4) (b))) (ri5))) (Q.mul (Q.neg (Q.mul (qi 4) (b))) (Q.mul (r5) (ri5)))) ∧ (∀ P3 r5 ri5 : Q, Q.eq (Q.mul (Q.mul (P3) (r5)) (Q.mul (qi 4) (ri5))) (Q.mul (Q.mul (qi 4) (P3)) (Q.mul (r5) (ri5)))) ∧ (∀ r4 ri4 b : Q, Q.eq (Q.mul (r4) (Q.mul (Q.neg (Q.mul (qi 3) (b))) (ri4))) (Q.mul (Q.neg (Q.mul (qi 3) (b))) (Q.mul (r4) (ri4)))) ∧ 6 - 2 = 4 ∧ 4 + 1 + 1 = 6) ∧
    (∀ c2 ci J : Q, Q.eq (Q.neg (Q.mul (c2) (Q.neg (Q.mul (J) (ci))))) (Q.mul (J) (Q.mul (c2) (ci)))) ∧
    (∀ Pw A Ai : Q, Q.eq (Q.mul (Q.mul (Pw) (Ai)) (A)) (Q.mul (Pw) (Q.mul (A) (Ai)))) ∧
    ((∀ r5 ri5 b : Q, Q.eq (Q.mul (r5) (Q.mul (Q.neg (Q.mul (qi 4) (b))) (ri5))) (Q.mul (Q.neg (Q.mul (qi 4) (b))) (Q.mul (r5) (ri5)))) ∧ (∀ P3 r5 ri5 : Q, Q.eq (Q.mul (Q.mul (P3) (r5)) (Q.mul (qi 4) (ri5))) (Q.mul (Q.mul (qi 4) (P3)) (Q.mul (r5) (ri5)))) ∧ (∀ r4 ri4 b : Q, Q.eq (Q.mul (r4) (Q.mul (Q.neg (Q.mul (qi 3) (b))) (ri4))) (Q.mul (Q.neg (Q.mul (qi 3) (b))) (Q.mul (r4) (ri4)))) ∧ 6 - 2 = 4 ∧ 4 + 1 + 1 = 6) ∧
    ((∀ ax ay bx by : Q, Q.eq (Q.add (Q.sub (Q.mul (Q.sub (ax) (bx)) (Q.sub (ax) (bx))) (Q.mul (Q.inv 1) (Q.add (Q.mul (Q.sub (ax) (bx)) (Q.sub (ay) (by))) (Q.mul (Q.sub (ay) (by)) (Q.sub (ax) (bx)))))) (Q.mul (Q.sub (ay) (by)) (Q.sub (ay) (by)))) (Q.sub (Q.add (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay))) (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by)))) (Q.mul (qi 2) (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by)))))) ∧ ((∀ ax ay bx by : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay))) (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by)))) (Q.mul (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))) (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))))) (Q.mul (qf 3 4) (Q.mul (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx))) (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx)))))) ∧ (∀ a0 a1 a2 b0 b1 b2 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.add (Q.add (Q.mul (b0) (b0)) (Q.mul (b1) (b1))) (Q.mul (b2) (b2)))) (Q.mul (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))) (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))))) (Q.add (Q.add (Q.mul (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0))) (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0)))) (Q.mul (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))) (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))))) (Q.mul (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1))) (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1)))))))) ∧
    (∀ a x e L : Q, Q.eq (Q.sub (Q.add (Q.mul (a) (x)) (Q.mul (Q.sub (Q.one) (a)) (e))) (L)) (Q.add (Q.mul (a) (Q.sub (x) (L))) (Q.mul (Q.sub (Q.one) (a)) (Q.sub (e) (L))))) ∧
    (∀ x r : Nat, x * x ≤ x * x + r) ∧
    ((List.range 30).all (fun n => decide (Q.lt Q.zero (Nat.repeat (fun q => Q.mul (Q.inv 1) q) n Q.one))) = true ∧ (List.range 30).all (fun n => decide (Q.le (Nat.repeat (fun q => Q.mul (Q.inv 1) q) (n + 1) Q.one) (Q.recip (qi ((n + 1 : Nat) : Int))))) = true) ∧
    (∀ (α : Type) (C D : α → Prop), ∀ x, (C x ∧ D x) → C x) ∧
    ((List.range 3).all (fun i => (List.range 3).all fun j => decide (Q.le Q.zero (Q.sub Q.one (Q.div (dot (loc (i + 1)) (loc (j + 1))) (dot pA pA)))) && decide (Q.le (Q.sub Q.one (Q.div (dot (loc (i + 1)) (loc (j + 1))) (dot pA pA))) (qi 2)) && (decide (Q.eq (Q.sub Q.one (Q.div (dot (loc (i + 1)) (loc (j + 1))) (dot pA pA))) Q.zero) == (i == j))) = true) ∧
    ((∀ g1 g2 m11 m12 m22 : Q, Q.eq (Q.add (Q.mul (g1) (Q.neg (Q.add (Q.mul (m11) (g1)) (Q.mul (m12) (g2))))) (Q.mul (g2) (Q.neg (Q.add (Q.mul (m12) (g1)) (Q.mul (m22) (g2)))))) (Q.neg (Q.add (Q.mul (g1) (Q.add (Q.mul (m11) (g1)) (Q.mul (m12) (g2)))) (Q.mul (g2) (Q.add (Q.mul (m12) (g1)) (Q.mul (m22) (g2))))))) ∧ (∀ v1 v2 x2 x3 x4 a11 a12 a21 a22 : Q, Q.eq (Q.add (Q.add (Q.mul (Q.add (Q.mul (a11) (a11)) (Q.mul (a21) (a21))) (Q.mul (v1) (v1))) (Q.mul (qi 2) (Q.mul (Q.add (Q.mul (a11) (a12)) (Q.mul (a21) (a22))) (Q.mul (v1) (v2))))) (Q.mul (Q.add (Q.mul (a12) (a12)) (Q.mul (a22) (a22))) (Q.mul (v2) (v2)))) (Q.add (Q.mul (Q.add (Q.mul (a11) (v1)) (Q.mul (a12) (v2))) (Q.add (Q.mul (a11) (v1)) (Q.mul (a12) (v2)))) (Q.mul (Q.add (Q.mul (a21) (v1)) (Q.mul (a22) (v2))) (Q.add (Q.mul (a21) (v1)) (Q.mul (a22) (v2))))))) ∧
    (Q.eq (Q.div (Q.sub Q.one (qf 14 89)) (qf 14 89)) (qf 75 14) ∧ Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89) ∧ Q.eq (Q.div (qf 75 89) (qf 14 89)) (qf 75 14)) ∧
    (∀ B W : Q, Q.eq (Q.neg (B)) (Q.add (Q.neg (Q.add (B) (W))) (W))) ∧
    ((∀ (α : Type) (div : α → Q) (flux : (α → Prop) → Q), (∀ x, flux (fun y => y = x) = div x) → (∀ V, flux V = Q.zero) → ∀ x, div x = Q.zero) ∧ (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (w.getD 0 Q.zero) (w.getD 1 Q.zero)) (w.getD 2 Q.zero)) (w.getD 3 Q.zero)) (w.getD 4 Q.zero)) (w.getD 5 Q.zero)) (Q.neg (w.getD 0 Q.zero))) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.neg (w.getD 3 Q.zero))) (Q.neg (w.getD 8 Q.zero))) (Q.neg (w.getD 12 Q.zero))) (Q.neg (w.getD 15 Q.zero))) (w.getD 18 Q.zero)) (w.getD 19 Q.zero)) (Q.neg (w.getD 4 Q.zero))) (Q.neg (w.getD 9 Q.zero))) (Q.neg (w.getD 13 Q.zero))) (Q.neg (w.getD 16 Q.zero))) (Q.neg (w.getD 18 Q.zero))) (w.getD 20 Q.zero)) (Q.neg (w.getD 5 Q.zero))) (Q.neg (w.getD 10 Q.zero))) (Q.neg (w.getD 14 Q.zero))) (Q.neg (w.getD 17 Q.zero))) (Q.neg (w.getD 19 Q.zero))) (Q.neg (w.getD 20 Q.zero))) Q.zero)) ∧
    (∀ r GM w u : Q, Q.eq (Q.mul (Q.add (Q.mul (Q.sub (r) (Q.mul (qi 2) (GM))) (w)) (Q.mul (Q.mul (qi 2) (GM)) (w))) (Q.mul (Q.sub (r) (Q.mul (qi 2) (GM))) (u))) (Q.mul (Q.mul (r) (u)) (Q.mul (Q.sub (r) (Q.mul (qi 2) (GM))) (w)))) ∧
    ((List.range 128).all (fun a => (List.range 128).all fun b => !((fun (a b : Nat) => (List.range 7).all fun i => a / (2 ^ i) % 2 ≤ b / (2 ^ i) % 2) a b) || decide ((fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a ≤ (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) b)) = true ∧ (List.range 128).all (fun a => (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a + (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) (127 - a) == 7) = true) ∧
    (∀ w1 w2 w3 : Q, Q.eq (Q.add (Q.add (Q.mul (w1) (Q.mul (Q.zero) (Q.zero))) (Q.mul (w2) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (w3) (Q.mul (Q.zero) (Q.zero)))) (Q.zero)) ∧
    ((∀ g1 g2 m11 m12 m22 : Q, Q.eq (Q.add (Q.mul (g1) (Q.neg (Q.add (Q.mul (m11) (g1)) (Q.mul (m12) (g2))))) (Q.mul (g2) (Q.neg (Q.add (Q.mul (m12) (g1)) (Q.mul (m22) (g2)))))) (Q.neg (Q.add (Q.mul (g1) (Q.add (Q.mul (m11) (g1)) (Q.mul (m12) (g2)))) (Q.mul (g2) (Q.add (Q.mul (m12) (g1)) (Q.mul (m22) (g2))))))) ∧ (∀ v1 v2 x2 x3 x4 a11 a12 a21 a22 : Q, Q.eq (Q.add (Q.add (Q.mul (Q.add (Q.mul (a11) (a11)) (Q.mul (a21) (a21))) (Q.mul (v1) (v1))) (Q.mul (qi 2) (Q.mul (Q.add (Q.mul (a11) (a12)) (Q.mul (a21) (a22))) (Q.mul (v1) (v2))))) (Q.mul (Q.add (Q.mul (a12) (a12)) (Q.mul (a22) (a22))) (Q.mul (v2) (v2)))) (Q.add (Q.mul (Q.add (Q.mul (a11) (v1)) (Q.mul (a12) (v2))) (Q.add (Q.mul (a11) (v1)) (Q.mul (a12) (v2)))) (Q.mul (Q.add (Q.mul (a21) (v1)) (Q.mul (a22) (v2))) (Q.add (Q.mul (a21) (v1)) (Q.mul (a22) (v2))))))) ∧
    ((∀ P G r rp h : Q, Q.eq (Q.sub (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (Q.add (r) (Q.mul (h) (rp)))) (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (r))) (Q.mul (h) (Q.mul (Q.mul (Q.mul (qi 8) (P)) (G)) (rp)))) ∧ (∀ c a b : Nat, a ≤ b → c * a ≤ c * b)) ∧
    (∀ P G X L : Q, Q.eq (Q.add (Q.mul (Q.neg (Q.mul (Q.mul (qf 4 3) (P)) (G))) (X)) (Q.mul (qf 1 3) (L))) (Q.mul (qf 1 3) (Q.sub (L) (Q.mul (Q.mul (Q.mul (qi 4) (P)) (G)) (X))))) ∧
    (∀ X K Y : Q, Q.eq (Q.sub (Q.add (X) (Y)) (K)) (Q.add (Q.sub (X) (K)) (Y))) ∧
    (∀ rp a rho ad ai : Q, Q.eq (Q.add (Q.mul (rp) (Q.mul (Q.mul (a) (a)) (a))) (Q.mul (Q.mul (qi 3) (rho)) (Q.mul (Q.mul (a) (a)) (ad)))) (Q.add (Q.add (Q.mul (Q.mul (Q.mul (a) (a)) (a)) (rp)) (Q.mul (Q.mul (qi 3) (rho)) (Q.mul (Q.mul (Q.mul (a) (a)) (ad)) (Q.mul (a) (ai))))) (Q.mul (Q.mul (Q.mul (qi 3) (rho)) (Q.mul (Q.mul (a) (a)) (ad))) (Q.sub (Q.one) (Q.mul (a) (ai)))))) ∧
    (∀ P G rho p L K : Q, Q.eq (Q.sub (Q.add (Q.mul (Q.neg (Q.mul (Q.mul (qf 4 3) (P)) (G))) (Q.add (rho) (Q.mul (qi 3) (p)))) (Q.mul (qf 1 3) (L))) (Q.add (Q.sub (Q.mul (Q.mul (Q.mul (qf 8 3) (P)) (G)) (rho)) (K)) (Q.mul (qf 1 3) (L)))) (Q.add (Q.mul (Q.neg (Q.mul (Q.mul (qi 4) (P)) (G))) (Q.add (rho) (p))) (K))) ∧
    (∀ C : Q, Q.eq (Q.mul (C) (Q.zero)) (Q.zero)) ∧
    ((∀ (α : Type) (div : α → Q) (flux : (α → Prop) → Q), (∀ x, flux (fun y => y = x) = div x) → (∀ V, flux V = Q.zero) → ∀ x, div x = Q.zero) ∧ (∀ w : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (w.getD 0 Q.zero) (w.getD 1 Q.zero)) (w.getD 2 Q.zero)) (w.getD 3 Q.zero)) (w.getD 4 Q.zero)) (w.getD 5 Q.zero)) (Q.neg (w.getD 0 Q.zero))) (w.getD 6 Q.zero)) (w.getD 7 Q.zero)) (w.getD 8 Q.zero)) (w.getD 9 Q.zero)) (w.getD 10 Q.zero)) (Q.neg (w.getD 1 Q.zero))) (Q.neg (w.getD 6 Q.zero))) (w.getD 11 Q.zero)) (w.getD 12 Q.zero)) (w.getD 13 Q.zero)) (w.getD 14 Q.zero)) (Q.neg (w.getD 2 Q.zero))) (Q.neg (w.getD 7 Q.zero))) (Q.neg (w.getD 11 Q.zero))) (w.getD 15 Q.zero)) (w.getD 16 Q.zero)) (w.getD 17 Q.zero)) (Q.neg (w.getD 3 Q.zero))) (Q.neg (w.getD 8 Q.zero))) (Q.neg (w.getD 12 Q.zero))) (Q.neg (w.getD 15 Q.zero))) (w.getD 18 Q.zero)) (w.getD 19 Q.zero)) (Q.neg (w.getD 4 Q.zero))) (Q.neg (w.getD 9 Q.zero))) (Q.neg (w.getD 13 Q.zero))) (Q.neg (w.getD 16 Q.zero))) (Q.neg (w.getD 18 Q.zero))) (w.getD 20 Q.zero)) (Q.neg (w.getD 5 Q.zero))) (Q.neg (w.getD 10 Q.zero))) (Q.neg (w.getD 14 Q.zero))) (Q.neg (w.getD 17 Q.zero))) (Q.neg (w.getD 19 Q.zero))) (Q.neg (w.getD 20 Q.zero))) Q.zero)) ∧
    (∀ p q ka kb c : Q, Q.eq (Q.mul (Q.add (p) (q)) (Q.add (Q.mul (p) (Q.mul (Q.sub (ka) (c)) (Q.sub (ka) (c)))) (Q.mul (q) (Q.mul (Q.sub (kb) (c)) (Q.sub (kb) (c)))))) (Q.add (Q.mul (Q.mul (p) (q)) (Q.mul (Q.sub (ka) (kb)) (Q.sub (ka) (kb)))) (Q.mul (Q.sub (Q.mul (Q.add (p) (q)) (c)) (Q.add (Q.mul (p) (ka)) (Q.mul (q) (kb)))) (Q.sub (Q.mul (Q.add (p) (q)) (c)) (Q.add (Q.mul (p) (ka)) (Q.mul (q) (kb))))))) ∧
    ((List.range 7).all (fun i => decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) 6 (loc i)) (loc i))) = true ∧ (List.range 5).all (fun k => !decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (k + 1) pA) pA)) = true ∧ (List.range 6).all (fun k => (List.range 7).all fun i => decide (Pt.eq (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (6 * k) (loc i)) (loc i))) = true) ∧
    ((∀ ax ay bx by : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay))) (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by)))) (Q.mul (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))) (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))))) (Q.mul (qf 3 4) (Q.mul (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx))) (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx)))))) ∧ (∀ a0 a1 a2 b0 b1 b2 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.add (Q.add (Q.mul (b0) (b0)) (Q.mul (b1) (b1))) (Q.mul (b2) (b2)))) (Q.mul (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))) (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))))) (Q.add (Q.add (Q.mul (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0))) (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0)))) (Q.mul (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))) (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))))) (Q.mul (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1))) (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1))))))) ∧
    (Q.eq (Q.recip (Q.add Q.one Q.zero)) Q.one ∧ (∀ u w x h : Q, Q.eq (Q.mul (Q.mul (h) (x)) (Q.sub (Q.add (Q.one) (x)) (Q.add (Q.add (Q.one) (x)) (h)))) (Q.mul (Q.neg (h)) (Q.mul (h) (x))))) ∧
    ((List.range 30).all (fun n => decide (Q.le (Nat.repeat (fun q => Q.mul (Q.inv 1) q) (n + 1) Q.one) (Q.mul (Q.inv 1) (Nat.repeat (fun q => Q.mul (Q.inv 1) q) n Q.one)))) = true ∧ (List.range 30).all (fun n => decide (Q.le (Nat.repeat (fun q => Q.mul (Q.inv 1) q) (n + 1) Q.one) (Q.recip (qi ((n + 1 : Nat) : Int))))) = true) ∧
    (Q.eq (Q.add (Q.add (Q.add (Q.add Q.one Q.one) (Q.inv 1)) (Q.neg (qf 1 3))) (qf 2 7)) (Q.add Q.one (Q.add (Q.add (Q.add Q.one (Q.inv 1)) (Q.neg (qf 1 3))) (qf 2 7))) ∧ (∀ E x Ei : Q, Q.eq (Q.mul (E) (Q.add (Q.one) (Q.mul (x) (Ei)))) (Q.add (E) (Q.mul (x) (Q.mul (E) (Ei)))))) ∧
    (∀ c P : Q, Q.eq (Q.mul (P) (c)) (Q.mul (c) (P))) ∧
    (∀ w wi : Q, Q.eq (Q.mul (w) (wi)) (Q.mul (wi) (w))) ∧
    ((∀ xs : List Nat, xs.foldr (· + ·) 0 = 0 ↔ ∀ x, x ∈ xs → x = 0) ∧ (∀ (M : Nat) (xs : List Nat), (∀ x, x ∈ xs → x ≤ M) → xs.foldr (· + ·) 0 ≤ xs.length * M)) ∧
    (∀ D r : Q, Q.eq (Q.mul (D) (r)) (Q.mul (r) (D))) ∧
    ((∀ m D : Nat, m - D = 0 → m ≤ D) ∧ (∀ c x r : Nat, 0 < c → 0 < x → 0 < r + c * x)) ∧
    (∀ a b : Q, Q.eq (Q.sub (Q.sub (a) (b)) (Q.zero)) (Q.sub (a) (b))) ∧
    ((∀ a b c d : Q, Q.eq (Q.add (Q.mul (a) (d)) (Q.mul (b) (Q.neg (c)))) (Q.sub (Q.mul (a) (d)) (Q.mul (b) (c)))) ∧ (∀ a b c d : Q, Q.eq (Q.add (Q.mul (a) (Q.neg (b))) (Q.mul (b) (a))) (Q.zero))) ∧
    (3 * 3 * (3 * 3 - 1) / 12 = 6 ∧ 3 * (3 + 1) / 2 = 6) ∧
    ((∀ (α : Type) (P NP : α → Prop), (∀ x, NP x → P x) → (∀ x, P x → NP x) → ∀ x, P x ↔ NP x) ∧ (∀ C V : Nat, C - V = 0 → C ≤ V)) ∧
    ((List.range 51).all (fun p => (List.range (p + 1)).length == p + 1) = true) ∧
    (∀ p : Nat, 1 + p + 1 + 1 = p + 3) ∧
    (∀ t t' q : Nat, t * (q + 1) = t' * (q + 1) → t = t') ∧
    ((∀ a b c d : Nat, d ≤ a + b + c + d) ∧ (∀ a b c d A B C D : Nat, a ≤ A → b ≤ B → c ≤ C → d ≤ D → a + b + c + d ≤ A + B + C + D)) ∧
    ((List.range 10).all (fun n => decide (Q.eq (qsum ((List.range (n + 1)).map fun _ => Q.recip (qi ((n + 1 : Nat) : Int)))) Q.one)) = true ∧ Q.eq (Q.div (qi 7) (qi 7)) Q.one) ∧
    ((∀ p : Nat, (List.replicate p 1).foldr (· + ·) 0 = p)) ∧
    (∀ c a b d n : Q, Q.eq (Q.mul (c) (Q.add (Q.add (Q.mul (a) (Q.mul (n) (n))) (Q.mul (b) (n))) (d))) (Q.add (Q.add (Q.mul (Q.mul (c) (a)) (Q.mul (n) (n))) (Q.mul (Q.mul (c) (b)) (n))) (Q.mul (c) (d)))) ∧
    (∀ k : Nat, 1 * 1 ≤ (k + 1) * (k + 1)) ∧
    ((List.range 12).all (fun p => (Nat.repeat (fun L : List (List Nat) => L.flatMap fun w => [0 :: w, 1 :: w]) p [[]]).length == 2 ^ p) = true) ∧
    (∀ p : Nat, 1 ≤ p → p * 1 ≤ p * p) ∧
    (∀ E : Nat, E ≤ 0 → E = 0) ∧
    (∀ mu E Ei : Q, Q.eq (Q.mul (Q.mul (Q.mul (qi 2) (mu)) (E)) (Q.mul (Ei) (qf 1 4))) (Q.mul (Q.mul (Q.inv 1) (mu)) (Q.mul (E) (Ei)))) ∧
    ((∀ g li L : Q, Q.eq (Q.add (Q.mul (Q.neg (Q.mul (g) (g))) (li)) (Q.mul (Q.mul (Q.inv 1) (L)) (Q.mul (Q.mul (g) (li)) (Q.mul (g) (li))))) (Q.add (Q.neg (Q.mul (Q.mul (Q.inv 1) (Q.mul (g) (g))) (li))) (Q.mul (Q.mul (Q.mul (Q.inv 1) (Q.mul (g) (g))) (li)) (Q.sub (Q.mul (L) (li)) (Q.one))))) ∧ (∀ li mu e : Q, Q.eq (Q.sub (e) (Q.mul (Q.mul (Q.inv 1) (li)) (Q.mul (Q.mul (qi 2) (mu)) (e)))) (Q.mul (Q.sub (Q.one) (Q.mul (mu) (li))) (e)))) ∧
    (∀ d D : Nat, d ≤ D → d * d ≤ D * D) ∧
    (∀ mi L : Q, Q.eq (Q.mul (Q.mul (qi 2) (mi)) (Q.mul (Q.inv 1) (L))) (Q.mul (L) (mi))) ∧
    (∀ a b c d p : Nat, 1 ≤ p → a * p ≤ a * (p * p) ∧ b * p ≤ b * (p * p) ∧ d * p ≤ d * (p * p)) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 3 Q.zero) (z.getD 6 Q.zero))) (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 4 Q.zero) (z.getD 9 Q.zero)))) (Q.mul (z.getD 0 Q.zero) (Q.mul (z.getD 5 Q.zero) (z.getD 12 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 3 Q.zero) (z.getD 7 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 4 Q.zero) (z.getD 10 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.mul (z.getD 5 Q.zero) (z.getD 13 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 3 Q.zero) (z.getD 8 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 4 Q.zero) (z.getD 11 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.mul (z.getD 5 Q.zero) (z.getD 14 Q.zero)))) (Q.mul (Q.inv 1) (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (Q.mul (qi 2) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 7 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 8 Q.zero))))) (Q.mul (z.getD 4 Q.zero) (Q.mul (qi 2) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 11 Q.zero)))))) (Q.mul (z.getD 5 Q.zero) (Q.mul (qi 2) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 14 Q.zero))))))) ∧ Q.eq (Q.add (Q.add (Q.add (Q.mul (z.getD 16 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 15 Q.zero) (z.getD 19 Q.zero))) (Q.add (Q.mul (z.getD 17 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 15 Q.zero) (z.getD 23 Q.zero)))) (Q.add (Q.mul (z.getD 18 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 15 Q.zero) (z.getD 27 Q.zero)))) (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 16 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 17 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 18 Q.zero))) (Q.mul (z.getD 15 Q.zero) (Q.add (Q.add (z.getD 19 Q.zero) (z.getD 23 Q.zero)) (z.getD 27 Q.zero))))) ∧
    (∀ d0 d1 d2 d3 d4 d5 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (d0) (Q.add (Q.sub (d1) (Q.mul (qi 2) (d0))) (d5))) (Q.mul (d1) (Q.add (Q.sub (d2) (Q.mul (qi 2) (d1))) (d0)))) (Q.mul (d2) (Q.add (Q.sub (d3) (Q.mul (qi 2) (d2))) (d1)))) (Q.mul (d3) (Q.add (Q.sub (d4) (Q.mul (qi 2) (d3))) (d2)))) (Q.mul (d4) (Q.add (Q.sub (d5) (Q.mul (qi 2) (d4))) (d3)))) (Q.mul (d5) (Q.add (Q.sub (d0) (Q.mul (qi 2) (d5))) (d4)))) (Q.neg (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (Q.sub (d1) (d0)) (Q.sub (d1) (d0))) (Q.mul (Q.sub (d2) (d1)) (Q.sub (d2) (d1)))) (Q.mul (Q.sub (d3) (d2)) (Q.sub (d3) (d2)))) (Q.mul (Q.sub (d4) (d3)) (Q.sub (d4) (d3)))) (Q.mul (Q.sub (d5) (d4)) (Q.sub (d5) (d4)))) (Q.mul (Q.sub (d0) (d5)) (Q.sub (d0) (d5)))))) ∧
    (∀ (y j : Nat → Nat), (∀ n, y (n + 1) ≤ y n + j n) → ∀ n, y n ≤ y 0 + Nat.rec (motive := fun _ => Nat) 0 (fun k s => s + j k) n) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 15 Q.zero))) (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 18 Q.zero)))) (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 12 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 21 Q.zero)))) (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 9 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 12 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 15 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 18 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 21 Q.zero)))) ∧ Q.eq (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 16 Q.zero))) (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 19 Q.zero)))) (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 13 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 22 Q.zero)))) (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 10 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 13 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 16 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 19 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 22 Q.zero)))) ∧ Q.eq (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 17 Q.zero))) (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 20 Q.zero)))) (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 14 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 23 Q.zero)))) (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 11 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 14 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 17 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 20 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 23 Q.zero))))) ∧
    (∀ x y C C0 : Nat, x ≤ C * y → y ≤ 2 * C0 → x ≤ C * (2 * C0)) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 17 Q.zero))) (Q.add (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 23 Q.zero)))) (Q.add (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 26 Q.zero)))) (Q.neg (Q.add (Q.mul (z.getD 9 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 19 Q.zero))))) (Q.neg (Q.add (Q.mul (z.getD 10 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 25 Q.zero))))) (Q.neg (Q.add (Q.mul (z.getD 11 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 28 Q.zero))))) (Q.add (Q.sub (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.add (z.getD 17 Q.zero) (Q.neg (z.getD 19 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.add (z.getD 23 Q.zero) (Q.neg (z.getD 25 Q.zero))))) (Q.mul (z.getD 2 Q.zero) (Q.add (z.getD 26 Q.zero) (Q.neg (z.getD 28 Q.zero))))) (Q.add (Q.add (Q.mul (Q.add (z.getD 8 Q.zero) (Q.neg (z.getD 10 Q.zero))) (z.getD 3 Q.zero)) (Q.mul (Q.add (Q.neg (z.getD 5 Q.zero)) (z.getD 9 Q.zero)) (z.getD 6 Q.zero))) (Q.mul (Q.add (z.getD 4 Q.zero) (Q.neg (z.getD 6 Q.zero))) (z.getD 9 Q.zero)))) (Q.mul (Q.add (z.getD 8 Q.zero) (Q.neg (z.getD 10 Q.zero))) (Q.add (Q.add (z.getD 3 Q.zero) (z.getD 7 Q.zero)) (z.getD 11 Q.zero)))) ∧ Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.neg (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 14 Q.zero)))) (Q.neg (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 17 Q.zero))))) (Q.neg (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 20 Q.zero))))) (Q.add (Q.mul (z.getD 9 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 18 Q.zero)))) (Q.add (Q.mul (z.getD 10 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 24 Q.zero)))) (Q.add (Q.mul (z.getD 11 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 27 Q.zero)))) (Q.add (Q.sub (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.add (Q.neg (z.getD 14 Q.zero)) (z.getD 18 Q.zero))) (Q.mul (z.getD 1 Q.zero) (Q.add (Q.neg (z.getD 17 Q.zero)) (z.getD 24 Q.zero)))) (Q.mul (z.getD 2 Q.zero) (Q.add (Q.neg (z.getD 20 Q.zero)) (z.getD 27 Q.zero)))) (Q.add (Q.add (Q.mul (Q.add (z.getD 8 Q.zero) (Q.neg (z.getD 10 Q.zero))) (z.getD 4 Q.zero)) (Q.mul (Q.add (Q.neg (z.getD 5 Q.zero)) (z.getD 9 Q.zero)) (z.getD 7 Q.zero))) (Q.mul (Q.add (z.getD 4 Q.zero) (Q.neg (z.getD 6 Q.zero))) (z.getD 10 Q.zero)))) (Q.mul (Q.add (Q.neg (z.getD 5 Q.zero)) (z.getD 9 Q.zero)) (Q.add (Q.add (z.getD 3 Q.zero) (z.getD 7 Q.zero)) (z.getD 11 Q.zero)))) ∧ Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 13 Q.zero))) (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 16 Q.zero)))) (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 19 Q.zero)))) (Q.neg (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 15 Q.zero))))) (Q.neg (Q.add (Q.mul (z.getD 7 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 21 Q.zero))))) (Q.neg (Q.add (Q.mul (z.getD 8 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 24 Q.zero))))) (Q.add (Q.sub (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (Q.add (z.getD 13 Q.zero) (Q.neg (z.getD 15 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.add (z.getD 16 Q.zero) (Q.neg (z.getD 21 Q.zero))))) (Q.mul (z.getD 2 Q.zero) (Q.add (z.getD 19 Q.zero) (Q.neg (z.getD 24 Q.zero))))) (Q.add (Q.add (Q.mul (Q.add (z.getD 8 Q.zero) (Q.neg (z.getD 10 Q.zero))) (z.getD 5 Q.zero)) (Q.mul (Q.add (Q.neg (z.getD 5 Q.zero)) (z.getD 9 Q.zero)) (z.getD 8 Q.zero))) (Q.mul (Q.add (z.getD 4 Q.zero) (Q.neg (z.getD 6 Q.zero))) (z.getD 11 Q.zero)))) (Q.mul (Q.add (z.getD 4 Q.zero) (Q.neg (z.getD 6 Q.zero))) (Q.add (Q.add (z.getD 3 Q.zero) (z.getD 7 Q.zero)) (z.getD 11 Q.zero))))) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 17 Q.zero))) (Q.add (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 23 Q.zero)))) (Q.add (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 26 Q.zero)))) (Q.neg (Q.add (Q.add (Q.add (Q.mul (z.getD 9 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 19 Q.zero))) (Q.add (Q.mul (z.getD 10 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 25 Q.zero)))) (Q.add (Q.mul (z.getD 11 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 28 Q.zero)))))) (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 8 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 11 Q.zero))) (Q.neg (Q.add (Q.add (Q.mul (z.getD 9 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 7 Q.zero))) (Q.mul (z.getD 11 Q.zero) (z.getD 10 Q.zero))))) (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 17 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 23 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 26 Q.zero))) (Q.neg (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 19 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 25 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 28 Q.zero)))))) ∧ Q.eq (Q.add (Q.neg (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 14 Q.zero))) (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 17 Q.zero)))) (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 20 Q.zero))))) (Q.add (Q.add (Q.add (Q.mul (z.getD 9 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 18 Q.zero))) (Q.add (Q.mul (z.getD 10 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 24 Q.zero)))) (Q.add (Q.mul (z.getD 11 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 27 Q.zero))))) (Q.add (Q.add (Q.neg (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 5 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 8 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 11 Q.zero)))) (Q.add (Q.add (Q.mul (z.getD 9 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 10 Q.zero) (z.getD 6 Q.zero))) (Q.mul (z.getD 11 Q.zero) (z.getD 9 Q.zero)))) (Q.add (Q.neg (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 14 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 17 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 20 Q.zero)))) (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 18 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 24 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 27 Q.zero))))) ∧ Q.eq (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 13 Q.zero))) (Q.add (Q.mul (z.getD 4 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 16 Q.zero)))) (Q.add (Q.mul (z.getD 5 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 19 Q.zero)))) (Q.neg (Q.add (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 0 Q.zero) (z.getD 15 Q.zero))) (Q.add (Q.mul (z.getD 7 Q.zero) (z.getD 6 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 21 Q.zero)))) (Q.add (Q.mul (z.getD 8 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 2 Q.zero) (z.getD 24 Q.zero)))))) (Q.add (Q.add (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 4 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 7 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 10 Q.zero))) (Q.neg (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 3 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 6 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 9 Q.zero))))) (Q.add (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 13 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 16 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 19 Q.zero))) (Q.neg (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 15 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 21 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 24 Q.zero))))))) ∧
    (∀ x y C C0 : Nat, x ≤ C * y → y ≤ 2 * C0 → x ≤ C * (2 * C0)) ∧
    (∀ Cu y C s nu g : Q, Q.eq (Q.mul (qi 2) (Q.sub (Q.add (Q.mul (Cu) (y)) (Q.mul (C) (s))) (Q.mul (nu) (g)))) (Q.sub (Q.add (Q.mul (Q.mul (qi 2) (Cu)) (y)) (Q.mul (Q.mul (qi 2) (C)) (s))) (Q.mul (Q.mul (qi 2) (nu)) (g)))) ∧
    ((∀ s : Q, Q.eq (Q.sub (Q.add (Q.one) (Q.mul (s) (s))) (Q.mul (qi 2) (s))) (Q.mul (Q.sub (Q.one) (s)) (Q.sub (Q.one) (s)))) ∧ (∀ s y0 b ai a E : Q, Q.eq (Q.mul (Q.add (y0) (Q.mul (b) (ai))) (Q.mul (a) (E))) (Q.add (Q.mul (a) (Q.sub (Q.mul (Q.add (y0) (Q.mul (b) (ai))) (E)) (Q.mul (b) (ai)))) (Q.mul (b) (Q.mul (a) (ai))))) ∧ (∀ K1 K2 : Q, Q.eq (Q.mul (Q.mul (Q.inv 1) (K2)) (Q.add (Q.mul (qi 2) (K1)) (K2))) (Q.mul (K2) (Q.add (K1) (Q.mul (Q.inv 1) (K2)))))) ∧
    (∀ g0 g1 g2 g3 g4 g5 g6 g7 g8 : Q, Q.eq (Q.sub (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (g0)) (Q.mul (g1) (g1))) (Q.mul (g2) (g2))) (Q.mul (g3) (g3))) (Q.mul (g4) (g4))) (Q.mul (g5) (g5))) (Q.mul (g6) (g6))) (Q.mul (g7) (g7))) (Q.mul (g8) (g8))) (Q.add (Q.add (Q.mul (Q.sub (g5) (g7)) (Q.sub (g5) (g7))) (Q.mul (Q.sub (g6) (g2)) (Q.sub (g6) (g2)))) (Q.mul (Q.sub (g1) (g3)) (Q.sub (g1) (g3))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (g0)) (Q.mul (g1) (g3))) (Q.mul (g2) (g6))) (Q.mul (g3) (g1))) (Q.mul (g4) (g4))) (Q.mul (g5) (g7))) (Q.mul (g6) (g2))) (Q.mul (g7) (g5))) (Q.mul (g8) (g8)))) ∧
    (Q.eq (Q.sub (Q.inv 1) (qf 1 3)) (qf 1 6) ∧ Q.eq (Q.add Q.zero (qf 3 6)) (Q.inv 1) ∧ Q.le (Q.inv 1) Q.one) ∧
    (∀ X : Q, Q.eq (Q.add (Q.mul (qi 5) (Q.zero)) (X)) (X)) ∧
    ((∀ m D : Nat, m - D = 0 → m ≤ D) ∧ (∀ c x r : Nat, 0 < c → 0 < x → 0 < r + c * x)) ∧
    ((∀ a0 a1 a2 a3 b0 b1 b2 b3 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b2))) (Q.add (Q.mul (a2) (b1)) (Q.mul (a3) (b3)))) (Q.mul (Q.add (Q.mul (a0) (b1)) (Q.mul (a1) (b3))) (Q.add (Q.mul (a2) (b0)) (Q.mul (a3) (b2))))) (Q.mul (Q.sub (Q.mul (a0) (a3)) (Q.mul (a1) (a2))) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2))))) ∧ (∀ a b : Nat, 1 ≤ a → 1 ≤ b → a * b = 1 → a = 1 ∧ b = 1)) ∧
    ((List.range 100).all (fun p => !((List.range p).all fun d => decide (d < 2) || p % d != 0) || decide (p < 2) || (List.range (p + 1)).all fun a => (List.range (p + 1)).all fun b => a * b != p || a == 1 || b == 1) = true) ∧
    ((∀ d1 d2 d3 q qi : Q, Q.eq (Q.mul (Q.one) (d1)) (d1)) ∧ (∀ d1 d2 d3 q qi : Q, Q.eq (Q.mul (q) (Q.mul (d2) (qi))) (Q.mul (d2) (Q.mul (q) (qi)))) ∧ (12 : Nat) % 3 = 0 ∧ 1 < 3 ∧ 1 < 12 / 3) ∧
    (∀ p : Q, Q.eq (Q.add (Q.sub (Q.mul (p) (Q.sub (Q.mul (Q.one) (Q.one)) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (Q.one)) (Q.mul (Q.zero) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.one) (Q.zero))))) (p)) ∧
    ((∀ a t E Sn Cs u : Q, Q.eq (Q.mul (Q.add (Q.mul (Q.neg (Q.mul (a) (E))) (Q.sub (Q.mul (t) (Sn)) (Q.mul (a) (Cs)))) (Q.mul (E) (Q.add (Q.mul (Q.mul (t) (t)) (Cs)) (Q.mul (Q.mul (a) (t)) (Sn))))) (u)) (Q.mul (Q.mul (E) (Cs)) (Q.mul (Q.add (Q.mul (a) (a)) (Q.mul (t) (t))) (u)))) ∧ Q.eq (Q.mul (qi 2) (Q.div (Q.inv 1) (Q.add (Q.mul (Q.inv 1) (Q.inv 1)) (Q.mul (qi 3) (qi 3))))) (Q.recip (Q.add (qf 1 4) (Q.mul (qi 3) (qi 3))))) ∧
    (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.add (Q.sub (Q.mul (x0) (x6)) (Q.mul (x1) (x7))) (Q.sub (Q.mul (x2) (x8)) (Q.mul (x3) (x9)))) (Q.sub (Q.mul (x4) (x10)) (Q.mul (x5) (x11)))) (Q.add (Q.add (Q.sub (Q.mul (x0) (x6)) (Q.mul (x1) (x7))) (Q.sub (Q.mul (x2) (x8)) (Q.mul (x3) (x9)))) (Q.sub (Q.mul (x4) (x10)) (Q.mul (x5) (x11))))) (Q.mul (Q.add (Q.add (Q.add (Q.mul (x0) (x7)) (Q.mul (x1) (x6))) (Q.add (Q.mul (x2) (x9)) (Q.mul (x3) (x8)))) (Q.add (Q.mul (x4) (x11)) (Q.mul (x5) (x10)))) (Q.neg (Q.add (Q.add (Q.add (Q.mul (x0) (x7)) (Q.mul (x1) (x6))) (Q.add (Q.mul (x2) (x9)) (Q.mul (x3) (x8)))) (Q.add (Q.mul (x4) (x11)) (Q.mul (x5) (x10))))))) (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.sub (Q.mul (Q.sub (Q.mul (x0) (x0)) (Q.mul (x1) (Q.neg (x1)))) (Q.sub (Q.mul (x6) (x6)) (Q.mul (x7) (Q.neg (x7))))) (Q.mul (Q.add (Q.mul (x0) (Q.neg (x1))) (Q.mul (x1) (x0))) (Q.add (Q.mul (x6) (Q.neg (x7))) (Q.mul (x7) (x6))))) (Q.sub (Q.mul (Q.sub (Q.mul (x0) (x2)) (Q.mul (x1) (Q.neg (x3)))) (Q.sub (Q.mul (x6) (x8)) (Q.mul (x7) (Q.neg (x9))))) (Q.mul (Q.add (Q.mul (x0) (Q.neg (x3))) (Q.mul (x1) (x2))) (Q.add (Q.mul (x6) (Q.neg (x9))) (Q.mul (x7) (x8)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x0) (x4)) (Q.mul (x1) (Q.neg (x5)))) (Q.sub (Q.mul (x6) (x10)) (Q.mul (x7) (Q.neg (x11))))) (Q.mul (Q.add (Q.mul (x0) (Q.neg (x5))) (Q.mul (x1) (x4))) (Q.add (Q.mul (x6) (Q.neg (x11))) (Q.mul (x7) (x10)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x2) (x0)) (Q.mul (x3) (Q.neg (x1)))) (Q.sub (Q.mul (x8) (x6)) (Q.mul (x9) (Q.neg (x7))))) (Q.mul (Q.add (Q.mul (x2) (Q.neg (x1))) (Q.mul (x3) (x0))) (Q.add (Q.mul (x8) (Q.neg (x7))) (Q.mul (x9) (x6)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x2) (x2)) (Q.mul (x3) (Q.neg (x3)))) (Q.sub (Q.mul (x8) (x8)) (Q.mul (x9) (Q.neg (x9))))) (Q.mul (Q.add (Q.mul (x2) (Q.neg (x3))) (Q.mul (x3) (x2))) (Q.add (Q.mul (x8) (Q.neg (x9))) (Q.mul (x9) (x8)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x2) (x4)) (Q.mul (x3) (Q.neg (x5)))) (Q.sub (Q.mul (x8) (x10)) (Q.mul (x9) (Q.neg (x11))))) (Q.mul (Q.add (Q.mul (x2) (Q.neg (x5))) (Q.mul (x3) (x4))) (Q.add (Q.mul (x8) (Q.neg (x11))) (Q.mul (x9) (x10)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x4) (x0)) (Q.mul (x5) (Q.neg (x1)))) (Q.sub (Q.mul (x10) (x6)) (Q.mul (x11) (Q.neg (x7))))) (Q.mul (Q.add (Q.mul (x4) (Q.neg (x1))) (Q.mul (x5) (x0))) (Q.add (Q.mul (x10) (Q.neg (x7))) (Q.mul (x11) (x6)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x4) (x2)) (Q.mul (x5) (Q.neg (x3)))) (Q.sub (Q.mul (x10) (x8)) (Q.mul (x11) (Q.neg (x9))))) (Q.mul (Q.add (Q.mul (x4) (Q.neg (x3))) (Q.mul (x5) (x2))) (Q.add (Q.mul (x10) (Q.neg (x9))) (Q.mul (x11) (x8)))))) (Q.sub (Q.mul (Q.sub (Q.mul (x4) (x4)) (Q.mul (x5) (Q.neg (x5)))) (Q.sub (Q.mul (x10) (x10)) (Q.mul (x11) (Q.neg (x11))))) (Q.mul (Q.add (Q.mul (x4) (Q.neg (x5))) (Q.mul (x5) (x4))) (Q.add (Q.mul (x10) (Q.neg (x11))) (Q.mul (x11) (x10))))))) ∧
    (Q.eq (Q.mul Q.one Q.one) Q.one ∧ ((∀ ax ay bx by : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.sub (Q.mul (ax) (ax)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (ay)) (Q.mul (ay) (ax))))) (Q.mul (ay) (ay))) (Q.add (Q.sub (Q.mul (bx) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (bx) (by)) (Q.mul (by) (bx))))) (Q.mul (by) (by)))) (Q.mul (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))) (Q.add (Q.sub (Q.mul (ax) (bx)) (Q.mul (Q.inv 1) (Q.add (Q.mul (ax) (by)) (Q.mul (ay) (bx))))) (Q.mul (ay) (by))))) (Q.mul (qf 3 4) (Q.mul (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx))) (Q.sub (Q.mul (ax) (by)) (Q.mul (ay) (bx)))))) ∧ (∀ a0 a1 a2 b0 b1 b2 : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.add (Q.add (Q.mul (b0) (b0)) (Q.mul (b1) (b1))) (Q.mul (b2) (b2)))) (Q.mul (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))) (Q.add (Q.add (Q.mul (a0) (b0)) (Q.mul (a1) (b1))) (Q.mul (a2) (b2))))) (Q.add (Q.add (Q.mul (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0))) (Q.sub (Q.mul (a0) (b1)) (Q.mul (a1) (b0)))) (Q.mul (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))) (Q.sub (Q.mul (a0) (b2)) (Q.mul (a2) (b0))))) (Q.mul (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1))) (Q.sub (Q.mul (a1) (b2)) (Q.mul (a2) (b1)))))))) ∧
    ((∀ a b s : Q, Q.eq (Q.sub (Q.sub (a) (s)) (Q.sub (b) (s))) (Q.sub (a) (b))) ∧ (∀ y s t : Q, Q.eq (Q.sub (Q.sub (y) (s)) (t)) (Q.sub (y) (Q.add (s) (t))))) ∧
    (∀ K : Q, Q.eq (Q.add (Q.sub (Q.one) (Q.mul (qi 2) (K))) (Q.one)) (Q.mul (qi 2) (Q.sub (Q.one) (K)))) ∧
    (∀ x y z w e : Nat, x ≤ y + z + w → y < e → w < e → x < e + e + z) ∧
    (∀ e ei : Q, Q.eq (Q.mul (ei) (e)) (Q.mul (e) (ei))) ∧
    ((List.range 100).all (fun N => decide (Q.le (qsum ((List.range N).map fun n => Q.recip (qi (((n + 2) * (n + 2) : Nat) : Int)))) Q.one)) = true) ∧
    (∀ f fp g gp fi gi : Q, Q.eq (Q.mul (Q.add (Q.mul (fp) (g)) (Q.mul (f) (gp))) (Q.mul (fi) (gi))) (Q.add (Q.mul (Q.mul (fp) (fi)) (Q.mul (g) (gi))) (Q.mul (Q.mul (gp) (gi)) (Q.mul (f) (fi))))) ∧
    (∀ r : Q, Q.eq (Q.sub (Q.mul (Q.zero) (Q.add (Q.inv 1) (Q.neg (Q.inv 1)))) (Q.mul (Q.neg (Q.one)) (r))) (r)) ∧
    ((∀ u : Q, Q.eq (Q.add (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.neg (Q.one)) (Q.sub (Q.sub (Q.one) (u)) (Q.inv 1)))) (Q.add (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.one) (Q.sub (u) (Q.inv 1))))) ∧ (-1 : Int) * (-1) * (-1) * (-1) = 1) ∧
    (∀ s k : Q, Q.eq (Q.neg (Q.mul (Q.inv 1) (Q.mul (k) (s)))) (Q.mul (Q.neg (Q.mul (Q.inv 1) (k))) (s))) ∧
    ((∀ r : Q, Q.eq (Q.sub (Q.mul (Q.inv 1) (Q.neg (Q.inv 1))) (Q.mul (r) (r))) (Q.sub (Q.neg (Q.mul (r) (r))) (qf 1 4))) ∧ (∀ r : Q, Q.eq (Q.add (Q.mul (Q.inv 1) (r)) (Q.mul (r) (Q.neg (Q.inv 1)))) (Q.zero)) ∧ (∀ r : Q, Q.eq (Q.add (r) (r)) (Q.mul (qi 2) (r)))) ∧
    (∀ Lp g0 : Q, Q.eq (Q.mul (Q.mul (qi 2) (Q.neg (Q.mul (Q.inv 1) (Lp)))) (g0)) (Q.neg (Q.mul (g0) (Lp)))) ∧
    (∀ s : Q, Q.eq (Q.sub (Q.mul (Q.sub (s) (Q.one)) (Q.inv 1)) (Q.inv 1)) (Q.sub (Q.mul (Q.inv 1) (s)) (Q.one))) ∧
    (Q.eq (Q.mul Q.one Q.one) Q.one ∧ (∀ s : Int, Int.natAbs (-s) = Int.natAbs s)) ∧
    ((∀ b t : Q, Q.eq (Q.sub (Q.mul (Q.zero) (Q.sub (b) (Q.inv 1))) (Q.mul (Q.neg (Q.one)) (t))) (t)) ∧ (∀ b t : Q, Q.eq (Q.add (Q.mul (Q.zero) (t)) (Q.mul (Q.neg (Q.one)) (Q.sub (b) (Q.inv 1)))) (Q.neg (Q.sub (b) (Q.inv 1))))) ∧
    (∀ Lp b : Q, Q.eq (Q.neg (Q.mul (Lp) (Q.neg (Q.sub (b) (Q.inv 1))))) (Q.mul (Q.sub (b) (Q.inv 1)) (Lp))) ∧
    (∀ e0 n E : Nat, 1 ≤ e0 → e0 * (n - 1) ≤ E → n - 1 ≤ E) ∧
    (∀ r t : Q, Q.eq (Q.sub (Q.add (Q.add (r) (t)) (Q.zero)) (t)) (r)) ∧
    ((List.range 30).all (fun n => (List.range 30).all fun p => decide (p < 2) || (n + 1) % p == 0 || (List.range (n + 1)).all fun x => x == 0 || (p * x) % (n + 1) != 0 || !((List.range p).all fun d => decide (d < 2) || p % d != 0)) = true) ∧
    (∀ a : Q, Q.eq (Q.add (a) (Q.zero)) (a)) ∧
    (∀ l1 l2 l3 : Q, Q.eq (Q.sub (Q.mul (qi 3) (Q.add (Q.add (Q.mul (l1) (l1)) (Q.mul (l2) (l2))) (Q.mul (l3) (l3)))) (Q.mul (Q.add (Q.add (l1) (l2)) (l3)) (Q.add (Q.add (l1) (l2)) (l3)))) (Q.add (Q.add (Q.mul (Q.sub (l1) (l2)) (Q.sub (l1) (l2))) (Q.mul (Q.sub (l2) (l3)) (Q.sub (l2) (l3)))) (Q.mul (Q.sub (l1) (l3)) (Q.sub (l1) (l3))))) ∧
    (∀ g0 g1 g2 g3 x0 x1 x2 x3 h : Q, Q.eq (Q.sub (Q.mul (Q.add (g0) (Q.mul (h) (x0))) (Q.add (g3) (Q.mul (h) (x3)))) (Q.mul (Q.add (g1) (Q.mul (h) (x1))) (Q.add (g2) (Q.mul (h) (x2))))) (Q.add (Q.add (Q.sub (Q.mul (g0) (g3)) (Q.mul (g1) (g2))) (Q.mul (h) (Q.add (Q.sub (Q.sub (Q.mul (g3) (x0)) (Q.mul (g1) (x2))) (Q.mul (g2) (x1))) (Q.mul (g0) (x3))))) (Q.mul (Q.mul (h) (h)) (Q.sub (Q.mul (x0) (x3)) (Q.mul (x1) (x2)))))) ∧
    (∀ mm mn u : Q, Q.eq (Q.mul (Q.mul (Q.mul (mm) (mn)) (u)) (u)) (Q.mul (Q.mul (mm) (u)) (Q.mul (mn) (u)))) ∧
    (Q.eq (Q.div (qi 5) (qi 5)) Q.one) ∧
    ((List.range 10).all (fun k => decide (Q.le (Q.add Q.one (Q.mul (qi ((k : Nat) : Int)) (Q.inv 1))) (qsum ((List.range (2 ^ k)).map fun n => Q.recip (qi ((n + 1 : Nat) : Int)))))) = true) ∧
    (∀ c S r : Q, Q.eq (Q.sub (Q.mul (c) (Q.add (S) (r))) (Q.mul (c) (S))) (Q.mul (c) (r))) ∧
    (∀ a j d : Q, Q.eq (Q.neg (Q.add (a) (Q.mul (j) (d)))) (Q.add (Q.neg (a)) (Q.mul (j) (Q.neg (d))))) ∧
    (∀ F : Nat → Nat, (∀ a b, a < b → F a < F b) → ∀ L K B, F L ≤ B → B < F K → L < K) ∧
    (∀ c N Ni t ti : Q, Q.eq (Q.mul (t) (Q.mul (c) (Q.mul (Ni) (ti)))) (Q.add (Q.mul (c) (Ni)) (Q.mul (Q.sub (Q.mul (t) (ti)) (Q.one)) (Q.mul (c) (Ni))))) ∧
    ((List.range 30).all (fun K => (List.range K).all fun t => ((Nat.repeat (fun p : Nat × Nat => (p.1 + 1, p.2 * (p.1 + 1))) (K + 1) (0, 1)).2 + (t + 2)) % (t + 2) == 0 && decide (1 < (Nat.repeat (fun p : Nat × Nat => (p.1 + 1, p.2 * (p.1 + 1))) (K + 1) (0, 1)).2 / (t + 2) + 1)) = true) ∧
    ((List.range 1000).all (fun m => (decide (m + 1 = 1) && !((fun n : Nat => decide (2 ≤ n) && (List.range 32).all fun d => decide (d < 2) || decide (n < d * d) || n % d != 0) (m + 1))) || ((fun n : Nat => decide (2 ≤ n) && (List.range 32).all fun d => decide (d < 2) || decide (n < d * d) || n % d != 0) (m + 1)) || (decide (2 ≤ m + 1) && !((fun n : Nat => decide (2 ≤ n) && (List.range 32).all fun d => decide (d < 2) || decide (n < d * d) || n % d != 0) (m + 1)))) = true ∧ ((List.range 10).filter fun m => decide (2 ≤ m + 1) && !((fun n : Nat => decide (2 ≤ n) && (List.range 32).all fun d => decide (d < 2) || decide (n < d * d) || n % d != 0) (m + 1))).map (· + 1) = [4, 6, 8, 9, 10] ∧ ((List.range 10).filter fun m => (fun n : Nat => decide (2 ≤ n) && (List.range 32).all fun d => decide (d < 2) || decide (n < d * d) || n % d != 0) (m + 1)).length = 4 ∧ 10 - 4 - 1 = 5) ∧
    ([2, 3, 5, 7, 11, 13, 17, 19].all (fun p => (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 + 1) % p == 1) = true) ∧
    (∀ L b : Q, Q.eq (Q.mul (Q.neg (Q.mul (qi 2) (L))) (Q.mul (Q.zero) (b))) (Q.zero)) ∧
    (∀ b ri ri4 : Q, Q.eq (Q.mul (Q.neg (Q.mul (qi 4) (Q.mul (b) (ri4)))) (ri)) (Q.mul (Q.neg (qi 4)) (Q.mul (Q.mul (b) (ri4)) (ri)))) ∧
    (Q.eq (Q.mul (Q.inv 1) (Q.mul (qf 626 5) (qf 626 5))) (Q.mul (Q.mul (qf 313 5) (qf 313 5)) (qi 2)) ∧ Q.eq (Q.div (qi 12520) (qi 100)) (qf 626 5) ∧ Q.eq (Q.div (Q.mul (qf 626 5) (qf 626 5)) (Q.mul (qi 2) (Q.mul (qf 12311 50) (qf 12311 50)))) (qf 19593800 151560721) ∧ Q.eq (Q.div (qi 24622) (qi 100)) (qf 12311 50)) ∧
    (Q.eq (Q.div (qf 23129 100000) (Q.sub Q.one (qf 23129 100000))) (qf 23129 76871) ∧ Q.eq (Q.sub Q.one (qf 23129 100000)) (qf 76871 100000)) ∧
    (Q.eq (qf 803692 911876) (qf 200923 227969) ∧ Q.lt (qf 76871 100000) (Q.mul (qf 200923 227969) (qf 200923 227969)) ∧ Q.lt Q.zero (Q.sub (qf 200923 227969) (qf 13 2500)) ∧ Q.lt (Q.mul (Q.sub (qf 200923 227969) (qf 13 2500)) (Q.sub (qf 200923 227969) (qf 13 2500))) (qf 76871 100000) ∧ Q.eq (Q.mul (qf 200923 227969) (qf 200923 227969)) (qf 40370051929 51969864961)) ∧
    (Q.eq (Q.div (Q.sub Q.one (qf 14 89)) (qf 14 89)) (qf 75 14) ∧ Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89) ∧ Q.eq (Q.div (qf 75 89) (qf 14 89)) (qf 75 14)) ∧
    (((1 : Int) - 0 + 1 - 0 + 1 = 3) ∧ (Q.eq (Q.sub (qi 3) (qf 29963 10000)) (qf 37 10000) ∧ Q.le (qf 37 10000) (qf 74 10000) ∧ 37 * 2 = 74)) ∧
    (Q.eq (Q.sub (qi 11) (Q.mul (qf 2 3) (qi 6))) (qi 7) ∧ Q.eq (Q.sub (qi 11) (Q.mul (qf 2 3) (qi 5))) (qf 23 3)) ∧
    (Q.eq (Q.div (Q.sub Q.one (qf 9984 10000)) (qf 7 10000)) (qf 16 7)) ∧
    (1 + 3 + 4 + 2 = 10) ∧
    (Q.eq (Q.mul (Q.inv 1) (Q.mul (qf 626 5) (qf 626 5))) (Q.mul (Q.mul (qf 313 5) (qf 313 5)) (qi 2)) ∧ Q.eq (Q.div (qi 12520) (qi 100)) (qf 626 5) ∧ Q.eq (Q.div (Q.mul (qf 626 5) (qf 626 5)) (Q.mul (qi 2) (Q.mul (qf 12311 50) (qf 12311 50)))) (qf 19593800 151560721) ∧ Q.eq (Q.div (qi 24622) (qi 100)) (qf 12311 50)) ∧
    ((Q.eq (Q.div (qf 23129 100000) (Q.sub Q.one (qf 23129 100000))) (qf 23129 76871) ∧ Q.eq (Q.sub Q.one (qf 23129 100000)) (qf 76871 100000)) ∧ (Q.eq (qf 803692 911876) (qf 200923 227969) ∧ Q.lt (qf 76871 100000) (Q.mul (qf 200923 227969) (qf 200923 227969)) ∧ Q.lt Q.zero (Q.sub (qf 200923 227969) (qf 13 2500)) ∧ Q.lt (Q.mul (Q.sub (qf 200923 227969) (qf 13 2500)) (Q.sub (qf 200923 227969) (qf 13 2500))) (qf 76871 100000) ∧ Q.eq (Q.mul (qf 200923 227969) (qf 200923 227969)) (qf 40370051929 51969864961))) ∧
    (Q.eq (Q.div (qf 120 1000) (qf 224 10000)) (qf 75 14) ∧ Q.eq (Q.recip (Q.add Q.one (qf 75 14))) (qf 14 89) ∧ Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89)) ∧
    (Q.eq (qf 37 74) (Q.inv 1)) ∧
    (∀ nf : Q, Q.eq (Q.sub (Q.mul (qf 11 3) (qi 3)) (Q.mul (Q.mul (qf 4 3) (Q.inv 1)) (nf))) (Q.sub (qi 11) (Q.mul (qf 2 3) (nf)))) ∧
    (Q.le (Q.mul (qf 300 10000000) (qf 300 10000000)) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qf 22501 100000) (qf 22501 100000)) (Q.mul (qf 4183 100000) (qf 4183 100000))) (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.mul (Q.mul (Q.sub Q.one (Q.mul (qf 22501 100000) (qf 22501 100000))) (Q.sub Q.one (Q.mul (qf 4183 100000) (qf 4183 100000)))) (Q.mul (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000)))))) (Q.mul (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.sub (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 5040) (Q.mul (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (qf 1147 1000))) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))) (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.sub (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 5040) (Q.mul (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (qf 1147 1000))) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))))) ∧ Q.le (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qf 22501 100000) (qf 22501 100000)) (Q.mul (qf 4183 100000) (qf 4183 100000))) (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.mul (Q.mul (Q.sub Q.one (Q.mul (qf 22501 100000) (qf 22501 100000))) (Q.sub Q.one (Q.mul (qf 4183 100000) (qf 4183 100000)))) (Q.mul (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000))) (Q.sub Q.one (Q.mul (qf 3732 1000000) (qf 3732 1000000)))))) (Q.mul (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000)))))) (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000)))))))) (Q.mul (qf 325 10000000) (qf 325 10000000)) ∧ Q.le (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.sub (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 5040) (Q.mul (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (qf 1147 1000))) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))) (Q.add (Q.sub (qf 1147 1000) (Q.mul (qf 1 6) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))) (Q.mul (qf 1 120) (Q.mul (Q.mul (qf 1147 1000) (qf 1147 1000)) (Q.mul (qf 1147 1000) (Q.mul (qf 1147 1000) (qf 1147 1000))))))) ∧
    (Q.eq (Q.div (Q.sub Q.one (qf 9984 10000)) (qf 7 10000)) (qf 16 7)) ∧
    (1 + 3 + 4 + 2 = 10) ∧
    (∀ (claim : Nat → Prop) (ξ : Nat → Nat), (∀ i, ξ i = 0 ↔ claim i) → (∀ i, i < 7 → ξ i = 0) → ∀ i, i < 7 → claim i) ∧
    (∀ X : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (X) (X)) (X)) (X)) (X)) (Q.mul (qi 5) (X))) ∧
    (∀ (K : Nat → Nat) (c0 : Nat), (∀ n, n ≤ K n + c0) → ∀ B, ∃ n, B < K n) ∧
    ((Q.eq (qf 37 74) (Q.inv 1)) ∧ (Q.eq (Q.div (qf 120 1000) (qf 224 10000)) (qf 75 14) ∧ Q.eq (Q.recip (Q.add Q.one (qf 75 14))) (qf 14 89) ∧ Q.eq (Q.sub Q.one (qf 14 89)) (qf 75 89))) ∧
    (746 * 2 ^ 20 = 782237696) ∧
    (256 * 2 ^ 20 = 268435456) ∧
    (23 + 9 + 1 + 1 = 34) ∧
    ((19 * 3600 + 14 * 60 + 7) - (17 * 3600 + 39 * 60 + 49) = 94 * 60 + 18) ∧
    ((∀ B I M P A H E C : Prop, B ∧ I ∧ M ∧ P ∧ A ∧ H ∧ E ∧ C → B ∧ I ∧ M ∧ P ∧ A ∧ H ∧ E ∧ C) ∧ [1, 2, 3, 4, 5, 6, 7, 8].length = 8) ∧
    (∀ (α β : Type) (a c : α) (b d : β), (a, b) = (c, d) ↔ a = c ∧ b = d) ∧
    (pos49.length = 49 ∧ pos49.all (fun p => decide (p.1 < 7) && decide (p.2 < 7)) = true) ∧
    ((graphOf turn).all (fun e => pos49.contains e) = true ∧ (symRel (deg1 3)).all (fun e => pos49.contains e) = true) ∧
    ((∀ (α β : Type) (f : α → β) (a : α), (∃ b, b = f a) ∧ ∀ b b', b = f a → b' = f a → b = b') ∧ (functional (graphOf turn) = true ∧ functional (symRel (deg1 3)) = false ∧ functional ((List.range 7).map fun i => (i, (loc i).x.den)) = true)) ∧
    (∀ (α β γ : Type) (f : α → β) (g : β → γ) (a : α) (c : γ), (∃ b, b = f a ∧ c = g b) ↔ c = g (f a)) ∧
    ((List.range 7).map (fun k => idxOf (rep k pA)) = [1, 2, 3, 1, 2, 3, 1]) ∧
    ((List.range 5).all (fun v => (deg1 ([0, 1, 3, 4, 9, 12].getD v 0)).all fun e => pos49.contains e) = true) ∧
    (functional (graphOf turn) = true ∧ functional (symRel (deg1 3)) = false ∧ functional ((List.range 7).map fun i => (i, (loc i).x.den)) = true) ∧
    ((∀ p0 p1 p2 k00 k01 k02 k10 k11 k12 k20 k21 k22 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.mul (p0) (k00)) (Q.mul (p1) (k10))) (Q.mul (p2) (k20))) (Q.add (Q.add (Q.mul (p0) (k01)) (Q.mul (p1) (k11))) (Q.mul (p2) (k21)))) (Q.add (Q.add (Q.mul (p0) (k02)) (Q.mul (p1) (k12))) (Q.mul (p2) (k22)))) (Q.add (Q.add (Q.mul (p0) (Q.add (Q.add (k00) (k01)) (k02))) (Q.mul (p1) (Q.add (Q.add (k10) (k11)) (k12)))) (Q.mul (p2) (Q.add (Q.add (k20) (k21)) (k22))))) ∧ (List.range 7).all (fun i => decide (Q.eq (qsum ((List.range 7).map fun j => kern i j)) Q.one)) = true) ∧
    ((List.range 12).all (fun p => (Nat.repeat (fun L : List (List Nat) => L.flatMap fun w => [0 :: w, 1 :: w]) p [[]]).length == 2 ^ p) = true) ∧
    ((∀ (F : Type) (R : List F → F → Prop) (X : F → Prop) (φ : F), X φ → Cn R X φ) ∧ (∀ (F : Type) (R : List F → F → Prop) (X : F → Prop) (φ : F), Cn R (Cn R X) φ ↔ Cn R X φ) ∧ (∀ (F : Type) (R : List F → F → Prop) (E U : F → Prop), (∀ u, U u → Cn R E u) → (∀ e, E e → Cn R U e) → ∀ φ, Cn R E φ ↔ Cn R U φ)) ∧
    ([(false, false), (false, true), (true, false), (true, true)].any (fun a => a.1 || a.2) = true ∧ [(false, false), (false, true), (true, false), (true, true)].any (fun a => a.1 && !a.1) = false) ∧
    ((∀ A : Prop, ¬ (A ∧ ¬ A)) ∧ [true, false].all (fun a => !(a && !a)) = true) ∧
    ([(false, false), (false, true), (true, false), (true, true)].all (fun a => !(a.1 && (!a.1 || a.2)) || a.2) = true ∧ [(false, false), (false, true), (true, false), (true, true)].any (fun a => (a.1 || a.2) && !a.2) = true) ∧
    (∀ (F : Type) (R : List F → F → Prop) (X : F → Prop) (φ : F), X φ → Cn R X φ) ∧
    (∀ (F : Type) (R : List F → F → Prop) (P Q : F), Cn R (fun x => x = P) Q → Cn R (fun x => x = Q) P → ∀ φ, Cn R (fun x => x = P) φ ↔ Cn R (fun x => x = Q) φ) ∧
    ((List.range 5).all (fun m => ((List.range ((m + 1) ^ (m + 1))).filter fun c => (List.range (m + 1)).all fun i => (List.range (m + 1)).all fun j => i == j || c / ((m + 1) ^ i) % (m + 1) != c / ((m + 1) ^ j) % (m + 1)).length == [1, 2, 6, 24, 120].getD m 0) = true) ∧
    (∀ t s : Q, Q.eq (Q.sub (Q.mul (Q.add (Q.one) (Q.mul (t) (t))) (Q.add (Q.one) (Q.mul (s) (s)))) (Q.add (Q.mul (Q.sub (Q.one) (Q.mul (t) (t))) (Q.sub (Q.one) (Q.mul (s) (s)))) (Q.mul (qi 4) (Q.mul (t) (s))))) (Q.mul (qi 2) (Q.mul (Q.sub (t) (s)) (Q.sub (t) (s))))) ∧
    (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) 0) (pscl (qi 6) pA) ∧ (List.range 5).all (fun n => decide (Pt.eq ((fun n : Nat => (List.range 6).foldl (fun a k => (⟨Q.add a.x (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).x, Q.add a.y (Nat.repeat (fun p : Pt => (⟨Q.neg (turn (turn p)).x, Q.neg (turn (turn p)).y⟩ : Pt)) (n * k) pA).y⟩ : Pt)) (⟨Q.zero, Q.zero⟩ : Pt)) (n + 1)) (⟨Q.zero, Q.zero⟩ : Pt))) = true ∧ (∀ p : Pt, Pt.eq ⟨Q.add (Q.add p.x (turn p).x) (turn (turn p)).x, Q.add (Q.add p.y (turn p).y) (turn (turn p)).y⟩ (⟨Q.zero, Q.zero⟩ : Pt))) ∧
    (((List.range 128).all (fun a => (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) (127 - a) == 7 - (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a) = true ∧ Q.eq (Q.div (Q.sub (qi 7) (qi 1)) (qi 1)) (Q.div (Q.sub Q.one (qf 1 7)) (qf 1 7))) ∧ ((List.range 128).all (fun a => (List.range 128).all fun b => !((fun (a b : Nat) => (List.range 7).all fun i => a / (2 ^ i) % 2 ≤ b / (2 ^ i) % 2) a b) || decide ((fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a ≤ (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) b)) = true ∧ (List.range 128).all (fun a => (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) a + (fun m : Nat => (List.range 7).foldl (fun s i => s + m / (2 ^ i) % 2) 0) (127 - a) == 7) = true)) ∧
    (∀ z : List Q, Q.eq (Q.add (Q.sub (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 12 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 15 Q.zero))) (Q.sub (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 16 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 14 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 17 Q.zero)))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 14 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 17 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 16 Q.zero)))))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 16 Q.zero))) (Q.sub (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 12 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 15 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 14 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 17 Q.zero)))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 14 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 17 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 12 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 15 Q.zero))))))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 0 Q.zero) (z.getD 11 Q.zero)) (Q.mul (z.getD 1 Q.zero) (z.getD 14 Q.zero))) (Q.mul (z.getD 2 Q.zero) (z.getD 17 Q.zero))) (Q.sub (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 12 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 15 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 16 Q.zero)))) (Q.mul (Q.add (Q.add (Q.mul (z.getD 3 Q.zero) (z.getD 10 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 13 Q.zero))) (Q.mul (z.getD 5 Q.zero) (z.getD 16 Q.zero))) (Q.add (Q.add (Q.mul (z.getD 6 Q.zero) (z.getD 9 Q.zero)) (Q.mul (z.getD 7 Q.zero) (z.getD 12 Q.zero))) (Q.mul (z.getD 8 Q.zero) (z.getD 15 Q.zero))))))) (Q.mul (Q.add (Q.sub (Q.mul (z.getD 0 Q.zero) (Q.sub (Q.mul (z.getD 4 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 7 Q.zero)))) (Q.mul (z.getD 1 Q.zero) (Q.sub (Q.mul (z.getD 3 Q.zero) (z.getD 8 Q.zero)) (Q.mul (z.getD 5 Q.zero) (z.getD 6 Q.zero))))) (Q.mul (z.getD 2 Q.zero) (Q.sub (Q.mul (z.getD 3 Q.zero) (z.getD 7 Q.zero)) (Q.mul (z.getD 4 Q.zero) (z.getD 6 Q.zero))))) (Q.add (Q.sub (Q.mul (z.getD 9 Q.zero) (Q.sub (Q.mul (z.getD 13 Q.zero) (z.getD 17 Q.zero)) (Q.mul (z.getD 14 Q.zero) (z.getD 16 Q.zero)))) (Q.mul (z.getD 10 Q.zero) (Q.sub (Q.mul (z.getD 12 Q.zero) (z.getD 17 Q.zero)) (Q.mul (z.getD 14 Q.zero) (z.getD 15 Q.zero))))) (Q.mul (z.getD 11 Q.zero) (Q.sub (Q.mul (z.getD 12 Q.zero) (z.getD 16 Q.zero)) (Q.mul (z.getD 13 Q.zero) (z.getD 15 Q.zero))))))) ∧
    ((3 - 1) + (2 - 1) + 1 = 4) ∧
    (4 + 4 = 8 ∧ (∀ g0 g1 g2 f0 f1 f2 x0 x1 y0 y1 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (Q.mul (x0) (x0))) (Q.mul (g1) (Q.mul (x0) (x1)))) (Q.mul (Q.zero) (Q.mul (x0) (y0)))) (Q.mul (Q.zero) (Q.mul (x0) (y1)))) (Q.mul (g1) (Q.mul (x1) (x0)))) (Q.mul (g2) (Q.mul (x1) (x1)))) (Q.mul (Q.zero) (Q.mul (x1) (y0)))) (Q.mul (Q.zero) (Q.mul (x1) (y1)))) (Q.mul (Q.zero) (Q.mul (y0) (x0)))) (Q.mul (Q.zero) (Q.mul (y0) (x1)))) (Q.mul (f0) (Q.mul (y0) (y0)))) (Q.mul (f1) (Q.mul (y0) (y1)))) (Q.mul (Q.zero) (Q.mul (y1) (x0)))) (Q.mul (Q.zero) (Q.mul (y1) (x1)))) (Q.mul (f1) (Q.mul (y1) (y0)))) (Q.mul (f2) (Q.mul (y1) (y1)))) (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (Q.mul (x0) (x0))) (Q.mul (g1) (Q.mul (x0) (x1)))) (Q.mul (g1) (Q.mul (x1) (x0)))) (Q.mul (g2) (Q.mul (x1) (x1)))) (Q.add (Q.add (Q.add (Q.mul (f0) (Q.mul (y0) (y0))) (Q.mul (f1) (Q.mul (y0) (y1)))) (Q.mul (f1) (Q.mul (y1) (y0)))) (Q.mul (f2) (Q.mul (y1) (y1))))))) ∧
    (∀ g0 g1 g2 f0 f1 f2 u0 u1 w0 w1 : Q, Q.eq (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.add (Q.mul (g0) (Q.mul (u0) (Q.zero))) (Q.mul (g1) (Q.mul (u0) (Q.zero)))) (Q.mul (Q.zero) (Q.mul (u0) (w0)))) (Q.mul (Q.zero) (Q.mul (u0) (w1)))) (Q.mul (g1) (Q.mul (u1) (Q.zero)))) (Q.mul (g2) (Q.mul (u1) (Q.zero)))) (Q.mul (Q.zero) (Q.mul (u1) (w0)))) (Q.mul (Q.zero) (Q.mul (u1) (w1)))) (Q.mul (Q.zero) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (Q.zero) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (f0) (Q.mul (Q.zero) (w0)))) (Q.mul (f1) (Q.mul (Q.zero) (w1)))) (Q.mul (Q.zero) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (Q.zero) (Q.mul (Q.zero) (Q.zero)))) (Q.mul (f1) (Q.mul (Q.zero) (w0)))) (Q.mul (f2) (Q.mul (Q.zero) (w1)))) (Q.zero)) ∧
    ((∀ a0 a1 a2 a3 a4 a5 a6 a7 : Q, Q.eq (Q.mul (qf 1 4) (Q.add (Q.add (Q.add (Q.mul (Q.one) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.one) (a4)) (Q.mul (Q.zero) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.one) (a4)) (Q.mul (Q.zero) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.one) (a5)) (Q.mul (Q.zero) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.one) (a5)) (Q.mul (Q.zero) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.one) (a6)) (Q.mul (Q.zero) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.one) (a6)) (Q.mul (Q.zero) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.one) (a7)) (Q.mul (Q.zero) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.one) (a7)) (Q.mul (Q.zero) (a6)))))))) (Q.mul (Q.zero) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.one) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.one) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.one) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.one) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.one) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.one) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.one) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.one) (a6))))))))) (Q.mul (Q.neg (Q.one)) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.neg (Q.one)) (a4)) (Q.mul (Q.zero) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.neg (Q.one)) (a4)) (Q.mul (Q.zero) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.neg (Q.one)) (a5)) (Q.mul (Q.zero) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.neg (Q.one)) (a5)) (Q.mul (Q.zero) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.neg (Q.one)) (a6)) (Q.mul (Q.zero) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.neg (Q.one)) (a6)) (Q.mul (Q.zero) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.neg (Q.one)) (a7)) (Q.mul (Q.zero) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.neg (Q.one)) (a7)) (Q.mul (Q.zero) (a6))))))))) (Q.mul (Q.zero) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.neg (Q.one)) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.neg (Q.one)) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.neg (Q.one)) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.neg (Q.one)) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.neg (Q.one)) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.neg (Q.one)) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.neg (Q.one)) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.neg (Q.one)) (a6)))))))))) (Q.add (Q.sub (Q.mul (a0) (a4)) (Q.mul (Q.neg (a1)) (a5))) (Q.sub (Q.mul (a2) (a6)) (Q.mul (Q.neg (a3)) (a7))))) ∧ (∀ a0 a1 a2 a3 a4 a5 a6 a7 : Q, Q.eq (Q.mul (qf 1 4) (Q.add (Q.add (Q.add (Q.mul (Q.neg (Q.zero)) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.one) (a4)) (Q.mul (Q.zero) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.one) (a4)) (Q.mul (Q.zero) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.one) (a5)) (Q.mul (Q.zero) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.one) (a5)) (Q.mul (Q.zero) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.one) (a6)) (Q.mul (Q.zero) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.one) (a6)) (Q.mul (Q.zero) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.one) (a7)) (Q.mul (Q.zero) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.one) (a7)) (Q.mul (Q.zero) (a6)))))))) (Q.mul (Q.neg (Q.one)) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.one) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.one) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.one) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.one) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.one) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.one) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.one) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.one) (a6))))))))) (Q.mul (Q.neg (Q.zero)) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.neg (Q.one)) (a4)) (Q.mul (Q.zero) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.neg (Q.one)) (a4)) (Q.mul (Q.zero) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.neg (Q.one)) (a5)) (Q.mul (Q.zero) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.neg (Q.one)) (a5)) (Q.mul (Q.zero) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.neg (Q.one)) (a6)) (Q.mul (Q.zero) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.neg (Q.one)) (a6)) (Q.mul (Q.zero) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.neg (Q.one)) (a7)) (Q.mul (Q.zero) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.neg (Q.one)) (a7)) (Q.mul (Q.zero) (a6))))))))) (Q.mul (Q.neg (Q.neg (Q.one))) (Q.add (Q.sub (Q.mul (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.neg (Q.one)) (a5)))) (Q.add (a0) (Q.sub (Q.mul (Q.zero) (a4)) (Q.mul (Q.neg (Q.one)) (a5))))) (Q.mul (Q.neg (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.neg (Q.one)) (a4))))) (Q.add (a1) (Q.add (Q.mul (Q.zero) (a5)) (Q.mul (Q.neg (Q.one)) (a4)))))) (Q.sub (Q.mul (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.neg (Q.one)) (a7)))) (Q.add (a2) (Q.sub (Q.mul (Q.zero) (a6)) (Q.mul (Q.neg (Q.one)) (a7))))) (Q.mul (Q.neg (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.neg (Q.one)) (a6))))) (Q.add (a3) (Q.add (Q.mul (Q.zero) (a7)) (Q.mul (Q.neg (Q.one)) (a6)))))))))) (Q.add (Q.add (Q.mul (a0) (a5)) (Q.mul (Q.neg (a1)) (a4))) (Q.add (Q.mul (a2) (a7)) (Q.mul (Q.neg (a3)) (a6)))))) ∧
    ((List.range 4).all (fun d => (fun l : List Nat => (1 : Int) - 2 * ((((fun l : List Nat => ((List.range 4).flatMap fun i => (List.range 4).filter fun j => decide (i < j) && decide (l.getD j 0 < l.getD i 0)).length) l) % 2 : Nat) : Int)) ([d] ++ (fun d : Nat => (List.range 4).filter fun x => x != d) d) * (fun l : List Nat => (1 : Int) - 2 * ((((fun l : List Nat => ((List.range 4).flatMap fun i => (List.range 4).filter fun j => decide (i < j) && decide (l.getD j 0 < l.getD i 0)).length) l) % 2 : Nat) : Int)) ((fun d : Nat => (List.range 4).filter fun x => x != d) d ++ [d]) == -1) = true ∧ (List.range 4).all (fun d => (fun l : List Nat => (1 : Int) - 2 * ((((fun l : List Nat => ((List.range 4).flatMap fun i => (List.range 4).filter fun j => decide (i < j) && decide (l.getD j 0 < l.getD i 0)).length) l) % 2 : Nat) : Int)) ([d] ++ (fun d : Nat => (List.range 4).filter fun x => x != d) d) * (fun l : List Nat => (1 : Int) - 2 * ((((fun l : List Nat => ((List.range 4).flatMap fun i => (List.range 4).filter fun j => decide (i < j) && decide (l.getD j 0 < l.getD i 0)).length) l) % 2 : Nat) : Int)) ([d] ++ (fun d : Nat => (List.range 4).filter fun x => x != d) d) == 1) = true) ∧
    ((∀ d00 d01 d02 d11 d12 d22 b0 b1 b2 g0 g1 g2 l c : Q, Q.eq (Q.add (Q.mul (c) (Q.add (Q.add (Q.sub (Q.mul (b0) (Q.add (Q.add (Q.mul (d00) (b0)) (Q.mul (d01) (b1))) (Q.mul (d02) (b2)))) (Q.mul (Q.neg (Q.mul (l) (g0))) (Q.add (Q.add (Q.mul (d00) (Q.neg (Q.mul (l) (g0)))) (Q.mul (d01) (Q.neg (Q.mul (l) (g1))))) (Q.mul (d02) (Q.neg (Q.mul (l) (g2))))))) (Q.sub (Q.mul (b1) (Q.add (Q.add (Q.mul (d01) (b0)) (Q.mul (d11) (b1))) (Q.mul (d12) (b2)))) (Q.mul (Q.neg (Q.mul (l) (g1))) (Q.add (Q.add (Q.mul (d01) (Q.neg (Q.mul (l) (g0)))) (Q.mul (d11) (Q.neg (Q.mul (l) (g1))))) (Q.mul (d12) (Q.neg (Q.mul (l) (g2)))))))) (Q.sub (Q.mul (b2) (Q.add (Q.add (Q.mul (d02) (b0)) (Q.mul (d12) (b1))) (Q.mul (d22) (b2)))) (Q.mul (Q.neg (Q.mul (l) (g2))) (Q.add (Q.add (Q.mul (d02) (Q.neg (Q.mul (l) (g0)))) (Q.mul (d12) (Q.neg (Q.mul (l) (g1))))) (Q.mul (d22) (Q.neg (Q.mul (l) (g2))))))))) (Q.sub (Q.mul (Q.zero) (Q.add (Q.add (Q.sub (Q.mul (b0) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d00) (g0)) (Q.mul (d01) (g1))) (Q.mul (d02) (g2))))) (Q.mul (Q.neg (Q.mul (l) (g0))) (Q.zero))) (Q.sub (Q.mul (b1) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d01) (g0)) (Q.mul (d11) (g1))) (Q.mul (d12) (g2))))) (Q.mul (Q.neg (Q.mul (l) (g1))) (Q.zero)))) (Q.sub (Q.mul (b2) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d02) (g0)) (Q.mul (d12) (g1))) (Q.mul (d22) (g2))))) (Q.mul (Q.neg (Q.mul (l) (g2))) (Q.zero))))) (Q.mul (l) (Q.add (Q.add (Q.add (Q.mul (b0) (Q.zero)) (Q.mul (Q.neg (Q.mul (l) (g0))) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d00) (g0)) (Q.mul (d01) (g1))) (Q.mul (d02) (g2)))))) (Q.add (Q.mul (b1) (Q.zero)) (Q.mul (Q.neg (Q.mul (l) (g1))) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d01) (g0)) (Q.mul (d11) (g1))) (Q.mul (d12) (g2))))))) (Q.add (Q.mul (b2) (Q.zero)) (Q.mul (Q.neg (Q.mul (l) (g2))) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d02) (g0)) (Q.mul (d12) (g1))) (Q.mul (d22) (g2)))))))))) (Q.add (Q.mul (c) (Q.add (Q.add (Q.mul (b0) (Q.add (Q.add (Q.mul (d00) (b0)) (Q.mul (d01) (b1))) (Q.mul (d02) (b2)))) (Q.mul (b1) (Q.add (Q.add (Q.mul (d01) (b0)) (Q.mul (d11) (b1))) (Q.mul (d12) (b2))))) (Q.mul (b2) (Q.add (Q.add (Q.mul (d02) (b0)) (Q.mul (d12) (b1))) (Q.mul (d22) (b2)))))) (Q.mul (Q.mul (c) (Q.mul (l) (l))) (Q.add (Q.add (Q.mul (g0) (Q.add (Q.add (Q.mul (d00) (g0)) (Q.mul (d01) (g1))) (Q.mul (d02) (g2)))) (Q.mul (g1) (Q.add (Q.add (Q.mul (d01) (g0)) (Q.mul (d11) (g1))) (Q.mul (d12) (g2))))) (Q.mul (g2) (Q.add (Q.add (Q.mul (d02) (g0)) (Q.mul (d12) (g1))) (Q.mul (d22) (g2)))))))) ∧ (∀ d00 d01 d02 d11 d12 d22 b0 b1 b2 g0 g1 g2 l c : Q, Q.eq (Q.add (Q.mul (c) (Q.add (Q.add (Q.add (Q.mul (b0) (Q.add (Q.add (Q.mul (d00) (Q.neg (Q.mul (l) (g0)))) (Q.mul (d01) (Q.neg (Q.mul (l) (g1))))) (Q.mul (d02) (Q.neg (Q.mul (l) (g2)))))) (Q.mul (Q.neg (Q.mul (l) (g0))) (Q.add (Q.add (Q.mul (d00) (b0)) (Q.mul (d01) (b1))) (Q.mul (d02) (b2))))) (Q.add (Q.mul (b1) (Q.add (Q.add (Q.mul (d01) (Q.neg (Q.mul (l) (g0)))) (Q.mul (d11) (Q.neg (Q.mul (l) (g1))))) (Q.mul (d12) (Q.neg (Q.mul (l) (g2)))))) (Q.mul (Q.neg (Q.mul (l) (g1))) (Q.add (Q.add (Q.mul (d01) (b0)) (Q.mul (d11) (b1))) (Q.mul (d12) (b2)))))) (Q.add (Q.mul (b2) (Q.add (Q.add (Q.mul (d02) (Q.neg (Q.mul (l) (g0)))) (Q.mul (d12) (Q.neg (Q.mul (l) (g1))))) (Q.mul (d22) (Q.neg (Q.mul (l) (g2)))))) (Q.mul (Q.neg (Q.mul (l) (g2))) (Q.add (Q.add (Q.mul (d02) (b0)) (Q.mul (d12) (b1))) (Q.mul (d22) (b2))))))) (Q.add (Q.mul (Q.zero) (Q.add (Q.add (Q.add (Q.mul (b0) (Q.zero)) (Q.mul (Q.neg (Q.mul (l) (g0))) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d00) (g0)) (Q.mul (d01) (g1))) (Q.mul (d02) (g2)))))) (Q.add (Q.mul (b1) (Q.zero)) (Q.mul (Q.neg (Q.mul (l) (g1))) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d01) (g0)) (Q.mul (d11) (g1))) (Q.mul (d12) (g2))))))) (Q.add (Q.mul (b2) (Q.zero)) (Q.mul (Q.neg (Q.mul (l) (g2))) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d02) (g0)) (Q.mul (d12) (g1))) (Q.mul (d22) (g2)))))))) (Q.mul (l) (Q.add (Q.add (Q.sub (Q.mul (b0) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d00) (g0)) (Q.mul (d01) (g1))) (Q.mul (d02) (g2))))) (Q.mul (Q.neg (Q.mul (l) (g0))) (Q.zero))) (Q.sub (Q.mul (b1) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d01) (g0)) (Q.mul (d11) (g1))) (Q.mul (d12) (g2))))) (Q.mul (Q.neg (Q.mul (l) (g1))) (Q.zero)))) (Q.sub (Q.mul (b2) (Q.mul (Q.mul (qi 2) (c)) (Q.add (Q.add (Q.mul (d02) (g0)) (Q.mul (d12) (g1))) (Q.mul (d22) (g2))))) (Q.mul (Q.neg (Q.mul (l) (g2))) (Q.zero))))))) (Q.zero))) ∧
    ((∀ a0 a1 a2 a3 p0 p1 p2 p3 q : Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (Q.sub (a0) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p0)) (q))) (Q.sub (a0) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p0)) (q)))) (Q.mul (Q.sub (a1) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p1)) (q))) (Q.sub (a1) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p1)) (q))))) (Q.mul (Q.sub (a2) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p2)) (q))) (Q.sub (a2) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p2)) (q))))) (Q.mul (Q.sub (a3) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p3)) (q))) (Q.sub (a3) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (p3)) (q))))) (Q.add (Q.sub (Q.add (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.mul (a3) (a3))) (Q.mul (Q.mul (qi 2) (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))))) (q))) (Q.mul (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3)))) (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (p0)) (Q.mul (p1) (p1))) (Q.mul (p2) (p2))) (Q.mul (p3) (p3))) (q))) (q)))) ∧ (∀ a0 a1 a2 a3 p0 p1 p2 p3 q : Q, Q.eq (Q.mul (Q.sub (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (p0)) (Q.mul (p1) (p1))) (Q.mul (p2) (p2))) (Q.mul (p3) (p3))) (Q.add (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.mul (a3) (a3)))) (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))))) (q)) (Q.sub (Q.mul (Q.add (Q.add (Q.add (Q.mul (a0) (a0)) (Q.mul (a1) (a1))) (Q.mul (a2) (a2))) (Q.mul (a3) (a3))) (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (p0)) (Q.mul (p1) (p1))) (Q.mul (p2) (p2))) (Q.mul (p3) (p3))) (q))) (Q.mul (Q.mul (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3))) (Q.add (Q.add (Q.add (Q.mul (p0) (a0)) (Q.mul (p1) (a1))) (Q.mul (p2) (a2))) (Q.mul (p3) (a3)))) (q))))) ∧
    ((∀ p a2 a3 gi m2 : Q, Q.eq (Q.mul (gi) (Q.add (Q.sub (Q.mul (Q.mul (p) (p)) (a2)) (Q.mul (Q.zero) (Q.add (Q.add (Q.mul (p) (Q.zero)) (Q.mul (Q.zero) (a2))) (Q.mul (Q.zero) (a3))))) (Q.mul (m2) (a2)))) (Q.mul (gi) (Q.mul (Q.add (Q.mul (p) (p)) (m2)) (a2)))) ∧ (∀ p a2 a3 gi m2 : Q, Q.eq (Q.mul (gi) (Q.add (Q.sub (Q.mul (Q.mul (p) (p)) (a3)) (Q.mul (Q.zero) (Q.add (Q.add (Q.mul (p) (Q.zero)) (Q.mul (Q.zero) (a2))) (Q.mul (Q.zero) (a3))))) (Q.mul (m2) (a3)))) (Q.mul (gi) (Q.mul (Q.add (Q.mul (p) (p)) (m2)) (a3)))) ∧ (∀ g l k gi2 : Q, Q.eq (Q.mul (Q.mul (Q.inv 1) (gi2)) (Q.mul (Q.mul (g) (g)) (Q.mul (Q.mul (l) (l)) (Q.mul (k) (k))))) (Q.mul (Q.mul (Q.inv 1) (Q.mul (Q.mul (l) (l)) (Q.mul (k) (k)))) (Q.mul (gi2) (Q.mul (g) (g)))))) ∧
    ((∀ g gi2 X : Q, Q.eq (Q.mul (Q.mul (Q.inv 1) (gi2)) (Q.mul (Q.mul (g) (g)) (X))) (Q.mul (Q.inv 1) (Q.mul (Q.mul (gi2) (Q.mul (g) (g))) (X)))) ∧ (∀ g l k Y : Q, Q.eq (Q.mul (Q.mul (Q.inv 1) (Q.mul (Q.mul (l) (l)) (Q.mul (k) (k)))) (Q.mul (Q.mul (g) (g)) (Y))) (Q.mul (Q.mul (Q.inv 1) (Q.mul (Q.mul (Q.mul (g) (l)) (k)) (Q.mul (Q.mul (g) (l)) (k)))) (Y)))) ∧
    ((∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.one)) (Q.mul (p) (p))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (p) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (p) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (p) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (p))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.one)) (Q.mul (Q.zero) (Q.zero))) (Q.mul (p) (p))) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (p))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.one)) (Q.mul (Q.zero) (Q.zero))) (Q.mul (p) (p))) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (p))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.zero)) (Q.mul (Q.zero) (Q.zero))) (Q.zero)) ∧ (∀ p : Q, Q.eq (Q.sub (Q.mul (Q.mul (p) (p)) (Q.one)) (Q.mul (Q.zero) (Q.zero))) (Q.mul (p) (p))) ∧ (∀ p m2 w : Q, Q.eq (Q.mul (Q.add (Q.mul (p) (p)) (m2)) (w)) (Q.mul (Q.add (Q.mul (p) (p)) (m2)) (w)))) ∧
    ((∀ x m s : Q, Q.eq (Q.sub (x) (Q.mul (s) (m))) (Q.add (Q.mul (s) (Q.sub (Q.mul (s) (x)) (m))) (Q.mul (x) (Q.sub (Q.one) (Q.mul (s) (s)))))) ∧ (∀ x m s : Q, Q.eq (Q.mul (qi 2) (Q.sub (Q.mul (s) (x)) (m))) (Q.add (Q.sub (Q.sub (Q.mul (x) (x)) (Q.mul (Q.sub (x) (s)) (Q.sub (x) (s)))) (Q.sub (Q.mul (m) (m)) (Q.mul (Q.sub (m) (Q.one)) (Q.sub (m) (Q.one))))) (Q.sub (Q.mul (s) (s)) (Q.one))))) ∧
    (∀ (T0 T1 T2 T3 T4 T5 T6 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop) (R2 : T2 → T3 → Prop) (R3 : T3 → T4 → Prop) (R4 : T4 → T5 → Prop) (R5 : T5 → T6 → Prop), ∃ R : T0 → T6 → Prop, ∀ x z, R x z ↔ ∃ y1 y2 y3 y4 y5, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 z) ∧
    (∀ (T0 T1 T2 T3 T4 T5 T6 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop) (R2 : T2 → T3 → Prop) (R3 : T3 → T4 → Prop) (R4 : T4 → T5 → Prop) (R5 : T5 → T6 → Prop), ∃ R : T0 → T6 → Prop, ∀ x z, R x z ↔ ∃ y1 y2 y3 y4 y5, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 z) ∧
    (∀ (T0 T1 T2 T3 T4 T5 T6 T7 T8 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop) (R2 : T2 → T3 → Prop) (R3 : T3 → T4 → Prop) (R4 : T4 → T5 → Prop) (R5 : T5 → T6 → Prop) (R6 : T6 → T7 → Prop) (R7 : T7 → T8 → Prop), ∃ R : T0 → T8 → Prop, ∀ x z, R x z ↔ ∃ y1 y2 y3 y4 y5 y6 y7, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 y6 ∧ R6 y6 y7 ∧ R7 y7 z) ∧
    (∀ (T0 T1 T2 T3 T4 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop) (R2 : T2 → T3 → Prop) (R3 : T3 → T4 → Prop), ∃ R : T0 → T4 → Prop, ∀ x z, R x z ↔ ∃ y1 y2 y3, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 z) ∧
    (∀ (T0 T1 T2 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop), ∃ R : T0 → T2 → Prop, ∀ x z, R x z ↔ ∃ y1, R0 x y1 ∧ R1 y1 z) ∧
    (∀ (T0 T1 T2 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop), ∃ R : T0 → T2 → Prop, ∀ x z, R x z ↔ ∃ y1, R0 x y1 ∧ R1 y1 z) ∧
    (∀ (T0 T1 T2 T3 T4 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop) (R2 : T2 → T3 → Prop) (R3 : T3 → T4 → Prop), ∃ R : T0 → T4 → Prop, ∀ x z, R x z ↔ ∃ y1 y2 y3, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 z) ∧
    (∀ (α β : Type) (h : α → β) (k : β → α), (∀ a, k (h a) = a) → (∀ b, h (k b) = b) → (∀ a a', h a = h a' → a = a') ∧ (∀ b, ∃ a, h a = b)) ∧
    (∀ (T0 T1 T2 T3 T4 T5 T6 T7 : Type) (R0 : T0 → T1 → Prop) (R1 : T1 → T2 → Prop) (R2 : T2 → T3 → Prop) (R3 : T3 → T4 → Prop) (R4 : T4 → T5 → Prop) (R5 : T5 → T6 → Prop) (R6 : T6 → T7 → Prop) (R7 : T7 → T0 → Prop), ∃ R : T0 → T0 → Prop, ∀ x z, R x z ↔ ∃ y1 y2 y3 y4 y5 y6 y7, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 y6 ∧ R6 y6 y7 ∧ R7 y7 z) ∧
    (∀ (α β : Type) (ρ : α → β) (F : α → α) (G : β → β), (∀ x, ρ (F x) = G (ρ x)) → ∀ x, ρ (F (F (F x))) = G (G (G (ρ x)))) ∧
    ([0, 1, 2, 3].length = 4) ∧
    (4 + 4 = 8) ∧
    ((∀ a0 a1 a2 a3 b0 b1 b2 b3 : Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (a0) (Q.add (Q.sub (Q.mul (a3) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2)))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero)))))) (Q.mul (Q.neg (a1)) (Q.add (Q.sub (Q.mul (a2) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2)))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero))))))) (Q.mul (Q.zero) (Q.add (Q.sub (Q.mul (a2) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero)))) (Q.mul (a3) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.zero) (Q.zero))))))) (Q.mul (Q.neg (Q.zero)) (Q.add (Q.sub (Q.mul (a2) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero)))) (Q.mul (a3) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.zero) (Q.zero))))))) (Q.mul (Q.sub (Q.mul (a0) (a3)) (Q.mul (a1) (a2))) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2))))) ∧ 4 + 4 = 8) ∧
    ((∀ a0 a1 a2 a3 b0 b1 b2 b3 : Q, Q.eq (Q.add (Q.add (Q.add (Q.mul (a0) (Q.add (Q.sub (Q.mul (a3) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2)))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero)))))) (Q.mul (Q.neg (a1)) (Q.add (Q.sub (Q.mul (a2) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2)))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero))))))) (Q.mul (Q.zero) (Q.add (Q.sub (Q.mul (a2) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero)))) (Q.mul (a3) (Q.sub (Q.mul (Q.zero) (b3)) (Q.mul (b1) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.zero) (Q.zero))))))) (Q.mul (Q.neg (Q.zero)) (Q.add (Q.sub (Q.mul (a2) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero)))) (Q.mul (a3) (Q.sub (Q.mul (Q.zero) (b2)) (Q.mul (b0) (Q.zero))))) (Q.mul (Q.zero) (Q.sub (Q.mul (Q.zero) (Q.zero)) (Q.mul (Q.zero) (Q.zero))))))) (Q.mul (Q.sub (Q.mul (a0) (a3)) (Q.mul (a1) (a2))) (Q.sub (Q.mul (b0) (b3)) (Q.mul (b1) (b2))))) ∧ 4 + 4 = 8) ∧
    (geq 4 (gmm 4 [[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]] [[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]]) [[(1,0),(0,0),(0,0),(0,0)],[(0,0),(1,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)]] = true) ∧
    (geq 4 (gplus 4 (gid 4) (gam 4)) (gsc 4 (2, 0) [[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,0),(0,0)],[(0,0),(0,0),(1,0),(0,0)],[(0,0),(0,0),(0,0),(1,0)]]) = true) ∧
    (∀ a b bi : Q, Q.eq (Q.mul (Q.add (a) (b)) (bi)) (Q.add (Q.mul (a) (bi)) (Q.mul (b) (bi)))) ∧
    (Ph.eq (Ph.add (Ph.mul phiInv phiInv) phiInv) (Ph.add (Ph.mul (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one))) (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)))) ∧
    (Ph.eq (Ph.add (Ph.mul (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one))) (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one))) (Ph.add (Ph.mul (phc (qf 1 4)) (Ph.add (Ph.sub (phc (qi 5)) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one))) Ph.one)) (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)))) ∧
    (Ph.eq (Ph.add (Ph.mul (phc (qf 1 4)) (Ph.add (Ph.sub (phc (qi 5)) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one))) Ph.one)) (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one))) (Ph.add (Ph.mul (phc (qf 1 4)) (Ph.sub (phc (qi 6)) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one)))) (Ph.mul (phc (qf 1 4)) (Ph.sub (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 2)))))) ∧
    (Ph.eq (Ph.add (Ph.mul (phc (qf 1 4)) (Ph.sub (phc (qi 6)) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one)))) (Ph.mul (phc (qf 1 4)) (Ph.sub (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 2))))) (Ph.mul (phc (qf 1 4)) (Ph.sub (Ph.add (Ph.sub (phc (qi 6)) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one))) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one))) (phc (qi 2))))) ∧
    (Ph.eq (Ph.mul (phc (qf 1 4)) (Ph.sub (Ph.add (Ph.sub (phc (qi 6)) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one))) (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one))) (phc (qi 2)))) Ph.one) ∧
    (Ph.eq (Ph.mul (Ph.add Ph.one phiInv) phiInv) Ph.one ∧ Ph.eq (Ph.add Ph.one (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one))) (Ph.mul (phc (Q.inv 1)) (Ph.add Ph.one (Ph.sub (Ph.add phi phi) Ph.one)))) ∧
    (Ph.eq (Ph.mul (Ph.add (Ph.sub (Ph.add phi phi) Ph.one) Ph.one) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) (phc (qi 4)) ∧ Ph.eq (Ph.mul (Ph.add Ph.one (Ph.sub (Ph.add phi phi) Ph.one)) phiInv) (phc (qi 2)) ∧ Ph.eq (Ph.mul (phc (Q.inv 1)) (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) phiInv) ∧
    (Ph.eq (Ph.sub Ph.one phiInv) (Ph.mul (phc (Q.inv 1)) (Ph.sub (phc (qi 3)) (Ph.sub (Ph.add phi phi) Ph.one)))) ∧
    (Ph.eq (Ph.sub Ph.one phiInv) (Ph.mul phiInv phiInv) ∧ Ph.eq (Ph.sub (phc (qi 3)) (Ph.sub (Ph.add phi phi) Ph.one)) (Ph.mul phiInv (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) ∧ Ph.eq (Ph.mul (Ph.sub (phc (qi 3)) (Ph.sub (Ph.add phi phi) Ph.one)) (Ph.add (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) (Ph.sub (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 2)))) ∧
    (Ph.eq (Ph.sub Ph.one phiInv) (Ph.mul phiInv phiInv) ∧ Ph.eq (Ph.sub (phc (qi 3)) (Ph.sub (Ph.add phi phi) Ph.one)) (Ph.mul phiInv (Ph.sub (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) ∧ Ph.eq (Ph.mul (Ph.sub (phc (qi 3)) (Ph.sub (Ph.add phi phi) Ph.one)) (Ph.add (Ph.sub (Ph.add phi phi) Ph.one) Ph.one)) (Ph.sub (Ph.mul (phc (qi 2)) (Ph.sub (Ph.add phi phi) Ph.one)) (phc (qi 2)))) ∧
    (2 + 1 = 3) ∧
    (∀ k4 s L : Q, Q.eq (Q.mul (qi 6) (Q.add (Q.mul (Q.mul (qf 1 36) (k4)) (Q.mul (s) (s))) (Q.mul (qf 1 6) (L)))) (Q.add (L) (Q.mul (Q.mul (qf 1 6) (k4)) (Q.mul (s) (s))))) ∧
    (4 < 8 ∧ 8 - 4 = 4) := by
  have N_add_right_cancel : ∀ {a b c : Nat}, a + c = b + c → a = b :=
    @fun a b c => by
      induction c with
      | zero => exact id
      | succ c ih => exact fun h => ih (Nat.succ.inj h)
  have N_add_left_cancel : ∀ {a b c : Nat} (h : c + a = c + b), a = b :=
    @fun a b c h => 
      N_add_right_cancel (by rw [Nat.add_comm a c, Nat.add_comm b c]; exact h)
  have N_right_distrib : ∀ (a b c : Nat), (a + b) * c = a * c + b * c :=
    @fun a b c => by
      rw [Nat.mul_comm (a + b) c, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]
  have N_mul_assoc : ∀ (a b c : Nat), a * b * c = a * (b * c) :=
    @fun a b c => by
      induction c with
      | zero => rfl
      | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]
  have N_mul_left_comm : ∀ (a b c : Nat), a * (b * c) = b * (a * c) :=
    @fun a b c => by
      rw [← N_mul_assoc, Nat.mul_comm a b, N_mul_assoc]
  have N_le_of_add_le_add_right : ∀ {a b c : Nat}, a + c ≤ b + c → a ≤ b :=
    @fun a b c => by
      induction c with
      | zero => exact id
      | succ c ih => exact fun h => ih (Nat.le_of_succ_le_succ h)
  have N_swap4 : ∀ (a b c d : Nat), a + b + (c + d) = a + c + (b + d) :=
    @fun a b c d => Nat.add_add_add_comm a b c d
  have N_le_of_mul_le_mul_right : ∀ {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c), a ≤ b :=
    @fun a b c hc h => by
      cases Nat.lt_or_ge b a with
      | inl hba =>
        have h1 : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hba
        rw [N_right_distrib, Nat.one_mul] at h1
        exact absurd (Nat.le_trans h1 h) (Nat.not_le_of_gt (Nat.lt_add_of_pos_right hc))
      | inr hab => exact hab
  have N_succ_mul_succ : ∀ (a b : Nat), (a + 1) * (b + 1) = a * b + a + b + 1 :=
    @fun a b => by
      rw [N_right_distrib, Nat.left_distrib, Nat.mul_one, Nat.one_mul]
      exact (Nat.add_assoc (a * b + a) b 1).symm
  have N_archimedean : ∀ {u v K : Nat} (h : ∀ m : Nat, u * (m + 1) ≤ v * (m + 1) + K), u ≤ v :=
    @fun u v K h => by
      cases Nat.lt_or_ge v u with
      | inl hvu =>
        have h1 : (v + 1) * (K + 1) ≤ u * (K + 1) := Nat.mul_le_mul_right _ hvu
        have h2 := Nat.le_trans h1 (h K)
        rw [N_right_distrib, Nat.one_mul] at h2
        exact absurd h2 (Nat.not_le_of_gt (Nat.add_lt_add_left (Nat.lt_succ_self K) _))
      | inr hge => exact hge
  have N_ac4 : ∀ (P Q R S : Nat), P + ((P + Q) + (R + S)) = (P + Q) + (P + R) + S :=
    @fun P Q R S => by
      rw [Nat.add_assoc (P + Q) (P + R) S, Nat.add_assoc P R S, Nat.add_assoc P Q (P + (R + S)),
        Nat.add_left_comm Q P (R + S), ← Nat.add_assoc Q R S, Nat.add_assoc P Q (R + S),
        Nat.add_assoc Q R S]
  have N_rearrange : ∀ {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d), a * d + b * c ≤ a * c + b * d :=
    @fun a b c d h1 h2 => by
      obtain ⟨e, rfl⟩ := Nat.le.dest h1
      obtain ⟨f, rfl⟩ := Nat.le.dest h2
      have : a * c + (a + e) * (c + f) = a * (c + f) + (a + e) * c + e * f := by
        rw [N_right_distrib a e (c + f), Nat.left_distrib a c f, Nat.left_distrib e c f,
          N_right_distrib a e c]
        exact N_ac4 (a * c) (a * f) (e * c) (e * f)
      rw [this]
      exact Nat.le_add_right _ _
  have N_sub_cancel : ∀ (n m : Nat), (n + m) - m = n := by
    intro n m
    induction m with
    | zero => rfl
    | succ m ih => exact (Nat.succ_sub_succ_eq_sub (n + m) m).trans ih
  have N_recip_pos_nat : ∀ (n k D : Nat), ((n + 1 + k) * D + n * 0) * 1 + 0 * (D * (k + 1)) = 1 * (D * (k + 1)) + ((n + 1 + k) * 0 + n * D) * 1 :=
    @fun n k D => by
      rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.mul_one, Nat.zero_mul,
        Nat.add_zero, Nat.one_mul, N_right_distrib, N_right_distrib, Nat.one_mul, Nat.left_distrib, Nat.mul_one,
        Nat.mul_comm D k, Nat.add_comm (n * D + D) (k * D), Nat.add_assoc (k * D) D (n * D),
        Nat.add_comm D (n * D)]
  have N_recip_neg_nat : ∀ (p k D : Nat), (p * 0 + (p + 1 + k) * D) * 1 + 0 * (D * (k + 1)) = 1 * (D * (k + 1)) + (p * D + (p + 1 + k) * 0) * 1 :=
    @fun p k D => by
      rw [Nat.add_comm (p * 0), Nat.add_comm (p * D)]; exact N_recip_pos_nat p k D
  have Z_eq_refl : ∀ (x : Z), Z.eq x x :=
    @fun x => rfl
  have Z_eq_symm : ∀ {x y : Z} (h : Z.eq x y), Z.eq y x :=
    @fun x y h => h.symm
  have Z_eq_trans : ∀ {x y z : Z} (hxy : Z.eq x y) (hyz : Z.eq y z), Z.eq x z :=
    @fun x y z hxy hyz => by
      unfold Z.eq at *
      have h : x.p + y.n + (y.p + z.n) = y.p + x.n + (z.p + y.n) := by rw [hxy, hyz]
      rw [N_swap4, Nat.add_comm y.n z.n, N_swap4] at h
      rw [N_swap4 y.p x.n z.p y.n, Nat.add_comm y.p z.p, N_swap4 z.p y.p x.n y.n] at h
      exact N_add_right_cancel h
  have Z_add_comm : ∀ (x y : Z), Z.eq (Z.add x y) (Z.add y x) :=
    @fun x y => by
      unfold Z.eq Z.add
      rw [Nat.add_comm x.p y.p, Nat.add_comm x.n y.n]
  have Z_add_assoc : ∀ (x y z : Z), Z.eq (Z.add (Z.add x y) z) (Z.add x (Z.add y z)) :=
    @fun x y z => by
      show x.p + y.p + z.p + (x.n + (y.n + z.n)) = x.p + (y.p + z.p) + (x.n + y.n + z.n)
      rw [Nat.add_assoc x.p y.p z.p, Nat.add_assoc x.n y.n z.n]
  have Z_add_zero : ∀ (x : Z), Z.eq (Z.add x Z.zero) x :=
    @fun x => rfl
  have Z_add_neg : ∀ (x : Z), Z.eq (Z.add x (Z.neg x)) Z.zero :=
    @fun x => by
      unfold Z.eq Z.add Z.neg Z.zero
      rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]
  have Z_add_congr : ∀ {x x' y y' : Z} (hx : Z.eq x x') (hy : Z.eq y y'), Z.eq (Z.add x y) (Z.add x' y') :=
    @fun x x' y y' hx hy => by
      unfold Z.eq Z.add at *
      rw [N_swap4, hx, hy, N_swap4]
  have Z_mul_comm : ∀ (x y : Z), Z.eq (Z.mul x y) (Z.mul y x) :=
    @fun x y => by
      unfold Z.eq Z.mul
      rw [Nat.mul_comm x.p y.p, Nat.mul_comm x.n y.n, Nat.mul_comm x.p y.n, Nat.mul_comm x.n y.p,
        Nat.add_comm (y.n * x.p) (y.p * x.n)]
  have Z_mul_one : ∀ (x : Z), Z.eq (Z.mul x Z.one) x :=
    @fun x => by
      unfold Z.eq Z.mul Z.one
      rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
  have Z_left_distrib : ∀ (x y z : Z), Z.eq (Z.mul x (Z.add y z)) (Z.add (Z.mul x y) (Z.mul x z)) :=
    @fun x y z => by
      unfold Z.eq Z.mul Z.add
      rw [Nat.left_distrib x.p, Nat.left_distrib x.n, Nat.left_distrib x.p, Nat.left_distrib x.n,
        N_swap4 (x.p * y.p) (x.p * z.p), N_swap4 (x.p * y.n) (x.p * z.n)]
  have Z_mul_congr_left : ∀ {x x' : Z} (y : Z) (hx : Z.eq x x'), Z.eq (Z.mul x y) (Z.mul x' y) :=
    @fun x x' y hx => by
      unfold Z.eq at hx
      have h1 : (x.p + x'.n) * y.p = (x'.p + x.n) * y.p := by rw [hx]
      have h2 : (x'.p + x.n) * y.n = (x.p + x'.n) * y.n := by rw [hx]
      rw [N_right_distrib, N_right_distrib] at h1 h2
      have h : x.p * y.p + x'.n * y.p + (x'.p * y.n + x.n * y.n) =
          x'.p * y.p + x.n * y.p + (x.p * y.n + x'.n * y.n) := by rw [h1, h2]
      show x.p * y.p + x.n * y.n + (x'.p * y.n + x'.n * y.p) =
        x'.p * y.p + x'.n * y.n + (x.p * y.n + x.n * y.p)
      rw [N_swap4 (x.p * y.p) (x.n * y.n) (x'.p * y.n) (x'.n * y.p), Nat.add_comm (x.n * y.n) (x'.n * y.p),
        ← N_swap4 (x.p * y.p) (x'.n * y.p) (x'.p * y.n) (x.n * y.n)]
      rw [N_swap4 (x'.p * y.p) (x'.n * y.n) (x.p * y.n) (x.n * y.p), Nat.add_comm (x'.n * y.n) (x.n * y.p),
        ← N_swap4 (x'.p * y.p) (x.n * y.p) (x.p * y.n) (x'.n * y.n)]
      exact h
  have Z_mul_congr : ∀ {x x' y y' : Z} (hx : Z.eq x x') (hy : Z.eq y y'), Z.eq (Z.mul x y) (Z.mul x' y') :=
    @fun x x' y y' hx hy => 
      Z_eq_trans (Z_mul_congr_left y hx)
        (Z_eq_trans (Z_mul_comm x' y) (Z_eq_trans (Z_mul_congr_left x' hy) (Z_mul_comm y' x')))
  have Z_eq_of_parts : ∀ {x y : Z} (hp : x.p = y.p) (hn : x.n = y.n), Z.eq x y :=
    @fun x y hp hn => by
      unfold Z.eq
      rw [hp, hn]
  have Z_mul_assoc : ∀ (x y z : Z), Z.eq (Z.mul (Z.mul x y) z) (Z.mul x (Z.mul y z)) :=
    @fun x y z => by
      apply Z_eq_of_parts
      · show (x.p * y.p + x.n * y.n) * z.p + (x.p * y.n + x.n * y.p) * z.n =
          x.p * (y.p * z.p + y.n * z.n) + x.n * (y.p * z.n + y.n * z.p)
        rw [N_right_distrib (x.p * y.p), N_right_distrib (x.p * y.n), Nat.left_distrib x.p,
          Nat.left_distrib x.n, ← N_mul_assoc x.p y.p z.p, ← N_mul_assoc x.p y.n z.n,
          ← N_mul_assoc x.n y.p z.n, ← N_mul_assoc x.n y.n z.p,
          N_swap4 (x.p * y.p * z.p) (x.n * y.n * z.p), Nat.add_comm (x.n * y.n * z.p)]
      · show (x.p * y.p + x.n * y.n) * z.n + (x.p * y.n + x.n * y.p) * z.p =
          x.p * (y.p * z.n + y.n * z.p) + x.n * (y.p * z.p + y.n * z.n)
        rw [N_right_distrib (x.p * y.p), N_right_distrib (x.p * y.n), Nat.left_distrib x.p,
          Nat.left_distrib x.n, ← N_mul_assoc x.p y.p z.n, ← N_mul_assoc x.p y.n z.p,
          ← N_mul_assoc x.n y.p z.p, ← N_mul_assoc x.n y.n z.n,
          N_swap4 (x.p * y.p * z.n) (x.n * y.n * z.n), Nat.add_comm (x.n * y.n * z.n)]
  have Z_mul_zero : ∀ (x : Z), Z.eq (Z.mul x Z.zero) Z.zero :=
    @fun x => by
      apply Z_eq_of_parts <;> rfl
  have Z_le_refl : ∀ (x : Z), Z.le x x :=
    @fun x => Nat.le_refl _
  have Z_le_total : ∀ (x y : Z), Z.le x y ∨ Z.le y x :=
    @fun x y => Nat.le_total _ _
  have Z_le_trans : ∀ {x y z : Z} (hxy : Z.le x y) (hyz : Z.le y z), Z.le x z :=
    @fun x y z hxy hyz => by
      unfold Z.le at *
      have h : x.p + y.n + (y.p + z.n) ≤ y.p + x.n + (z.p + y.n) := Nat.add_le_add hxy hyz
      rw [N_swap4, Nat.add_comm y.n z.n, N_swap4] at h
      rw [N_swap4 y.p x.n z.p y.n, Nat.add_comm y.p z.p, N_swap4 z.p y.p x.n y.n] at h
      exact N_le_of_add_le_add_right h
  have Z_le_antisymm : ∀ {x y : Z} (hxy : Z.le x y) (hyx : Z.le y x), Z.eq x y :=
    @fun x y hxy hyx => 
      Nat.le_antisymm hxy hyx
  have Z_add_le_add : ∀ {x x' y y' : Z} (hx : Z.le x x') (hy : Z.le y y'), Z.le (Z.add x y) (Z.add x' y') :=
    @fun x x' y y' hx hy => by
      unfold Z.le Z.add at *
      show x.p + y.p + (x'.n + y'.n) ≤ x'.p + y'.p + (x.n + y.n)
      rw [N_swap4, N_swap4 x'.p]
      exact Nat.add_le_add hx hy
  have Z_le_of_eq : ∀ {x y : Z} (h : Z.eq x y), Z.le x y :=
    @fun x y h => Nat.le_of_eq h
  have Z_scale_congr : ∀ {x y : Z} (k : Nat) (h : Z.eq x y), Z.eq (Z.scale x k) (Z.scale y k) :=
    @fun x y k h => by
      unfold Z.eq Z.scale at *
      show x.p * k + y.n * k = y.p * k + x.n * k
      rw [← N_right_distrib, ← N_right_distrib, h]
  have Z_scale_cancel : ∀ {x y : Z} {k : Nat} (hk : 0 < k) (h : Z.eq (Z.scale x k) (Z.scale y k)), Z.eq x y :=
    @fun x y k hk h => by
      unfold Z.eq Z.scale at *
      have h' : x.p * k + y.n * k = y.p * k + x.n * k := h
      rw [← N_right_distrib, ← N_right_distrib] at h'
      exact Nat.eq_of_mul_eq_mul_right hk h'
  have Z_scale_scale : ∀ (x : Z) (a b : Nat), Z.eq (Z.scale (Z.scale x a) b) (Z.scale x (a * b)) :=
    @fun x a b => by
      apply Z_eq_of_parts
      · exact N_mul_assoc x.p a b
      · exact N_mul_assoc x.n a b
  have Z_scale_comm : ∀ (x : Z) (a b : Nat), Z.eq (Z.scale (Z.scale x a) b) (Z.scale (Z.scale x b) a) :=
    @fun x a b => 
      Z_eq_trans (Z_scale_scale x a b) (Z_eq_trans (by rw [Nat.mul_comm a b]; exact Z_eq_refl _)
        (Z_eq_symm (Z_scale_scale x b a)))
  have Z_scale_le : ∀ {x y : Z} (k : Nat) (h : Z.le x y), Z.le (Z.scale x k) (Z.scale y k) :=
    @fun x y k h => by
      unfold Z.le Z.scale at *
      show x.p * k + y.n * k ≤ y.p * k + x.n * k
      rw [← N_right_distrib, ← N_right_distrib]
      exact Nat.mul_le_mul_right k h
  have Z_scale_le_cancel : ∀ {x y : Z} {k : Nat} (hk : 0 < k) (h : Z.le (Z.scale x k) (Z.scale y k)), Z.le x y :=
    @fun x y k hk h => by
      unfold Z.le Z.scale at *
      have h' : x.p * k + y.n * k ≤ y.p * k + x.n * k := h
      rw [← N_right_distrib, ← N_right_distrib] at h'
      exact N_le_of_mul_le_mul_right hk h'
  have Z_scale_add : ∀ (x y : Z) (k : Nat), Z.eq (Z.scale (Z.add x y) k) (Z.add (Z.scale x k) (Z.scale y k)) :=
    @fun x y k => by
      apply Z_eq_of_parts
      · exact N_right_distrib x.p y.p k
      · exact N_right_distrib x.n y.n k
  have Z_scale_mul : ∀ (x y : Z) (a b : Nat), Z.eq (Z.scale (Z.mul x y) (a * b)) (Z.mul (Z.scale x a) (Z.scale y b)) :=
    @fun x y a b => by
      apply Z_eq_of_parts
      · show (x.p * y.p + x.n * y.n) * (a * b) = x.p * a * (y.p * b) + x.n * a * (y.n * b)
        rw [N_right_distrib, N_mul_assoc x.p a, N_mul_left_comm a y.p b, ← N_mul_assoc x.p y.p,
          N_mul_assoc x.n a, N_mul_left_comm a y.n b, ← N_mul_assoc x.n y.n]
      · show (x.p * y.n + x.n * y.p) * (a * b) = x.p * a * (y.n * b) + x.n * a * (y.p * b)
        rw [N_right_distrib, N_mul_assoc x.p a, N_mul_left_comm a y.n b, ← N_mul_assoc x.p y.n,
          N_mul_assoc x.n a, N_mul_left_comm a y.p b, ← N_mul_assoc x.n y.p]
  have Z_scale_eq_of : ∀ {x : Z} {a b : Nat} (h : a = b), Z.eq (Z.scale x a) (Z.scale x b) :=
    @fun x a b h => by
      rw [h]
      exact Z_eq_refl _
  have Z_neg_congr : ∀ {x y : Z} (h : Z.eq x y), Z.eq (Z.neg x) (Z.neg y) :=
    @fun x y h => by
      unfold Z.eq Z.neg at *
      show x.n + y.p = y.n + x.p
      rw [Nat.add_comm x.n, Nat.add_comm y.n]
      exact h.symm
  have Z_scale_neg : ∀ (x : Z) (k : Nat), Z.eq (Z.scale (Z.neg x) k) (Z.neg (Z.scale x k)) :=
    @fun x k => Z_eq_refl _
  have Z_le_congr : ∀ {x x' y y' : Z} (hx : Z.eq x x') (hy : Z.eq y y') (h : Z.le x y), Z.le x' y' :=
    @fun x x' y y' hx hy h => 
      Z_le_trans (Z_le_of_eq (Z_eq_symm hx)) (Z_le_trans h (Z_le_of_eq hy))
  have Z_archimedean : ∀ (A B : Z) (K : Nat) (h : ∀ m : Nat, Z.le (Z.scale A (m + 1)) (Z.add (Z.scale B (m + 1)) ⟨K, 0⟩)), Z.le A B :=
    @fun A B K h => by
      unfold Z.le
      apply N_archimedean (K := K)
      intro m
      have hm := h m
      unfold Z.le Z.scale Z.add at hm
      have hm' : A.p * (m + 1) + B.n * (m + 1) ≤ B.p * (m + 1) + K + A.n * (m + 1) := hm
      rw [Nat.add_right_comm (B.p * (m + 1)) K, ← N_right_distrib, ← N_right_distrib] at hm'
      exact hm'
  have Z_mul_scale_right : ∀ (x y : Z) (k : Nat), Z.eq (Z.mul x (Z.scale y k)) (Z.scale (Z.mul x y) k) :=
    @fun x y k => by
      apply Z_eq_of_parts
      · show x.p * (y.p * k) + x.n * (y.n * k) = (x.p * y.p + x.n * y.n) * k
        rw [N_right_distrib, N_mul_assoc, N_mul_assoc]
      · show x.p * (y.n * k) + x.n * (y.p * k) = (x.p * y.n + x.n * y.p) * k
        rw [N_right_distrib, N_mul_assoc, N_mul_assoc]
  have Z_mul_scale_left : ∀ (x y : Z) (k : Nat), Z.eq (Z.mul (Z.scale x k) y) (Z.scale (Z.mul x y) k) :=
    @fun x y k => 
      Z_eq_trans (Z_mul_comm _ _) (Z_eq_trans (Z_mul_scale_right y x k) (Z_scale_congr k (Z_mul_comm y x)))
  have Z_le_zero_iff_n_le : ∀ (x : Z), Z.le Z.zero x ↔ x.n ≤ x.p :=
    @fun x => by
      show 0 + x.n ≤ x.p + 0 ↔ x.n ≤ x.p
      rw [Nat.zero_add, Nat.add_zero]
  have Z_abs_nonneg : ∀ (x : Z), Z.le Z.zero (Z.abs x) :=
    @fun x => by
      unfold Z.abs
      by_cases h : x.n ≤ x.p
      · rw [if_pos h]; exact (Z_le_zero_iff_n_le x).mpr h
      · rw [if_neg h]
        exact (Z_le_zero_iff_n_le (Z.neg x)).mpr (Nat.le_of_lt (Nat.lt_of_not_le h))
  have Z_le_abs : ∀ (x : Z), Z.le x (Z.abs x) :=
    @fun x => by
      unfold Z.abs
      by_cases h : x.n ≤ x.p
      · rw [if_pos h]; exact Z_le_refl x
      · rw [if_neg h]
        show x.p + x.p ≤ x.n + x.n
        exact Nat.add_le_add (Nat.le_of_lt (Nat.lt_of_not_le h)) (Nat.le_of_lt (Nat.lt_of_not_le h))
  have Z_neg_le_abs : ∀ (x : Z), Z.le (Z.neg x) (Z.abs x) :=
    @fun x => by
      unfold Z.abs
      by_cases h : x.n ≤ x.p
      · rw [if_pos h]
        show x.n + x.n ≤ x.p + x.p
        exact Nat.add_le_add h h
      · rw [if_neg h]; exact Z_le_refl (Z.neg x)
  have Z_abs_le : ∀ {x c : Z} (h1 : Z.le x c) (h2 : Z.le (Z.neg x) c), Z.le (Z.abs x) c :=
    @fun x c h1 h2 => by
      unfold Z.abs
      by_cases h : x.n ≤ x.p
      · rw [if_pos h]; exact h1
      · rw [if_neg h]; exact h2
  have Z_neg_le_neg : ∀ {x y : Z} (h : Z.le x y), Z.le (Z.neg y) (Z.neg x) :=
    @fun x y h => by
      unfold Z.le Z.neg at *
      show y.n + x.p ≤ x.n + y.p
      rw [Nat.add_comm y.n, Nat.add_comm x.n]
      exact h
  have Z_neg_add' : ∀ (x y : Z), Z.eq (Z.neg (Z.add x y)) (Z.add (Z.neg x) (Z.neg y)) :=
    @fun x y => Z_eq_refl _
  have Z_abs_add : ∀ (x y : Z), Z.le (Z.abs (Z.add x y)) (Z.add (Z.abs x) (Z.abs y)) :=
    @fun x y => 
      Z_abs_le (Z_add_le_add (Z_le_abs x) (Z_le_abs y))
        (Z_le_congr (Z_eq_symm (Z_neg_add' x y)) (Z_eq_refl _) (Z_add_le_add (Z_neg_le_abs x) (Z_neg_le_abs y)))
  have Z_mul_nonneg : ∀ {x y : Z} (hx : Z.le Z.zero x) (hy : Z.le Z.zero y), Z.le Z.zero (Z.mul x y) :=
    @fun x y hx hy => by
      apply (Z_le_zero_iff_n_le _).mpr
      show x.p * y.n + x.n * y.p ≤ x.p * y.p + x.n * y.n
      have h := N_rearrange ((Z_le_zero_iff_n_le _).mp hx) ((Z_le_zero_iff_n_le _).mp hy)
      rw [Nat.add_comm (x.n * y.p), Nat.add_comm (x.n * y.n)] at h
      exact h
  have Z_le_iff_sub_nonneg : ∀ (a b : Z), Z.le a b ↔ Z.le Z.zero (Z.sub b a) :=
    @fun a b => by
      show a.p + b.n ≤ b.p + a.n ↔ 0 + (b.n + a.p) ≤ b.p + a.n + 0
      rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n]
  have Z_mul_neg_left : ∀ (a c : Z), Z.eq (Z.mul (Z.neg a) c) (Z.neg (Z.mul a c)) :=
    @fun a c => by
      apply Z_eq_of_parts
      · show a.n * c.p + a.p * c.n = a.p * c.n + a.n * c.p
        exact Nat.add_comm _ _
      · show a.n * c.n + a.p * c.p = a.p * c.p + a.n * c.n
        exact Nat.add_comm _ _
  have Z_right_distrib : ∀ (x y z : Z), Z.eq (Z.mul (Z.add x y) z) (Z.add (Z.mul x z) (Z.mul y z)) :=
    @fun x y z => 
      Z_eq_trans (Z_mul_comm _ _) (Z_eq_trans (Z_left_distrib z x y) (Z_add_congr (Z_mul_comm z x) (Z_mul_comm z y)))
  have Z_mul_le_mul_right : ∀ {a b c : Z} (hc : Z.le Z.zero c) (h : Z.le a b), Z.le (Z.mul a c) (Z.mul b c) :=
    @fun a b c hc h => by
      apply (Z_le_iff_sub_nonneg _ _).mpr
      have h1 := Z_mul_nonneg ((Z_le_iff_sub_nonneg _ _).mp h) hc
      refine Z_le_congr (Z_eq_refl _) ?_ h1
      exact Z_eq_trans (Z_right_distrib _ _ _) (Z_add_congr (Z_eq_refl _) (Z_mul_neg_left _ _))
  have Z_scale_one : ∀ (x : Z), Z.eq (Z.scale x 1) x :=
    @fun x => by
      apply Z_eq_of_parts
      · exact Nat.mul_one _
      · exact Nat.mul_one _
  have Z_mul_neg_neg : ∀ (a b : Z), Z.eq (Z.mul (Z.neg a) (Z.neg b)) (Z.mul a b) :=
    @fun a b => 
      Z_eq_of_parts (Nat.add_comm _ _) (Nat.add_comm _ _)
  have Q_d_pos : ∀ (x : Q), 0 < x.d :=
    @fun x => Nat.succ_pos _
  have Q_d_add : ∀ (x y : Q), (Q.add x y).d = x.d * y.d :=
    @fun x y => (N_succ_mul_succ x.den y.den).symm
  have Q_d_mul : ∀ (x y : Q), (Q.mul x y).d = x.d * y.d :=
    @fun x y => (N_succ_mul_succ x.den y.den).symm
  have Q_eq_refl : ∀ (x : Q), Q.eq x x :=
    @fun x => Z_eq_refl _
  have Q_eq_symm : ∀ {x y : Q} (h : Q.eq x y), Q.eq y x :=
    @fun x y h => Z_eq_symm h
  have Q_eq_trans : ∀ {x y z : Q} (hxy : Q.eq x y) (hyz : Q.eq y z), Q.eq x z :=
    @fun x y z hxy hyz => by
      unfold Q.eq at *
      have h1 := Z_scale_congr z.d hxy
      have h2 := Z_scale_congr x.d hyz
      have h3 : Z.eq (Z.scale (Z.scale x.num y.d) z.d) (Z.scale (Z.scale z.num y.d) x.d) :=
        Z_eq_trans h1 (Z_eq_trans (Z_scale_comm y.num x.d z.d) h2)
      have h4 : Z.eq (Z.scale (Z.scale x.num z.d) y.d) (Z.scale (Z.scale z.num x.d) y.d) :=
        Z_eq_trans (Z_scale_comm x.num z.d y.d) (Z_eq_trans h3 (Z_scale_comm z.num y.d x.d))
      exact Z_scale_cancel (Q_d_pos y) h4
  have Q_le_refl : ∀ (x : Q), Q.le x x :=
    @fun x => Z_le_refl _
  have Q_le_total : ∀ (x y : Q), Q.le x y ∨ Q.le y x :=
    @fun x y => Z_le_total _ _
  have Q_le_trans : ∀ {x y z : Q} (hxy : Q.le x y) (hyz : Q.le y z), Q.le x z :=
    @fun x y z hxy hyz => by
      unfold Q.le at *
      have h1 := Z_scale_le z.d hxy
      have h2 := Z_scale_le x.d hyz
      have h3 : Z.le (Z.scale (Z.scale x.num y.d) z.d) (Z.scale (Z.scale z.num y.d) x.d) :=
        Z_le_trans h1 (Z_le_trans (Z_le_of_eq (Z_scale_comm y.num x.d z.d)) h2)
      have h4 : Z.le (Z.scale (Z.scale x.num z.d) y.d) (Z.scale (Z.scale z.num x.d) y.d) :=
        Z_le_trans (Z_le_of_eq (Z_scale_comm x.num z.d y.d))
          (Z_le_trans h3 (Z_le_of_eq (Z_scale_comm z.num y.d x.d)))
      exact Z_scale_le_cancel (Q_d_pos y) h4
  have Q_add_comm : ∀ (x y : Q), Q.eq (Q.add x y) (Q.add y x) :=
    @fun x y => by
      show Z.eq (Z.scale (Q.add x y).num (Q.add y x).d) (Z.scale (Q.add y x).num (Q.add x y).d)
      rw [Q_d_add, Q_d_add, Nat.mul_comm y.d x.d]
      exact Z_scale_congr _ (Z_add_comm _ _)
  have Q_mul_comm : ∀ (x y : Q), Q.eq (Q.mul x y) (Q.mul y x) :=
    @fun x y => by
      show Z.eq (Z.scale (Q.mul x y).num (Q.mul y x).d) (Z.scale (Q.mul y x).num (Q.mul x y).d)
      rw [Q_d_mul, Q_d_mul, Nat.mul_comm y.d x.d]
      exact Z_scale_congr _ (Z_mul_comm _ _)
  have Q_mul_congr : ∀ {x x' y y' : Q} (hx : Q.eq x x') (hy : Q.eq y y'), Q.eq (Q.mul x y) (Q.mul x' y') :=
    @fun x x' y y' hx hy => by
      show Z.eq (Z.scale (Z.mul x.num y.num) (Q.mul x' y').d) (Z.scale (Z.mul x'.num y'.num) (Q.mul x y).d)
      rw [Q_d_mul, Q_d_mul]
      exact Z_eq_trans (Z_scale_mul _ _ _ _)
        (Z_eq_trans (Z_mul_congr hx hy) (Z_eq_symm (Z_scale_mul _ _ _ _)))
  have Q_add_congr_left : ∀ {x x' : Q} (y : Q) (hx : Q.eq x x'), Q.eq (Q.add x y) (Q.add x' y) :=
    @fun x x' y hx => by
      show Z.eq (Z.scale (Z.add (Z.scale x.num y.d) (Z.scale y.num x.d)) (Q.add x' y).d)
        (Z.scale (Z.add (Z.scale x'.num y.d) (Z.scale y.num x'.d)) (Q.add x y).d)
      rw [Q_d_add, Q_d_add]
      have hA : Z.eq (Z.scale (Z.scale x.num y.d) (x'.d * y.d))
          (Z.scale (Z.scale x'.num y.d) (x.d * y.d)) :=
        Z_eq_trans (Z_scale_scale _ _ _)
          (Z_eq_trans (Z_scale_eq_of (by rw [N_mul_left_comm]))
            (Z_eq_trans (Z_eq_symm (Z_scale_scale _ _ _))
              (Z_eq_trans (Z_scale_congr _ hx)
                (Z_eq_trans (Z_scale_scale _ _ _)
                  (Z_eq_trans (Z_scale_eq_of (by rw [N_mul_left_comm]))
                    (Z_eq_symm (Z_scale_scale _ _ _)))))))
      have hB : Z.eq (Z.scale (Z.scale y.num x.d) (x'.d * y.d))
          (Z.scale (Z.scale y.num x'.d) (x.d * y.d)) :=
        Z_eq_trans (Z_scale_scale _ _ _)
          (Z_eq_trans (Z_scale_eq_of (N_mul_left_comm _ _ _))
            (Z_eq_symm (Z_scale_scale _ _ _)))
      exact Z_eq_trans (Z_scale_add _ _ _)
        (Z_eq_trans (Z_add_congr hA hB) (Z_eq_symm (Z_scale_add _ _ _)))
  have Q_add_congr : ∀ {x x' y y' : Q} (hx : Q.eq x x') (hy : Q.eq y y'), Q.eq (Q.add x y) (Q.add x' y') :=
    @fun x x' y y' hx hy => 
      Q_eq_trans (Q_add_congr_left y hx)
        (Q_eq_trans (Q_add_comm x' y) (Q_eq_trans (Q_add_congr_left x' hy) (Q_add_comm y' x')))
  have Q_neg_congr : ∀ {x y : Q} (h : Q.eq x y), Q.eq (Q.neg x) (Q.neg y) :=
    @fun x y h => by
      show Z.eq (Z.scale (Z.neg x.num) y.d) (Z.scale (Z.neg y.num) x.d)
      exact Z_eq_trans (Z_scale_neg _ _) (Z_eq_trans (Z_neg_congr h) (Z_eq_symm (Z_scale_neg _ _)))
  have Q_eq_of_num : ∀ {x y : Q} (hn : Z.eq x.num y.num) (hd : x.d = y.d), Q.eq x y :=
    @fun x y hn hd => by
      show Z.eq (Z.scale x.num y.d) (Z.scale y.num x.d)
      rw [hd]
      exact Z_scale_congr _ hn
  have Q_add_assoc : ∀ (x y z : Q), Q.eq (Q.add (Q.add x y) z) (Q.add x (Q.add y z)) :=
    @fun x y z => by
      apply Q_eq_of_num
      · show Z.eq (Z.add (Z.scale (Z.add (Z.scale x.num y.d) (Z.scale y.num x.d)) z.d)
            (Z.scale z.num (Q.add x y).d))
          (Z.add (Z.scale x.num (Q.add y z).d) (Z.scale (Z.add (Z.scale y.num z.d) (Z.scale z.num y.d)) x.d))
        rw [Q_d_add, Q_d_add]
        refine Z_eq_trans (Z_add_congr (Z_eq_trans (Z_scale_add _ _ _)
          (Z_add_congr (Z_scale_scale _ _ _) (Z_scale_scale _ _ _))) (Z_eq_refl _)) ?_
        refine Z_eq_trans ?_ (Z_add_congr (Z_eq_refl _) (Z_eq_symm (Z_eq_trans (Z_scale_add _ _ _)
          (Z_add_congr (Z_scale_scale _ _ _) (Z_scale_scale _ _ _)))))
        refine Z_eq_trans (Z_add_assoc _ _ _) (Z_add_congr (Z_eq_refl _) (Z_add_congr ?_ ?_))
        · exact Z_scale_eq_of (Nat.mul_comm _ _)
        · exact Z_scale_eq_of (Nat.mul_comm _ _)
      · rw [Q_d_add, Q_d_add, Q_d_add, Q_d_add]
        exact N_mul_assoc _ _ _
  have Q_add_zero : ∀ (x : Q), Q.eq (Q.add x Q.zero) x :=
    @fun x => by
      show Z.eq (Z.scale (Z.add (Z.scale x.num 1) (Z.scale Z.zero x.d)) x.d) (Z.scale x.num (Q.add x Q.zero).d)
      rw [Q_d_add]
      apply Z_eq_of_parts
      · show (x.num.p * 1 + 0 * x.d) * x.d = x.num.p * (x.d * 1)
        rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
      · show (x.num.n * 1 + 0 * x.d) * x.d = x.num.n * (x.d * 1)
        rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  have Q_add_neg : ∀ (x : Q), Q.eq (Q.add x (Q.neg x)) Q.zero :=
    @fun x => by
      show Z.eq (Z.scale (Z.add (Z.scale x.num x.d) (Z.scale (Z.neg x.num) x.d)) 1)
        (Z.scale Z.zero (Q.add x (Q.neg x)).d)
      unfold Z.eq Z.scale Z.add Z.neg Z.zero
      show (x.num.p * x.d + x.num.n * x.d) * 1 + 0 * (Q.add x (Q.neg x)).d =
        0 * (Q.add x (Q.neg x)).d + (x.num.n * x.d + x.num.p * x.d) * 1
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.add_comm (x.num.p * x.d)]
  have Q_le_of_eq : ∀ {x y : Q} (h : Q.eq x y), Q.le x y :=
    @fun x y h => Z_le_of_eq h
  have Q_le_congr : ∀ {x x' y y' : Q} (hx : Q.eq x x') (hy : Q.eq y y') (h : Q.le x y), Q.le x' y' :=
    @fun x x' y y' hx hy h => 
      Q_le_trans (Q_le_of_eq (Q_eq_symm hx)) (Q_le_trans h (Q_le_of_eq hy))
  have Q_add_le_add_left : ∀ {x x' : Q} (y : Q) (h : Q.le x x'), Q.le (Q.add x y) (Q.add x' y) :=
    @fun x x' y h => by
      show Z.le (Z.scale (Z.add (Z.scale x.num y.d) (Z.scale y.num x.d)) (Q.add x' y).d)
        (Z.scale (Z.add (Z.scale x'.num y.d) (Z.scale y.num x'.d)) (Q.add x y).d)
      rw [Q_d_add, Q_d_add]
      have hA : Z.le (Z.scale (Z.scale x.num y.d) (x'.d * y.d)) (Z.scale (Z.scale x'.num y.d) (x.d * y.d)) :=
        Z_le_trans (Z_le_of_eq (Z_scale_scale _ _ _))
          (Z_le_trans (Z_le_of_eq (Z_scale_eq_of (N_mul_left_comm _ _ _)))
            (Z_le_trans (Z_le_of_eq (Z_eq_symm (Z_scale_scale _ _ _)))
              (Z_le_trans (Z_scale_le _ h)
                (Z_le_trans (Z_le_of_eq (Z_scale_scale _ _ _))
                  (Z_le_trans (Z_le_of_eq (Z_scale_eq_of (N_mul_left_comm _ _ _)))
                    (Z_le_of_eq (Z_eq_symm (Z_scale_scale _ _ _))))))))
      have hB : Z.eq (Z.scale (Z.scale y.num x.d) (x'.d * y.d)) (Z.scale (Z.scale y.num x'.d) (x.d * y.d)) :=
        Z_eq_trans (Z_scale_scale _ _ _)
          (Z_eq_trans (Z_scale_eq_of (N_mul_left_comm _ _ _)) (Z_eq_symm (Z_scale_scale _ _ _)))
      exact Z_le_trans (Z_le_of_eq (Z_scale_add _ _ _))
        (Z_le_trans (Z_add_le_add hA (Z_le_of_eq hB)) (Z_le_of_eq (Z_eq_symm (Z_scale_add _ _ _))))
  have Q_add_le_add : ∀ {x x' y y' : Q} (hx : Q.le x x') (hy : Q.le y y'), Q.le (Q.add x y) (Q.add x' y') :=
    @fun x x' y y' hx hy => 
      Q_le_trans (Q_add_le_add_left y hx)
        (Q_le_congr (Q_add_comm y x') (Q_add_comm y' x') (Q_add_le_add_left x' hy))
  have Q_archimedean : ∀ (a b : Q) (k : Nat) (h : ∀ m, Q.le a (Q.add b (Q.over k m))), Q.le a b :=
    @fun a b k h => by
      apply Z_archimedean _ _ (k * (b.d * a.d))
      intro m
      have hm := h m
      have hm' : Z.le (Z.scale a.num (b.d * (m + 1)))
          (Z.scale (Z.add (Z.scale b.num (m + 1)) (Z.scale (Z.ofNat k) b.d)) a.d) := by
        have e : (Q.add b (Q.over k m)).d = b.d * (m + 1) := Q_d_add b (Q.over k m)
        unfold Q.le at hm
        rw [e] at hm
        exact hm
      refine Z_le_congr ?_ ?_ hm'
      · exact Z_eq_symm (Z_scale_scale _ _ _)
      · refine Z_eq_trans (Z_scale_add _ _ _) (Z_add_congr ?_ ?_)
        · exact Z_eq_trans (Z_scale_scale _ _ _) (Z_eq_trans (Z_scale_eq_of (Nat.mul_comm _ _))
            (Z_eq_symm (Z_scale_scale _ _ _)))
        · refine Z_eq_trans (Z_scale_scale _ _ _) (Z_eq_of_parts rfl ?_)
          exact Nat.zero_mul _
  have Q_zero_add : ∀ (x : Q), Q.eq (Q.add Q.zero x) x :=
    @fun x => Q_eq_trans (Q_add_comm Q.zero x) (Q_add_zero x)
  have Q_neg_add : ∀ (x : Q), Q.eq (Q.add (Q.neg x) x) Q.zero :=
    @fun x => Q_eq_trans (Q_add_comm (Q.neg x) x) (Q_add_neg x)
  have Q_swap_mid : ∀ (a b c d : Q), Q.eq (Q.add (Q.add a b) (Q.add c d)) (Q.add (Q.add a c) (Q.add b d)) :=
    @fun a b c d => 
      Q_eq_trans (Q_add_assoc a b (Q.add c d))
        (Q_eq_trans (Q_add_congr (Q_eq_refl a) (Q_eq_symm (Q_add_assoc b c d)))
          (Q_eq_trans (Q_add_congr (Q_eq_refl a) (Q_add_congr (Q_add_comm b c) (Q_eq_refl d)))
            (Q_eq_trans (Q_add_congr (Q_eq_refl a) (Q_add_assoc c b d)) (Q_eq_symm (Q_add_assoc a c (Q.add b d))))))
  have Q_telescope : ∀ (a b c : Q), Q.eq (Q.add (Q.sub a b) (Q.sub b c)) (Q.sub a c) :=
    @fun a b c => 
      Q_eq_trans (Q_add_assoc a (Q.neg b) (Q.add b (Q.neg c)))
        (Q_add_congr (Q_eq_refl a) (Q_eq_trans (Q_eq_symm (Q_add_assoc (Q.neg b) b (Q.neg c)))
          (Q_eq_trans (Q_add_congr (Q_neg_add b) (Q_eq_refl (Q.neg c))) (Q_zero_add (Q.neg c)))))
  have Q_over_add : ∀ (a b m : Nat), Q.eq (Q.add (Q.over a m) (Q.over b m)) (Q.over (a + b) m) :=
    @fun a b m => by
      show Z.eq (Z.scale (Q.add (Q.over a m) (Q.over b m)).num (m + 1)) (Z.scale (Z.ofNat (a + b)) (Q.add (Q.over a m) (Q.over b m)).d)
      rw [Q_d_add]
      apply Z_eq_of_parts
      · show (a * (m + 1) + b * (m + 1)) * (m + 1) = (a + b) * ((m + 1) * (m + 1))
        rw [← N_right_distrib, N_mul_assoc]
      · show (0 * (m + 1) + 0 * (m + 1)) * (m + 1) = 0 * ((m + 1) * (m + 1))
        rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  have Q_neg_add_distrib : ∀ (c d : Q), Q.eq (Q.neg (Q.add c d)) (Q.add (Q.neg c) (Q.neg d)) :=
    @fun c d => Q_eq_refl _
  have Q_neg_neg : ∀ (b : Q), Q.eq (Q.neg (Q.neg b)) b :=
    @fun b => Q_eq_refl _
  have Q_sub_add_add : ∀ (a b c d : Q), Q.eq (Q.sub (Q.add a b) (Q.add c d)) (Q.add (Q.sub a c) (Q.sub b d)) :=
    @fun a b c d => 
      Q_eq_trans (Q_add_congr (Q_eq_refl _) (Q_neg_add_distrib c d)) (Q_swap_mid a b (Q.neg c) (Q.neg d))
  have Q_sub_neg_neg : ∀ (a b : Q), Q.eq (Q.sub (Q.neg a) (Q.neg b)) (Q.sub b a) :=
    @fun a b => 
      Q_eq_trans (Q_add_congr (Q_eq_refl _) (Q_neg_neg b)) (Q_add_comm _ _)
  have Q_half : ∀ (n : Nat), Q.eq (Q.add (Q.inv (2 * n + 1)) (Q.inv (2 * n + 1))) (Q.inv n) :=
    @fun n => by
      refine Q_eq_trans (Q_over_add 1 1 (2 * n + 1)) ?_
      apply Z_eq_of_parts
      · show 2 * (n + 1) = 1 * (2 * n + 1 + 1)
        rw [Nat.one_mul, Nat.mul_succ]
      · show 0 * (n + 1) = 0 * (2 * n + 1 + 1)
        rw [Nat.zero_mul, Nat.zero_mul]
  have Q_inv_le : ∀ {a b : Nat} (h : b ≤ a), Q.le (Q.inv a) (Q.inv b) :=
    @fun a b h => by
      show 1 * (b + 1) + 0 * (a + 1) ≤ 1 * (a + 1) + 0 * (b + 1)
      rw [Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      exact Nat.succ_le_succ h
  have Q_sub_zero : ∀ (a : Q), Q.eq (Q.sub a Q.zero) a :=
    @fun a => Q_add_zero a
  have Q_zero_sub : ∀ (a : Q), Q.eq (Q.sub Q.zero a) (Q.neg a) :=
    @fun a => Q_zero_add (Q.neg a)
  have Q_neg_zero : Q.eq (Q.neg Q.zero) Q.zero :=
    Q_eq_refl _
  have Q_sub_add_cancel : ∀ (a b : Q), Q.eq (Q.add (Q.sub a b) b) a :=
    @fun a b => 
      Q_eq_trans (Q_add_assoc a (Q.neg b) b) (Q_eq_trans (Q_add_congr (Q_eq_refl a) (Q_neg_add b)) (Q_add_zero a))
  have Q_add_sub_cancel' : ∀ (b c : Q), Q.eq (Q.sub (Q.add b c) b) c :=
    @fun b c => 
      Q_eq_trans (Q_add_congr (Q_add_comm b c) (Q_eq_refl _)) (Q_eq_trans (Q_add_assoc c b (Q.neg b))
        (Q_eq_trans (Q_add_congr (Q_eq_refl c) (Q_add_neg b)) (Q_add_zero c)))
  have Q_le_of_sub_le : ∀ {a b c : Q} (h : Q.le (Q.sub a b) c), Q.le a (Q.add b c) :=
    @fun a b c h => 
      Q_le_congr (Q_sub_add_cancel a b) (Q_add_comm c b) (Q_add_le_add h (Q_le_refl b))
  have Q_sub_le_of_le : ∀ {a b c : Q} (h : Q.le a (Q.add b c)), Q.le (Q.sub a b) c :=
    @fun a b c h => 
      Q_le_congr (Q_eq_refl _) (Q_add_sub_cancel' b c) (Q_add_le_add h (Q_le_refl (Q.neg b)))
  have Q_chain4 : ∀ {a b c d e A B C D : Q} (h1 : Q.le a (Q.add b A)) (h2 : Q.le b (Q.add c B)) (h3 : Q.le c (Q.add d C)) (h4 : Q.le d (Q.add e D)), Q.le a (Q.add e (Q.add (Q.add A B) (Q.add C D))) :=
    @fun a b c d e A B C D h1 h2 h3 h4 => by
      have s1 : Q.le a (Q.add (Q.add (Q.add (Q.add e D) C) B) A) :=
        Q_le_trans h1 (Q_add_le_add (Q_le_trans h2 (Q_add_le_add (Q_le_trans h3 (Q_add_le_add h4 (Q_le_refl C)))
          (Q_le_refl B))) (Q_le_refl A))
      refine Q_le_congr (Q_eq_refl a) ?_ s1
      refine Q_eq_trans (Q_add_congr (Q_eq_trans (Q_add_congr (Q_add_assoc e D C) (Q_eq_refl B))
        (Q_add_assoc e (Q.add D C) B)) (Q_eq_refl A)) (Q_eq_trans (Q_add_assoc e _ A) (Q_add_congr (Q_eq_refl e) ?_))
      exact Q_eq_trans (Q_add_comm _ A) (Q_eq_trans (Q_add_congr (Q_eq_refl A) (Q_add_comm _ B))
        (Q_eq_trans (Q_eq_symm (Q_add_assoc A B _)) (Q_add_congr (Q_eq_refl _) (Q_add_comm D C))))
  have Q_mul_assoc : ∀ (x y z : Q), Q.eq (Q.mul (Q.mul x y) z) (Q.mul x (Q.mul y z)) :=
    @fun x y z => by
      apply Q_eq_of_num (Z_mul_assoc _ _ _)
      rw [Q_d_mul, Q_d_mul, Q_d_mul, Q_d_mul]
      exact N_mul_assoc _ _ _
  have Q_mul_one : ∀ (x : Q), Q.eq (Q.mul x Q.one) x :=
    @fun x => by
      show Z.eq (Z.scale (Z.mul x.num Z.one) x.d) (Z.scale x.num (Q.mul x Q.one).d)
      rw [Q_d_mul]
      exact Z_eq_trans (Z_scale_congr _ (Z_mul_one _)) (Z_scale_eq_of (Nat.mul_one x.d).symm)
  have Q_left_distrib : ∀ (x y z : Q), Q.eq (Q.mul x (Q.add y z)) (Q.add (Q.mul x y) (Q.mul x z)) :=
    @fun x y z => by
      show Z.eq (Z.scale (Z.mul x.num (Z.add (Z.scale y.num z.d) (Z.scale z.num y.d))) (Q.add (Q.mul x y) (Q.mul x z)).d)
        (Z.scale (Z.add (Z.scale (Z.mul x.num y.num) (Q.mul x z).d) (Z.scale (Z.mul x.num z.num) (Q.mul x y).d))
          (Q.mul x (Q.add y z)).d)
      rw [Q_d_add, Q_d_mul, Q_d_mul, Q_d_mul, Q_d_add]
      have hL : Z.eq (Z.mul x.num (Z.add (Z.scale y.num z.d) (Z.scale z.num y.d)))
          (Z.add (Z.scale (Z.mul x.num y.num) z.d) (Z.scale (Z.mul x.num z.num) y.d)) :=
        Z_eq_trans (Z_left_distrib _ _ _) (Z_add_congr (Z_mul_scale_right _ _ _) (Z_mul_scale_right _ _ _))
      have hR : Z.eq (Z.add (Z.scale (Z.mul x.num y.num) (x.d * z.d)) (Z.scale (Z.mul x.num z.num) (x.d * y.d)))
          (Z.scale (Z.add (Z.scale (Z.mul x.num y.num) z.d) (Z.scale (Z.mul x.num z.num) y.d)) x.d) :=
        Z_eq_trans (Z_add_congr
            (Z_eq_trans (Z_scale_eq_of (Nat.mul_comm _ _)) (Z_eq_symm (Z_scale_scale _ _ _)))
            (Z_eq_trans (Z_scale_eq_of (Nat.mul_comm _ _)) (Z_eq_symm (Z_scale_scale _ _ _))))
          (Z_eq_symm (Z_scale_add _ _ _))
      refine Z_eq_trans (Z_scale_congr _ hL) (Z_eq_trans ?_ (Z_scale_congr _ (Z_eq_symm hR)))
      refine Z_eq_trans ?_ (Z_eq_symm (Z_scale_scale _ _ _))
      apply Z_scale_eq_of
      rw [N_mul_assoc x.d y.d, N_mul_left_comm y.d x.d z.d]
  have Q_nonneg_num : ∀ {c : Q} (h : Q.le Q.zero c), Z.le Z.zero c.num :=
    @fun c h => by
      have h' : Z.le (Z.scale Z.zero c.d) (Z.scale c.num 1) := h
      exact Z_le_congr (Z_eq_of_parts (Nat.zero_mul _) (Nat.zero_mul _)) (Z_scale_one _) h'
  have Q_mul_le_mul_right : ∀ {a b c : Q} (hc : Q.le Q.zero c) (h : Q.le a b), Q.le (Q.mul a c) (Q.mul b c) :=
    @fun a b c hc h => by
      show Z.le (Z.scale (Z.mul a.num c.num) (Q.mul b c).d) (Z.scale (Z.mul b.num c.num) (Q.mul a c).d)
      rw [Q_d_mul, Q_d_mul]
      have h1 : Z.le (Z.mul (Z.scale a.num b.d) c.num) (Z.mul (Z.scale b.num a.d) c.num) :=
        Z_mul_le_mul_right (Q_nonneg_num hc) h
      have h2 := Z_scale_le c.d h1
      refine Z_le_congr ?_ ?_ h2
      · exact Z_eq_trans (Z_scale_congr _ (Z_mul_scale_left _ _ _)) (Z_scale_scale _ _ _)
      · exact Z_eq_trans (Z_scale_congr _ (Z_mul_scale_left _ _ _)) (Z_scale_scale _ _ _)
  have Q_mul_le_mul_left : ∀ {a b c : Q} (hc : Q.le Q.zero c) (h : Q.le a b), Q.le (Q.mul c a) (Q.mul c b) :=
    @fun a b c hc h => 
      Q_le_congr (Q_mul_comm a c) (Q_mul_comm b c) (Q_mul_le_mul_right hc h)
  have Q_mul_neg_neg : ∀ (a b : Q), Q.eq (Q.mul (Q.neg a) (Q.neg b)) (Q.mul a b) :=
    @fun a b => 
      Q_eq_of_num (Z_mul_neg_neg _ _) rfl
  have Q_neg_nonneg : ∀ {v : Q} (h : Q.le v Q.zero), Q.le Q.zero (Q.neg v) :=
    @fun v h => by
      show Z.le (Z.scale Z.zero v.d) (Z.scale (Z.neg v.num) 1)
      have h' : Z.le (Z.scale v.num 1) (Z.scale Z.zero v.d) := h
      exact Z_neg_le_neg h'
  have Q_mul_bound : ∀ {u v K w : Q} (hK : Q.le Q.zero K) (hu : Q.le u K) (hu' : Q.le (Q.neg u) K) (hv : Q.le v w) (hv' : Q.le (Q.neg v) w), Q.le (Q.mul u v) (Q.mul K w) :=
    @fun u v K w hK hu hu' hv hv' => by
      cases Q_le_total Q.zero v with
      | inl h0 => exact Q_le_trans (Q_mul_le_mul_right h0 hu) (Q_mul_le_mul_left hK hv)
      | inr h0 =>
        exact Q_le_congr (Q_mul_neg_neg u v) (Q_eq_refl _)
          (Q_le_trans (Q_mul_le_mul_right (Q_neg_nonneg h0) hu') (Q_mul_le_mul_left hK hv'))
  have Q_le_natBound : ∀ (q : Q), Q.le q (Q.over (q.num.p + q.num.n) 0) :=
    @fun q => by
      show q.num.p * 1 + 0 * q.d ≤ (q.num.p + q.num.n) * q.d + q.num.n * 1
      rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
      exact Nat.le_trans (Nat.le_add_right q.num.p q.num.n)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Q_d_pos q)) (Nat.le_add_right _ _))
  have Q_neg_le_natBound : ∀ (q : Q), Q.le (Q.neg q) (Q.over (q.num.p + q.num.n) 0) :=
    @fun q => by
      show q.num.n * 1 + 0 * q.d ≤ (q.num.p + q.num.n) * q.d + q.num.p * 1
      rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
      exact Nat.le_trans (Nat.le_add_left q.num.n q.num.p)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Q_d_pos q)) (Nat.le_add_right _ _))
  have Q_over_le : ∀ {a b : Nat} (h : a ≤ b), Q.le (Q.over a 0) (Q.over b 0) :=
    @fun a b h => by
      show a * 1 + 0 * 1 ≤ b * 1 + 0 * 1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 1 h) _
  have Q_scaled : ∀ (k m : Nat), Q.le (Q.mul (Q.over k 0) (Q.inv (2 * k * (m + 1)))) (Q.inv (2 * m + 1)) :=
    @fun k m => by
      show (k * 1 + 0 * 0) * (2 * m + 1 + 1) + 0 * (0 * (2 * k * (m + 1)) + 0 + 2 * k * (m + 1) + 1) ≤
        1 * (0 * (2 * k * (m + 1)) + 0 + 2 * k * (m + 1) + 1) + (k * 0 + 0 * 1) * (2 * m + 1 + 1)
      rw [Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_mul,
        Nat.add_zero, Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      rw [Nat.add_zero]
      show k * (2 * (m + 1)) ≤ 2 * k * (m + 1) + 1
      rw [N_mul_left_comm k 2 (m + 1), ← N_mul_assoc 2 k (m + 1)]
      exact Nat.le_succ _
  have Q_mul_neg_right : ∀ (u w : Q), Q.eq (Q.mul u (Q.neg w)) (Q.neg (Q.mul u w)) :=
    @fun u w => Q_eq_refl _
  have Q_neg_sub : ∀ (v w : Q), Q.eq (Q.neg (Q.sub v w)) (Q.sub w v) :=
    @fun v w => Q_add_comm (Q.neg v) w
  have Q_mul_sub : ∀ (u v w : Q), Q.eq (Q.mul u (Q.sub v w)) (Q.sub (Q.mul u v) (Q.mul u w)) :=
    @fun u v w => 
      Q_eq_trans (Q_left_distrib u v (Q.neg w)) (Q_add_congr (Q_eq_refl _) (Q_mul_neg_right u w))
  have Q_product_split : ∀ (a b c d : Q), Q.eq (Q.sub (Q.mul a b) (Q.mul c d)) (Q.add (Q.mul a (Q.sub b d)) (Q.mul d (Q.sub a c))) :=
    @fun a b c d => 
      Q_eq_symm (Q_eq_trans (Q_add_congr (Q_mul_sub a b d) (Q_eq_trans (Q_mul_sub d a c)
        (Q_add_congr (Q_mul_comm d a) (Q_neg_congr (Q_mul_comm d c))))) (Q_telescope _ _ _))
  have Q_neg_split : ∀ (a b : Q), Q.eq (Q.neg b) (Q.add (Q.sub a b) (Q.neg a)) :=
    @fun a b => 
      Q_eq_symm (Q_eq_trans (Q_add_congr (Q_add_comm a (Q.neg b)) (Q_eq_refl _))
        (Q_eq_trans (Q_add_assoc _ _ _) (Q_eq_trans (Q_add_congr (Q_eq_refl _) (Q_add_neg a)) (Q_add_zero _))))
  have Q_zero_le_of : ∀ {x : Q} (h : x.num.n = 0), Q.le Q.zero x :=
    @fun x h => by
      show 0 * x.d + x.num.n * 1 ≤ x.num.p * 1 + 0 * x.d
      rw [h, Nat.zero_mul, Nat.zero_mul]
      exact Nat.zero_le _
  have Q_over_nonneg : ∀ (k m : Nat), Q.le Q.zero (Q.over k m) :=
    @fun k m => Q_zero_le_of rfl
  have Q_sub_self : ∀ (x : Q), Q.eq (Q.sub x x) Q.zero :=
    @fun x => Q_add_neg x
  have Q_sub_eq_zero_of : ∀ {a b : Q} (e : Q.eq a b), Q.eq (Q.sub a b) Q.zero :=
    @fun a b e => 
      Q_eq_trans (Q_add_congr (Q_eq_refl a) (Q_neg_congr (Q_eq_symm e))) (Q_sub_self a)
  have Q_three : ∀ (a b c d : Q), Q.eq (Q.add (Q.add (Q.sub a b) (Q.sub c d)) (Q.sub b c)) (Q.sub a d) :=
    @fun a b c d => 
      Q_eq_trans (Q_add_assoc _ _ _) (Q_eq_trans (Q_add_congr (Q_eq_refl _)
        (Q_eq_trans (Q_add_comm _ _) (Q_telescope b c d))) (Q_telescope a b d))
  have Q_over_mul : ∀ (a b : Nat), Q.eq (Q.mul (Q.over a 0) (Q.over b 0)) (Q.over (a * b) 0) :=
    @fun a b => 
      Q_eq_of_num (show a * b + 0 * 0 + 0 = a * b + (a * 0 + 0 * b) by rw [Nat.zero_mul b]; exact rfl) rfl
  have Q_four_inv_le : ∀ {a b c d J : Nat} (ha : J ≤ a) (hb : J ≤ b) (hc : J ≤ c) (hd : J ≤ d), Q.le (Q.add (Q.add (Q.inv a) (Q.inv b)) (Q.add (Q.inv c) (Q.inv d))) (Q.w4 J) :=
    @fun a b c d J ha hb hc hd => 
      Q_add_le_add (Q_add_le_add (Q_inv_le ha) (Q_inv_le hb)) (Q_add_le_add (Q_inv_le hc) (Q_inv_le hd))
  have Q_kw4 : ∀ (k m : Nat), Q.le (Q.mul (Q.over k 0) (Q.w4 (2 * k * (m + 1)))) (Q.over 4 m) :=
    @fun k m => 
      have hm : m ≤ 2 * m + 1 := Nat.le_trans (Nat.le_add_right m m)
        (Nat.le_trans (Nat.le_of_eq (Nat.two_mul m).symm) (Nat.le_succ _))
      have s : Q.le (Q.mul (Q.over k 0) (Q.inv (2 * k * (m + 1)))) (Q.inv m) := Q_le_trans (Q_scaled k m) (Q_inv_le hm)
      Q_le_congr (Q_eq_symm (Q_eq_trans (Q_left_distrib _ _ _) (Q_add_congr (Q_left_distrib _ _ _) (Q_left_distrib _ _ _))))
        (Q_eq_trans (Q_add_congr (Q_over_add 1 1 m) (Q_over_add 1 1 m)) (Q_over_add 2 2 m))
        (Q_add_le_add (Q_add_le_add s s) (Q_add_le_add s s))
  have Q_abs_mul_le : ∀ {u v K L : Q} (hK : Q.le Q.zero K) (hu : Q.le u K) (hu' : Q.le (Q.neg u) K) (hv : Q.le v L) (hv' : Q.le (Q.neg v) L), Q.le (Q.mul u v) (Q.mul K L) ∧ Q.le (Q.neg (Q.mul u v)) (Q.mul K L) :=
    @fun u v K L hK hu hu' hv hv' => 
      ⟨Q_mul_bound hK hu hu' hv hv',
       Q_le_congr (Q_mul_neg_right u v) (Q_eq_refl _)
         (Q_mul_bound hK hu hu' hv' (Q_le_congr (Q_eq_symm (Q_neg_neg v)) (Q_eq_refl _) hv))⟩
  have Q_prod_diff : ∀ {a b c d K1 K2 w1 w2 : Q} (hK1 : Q.le Q.zero K1) (hK2 : Q.le Q.zero K2) (ha : Q.le a K1) (ha' : Q.le (Q.neg a) K1) (hd : Q.le d K2) (hd' : Q.le (Q.neg d) K2) (h1 : Q.le (Q.sub b d) w1) (h1' : Q.le (Q.neg (Q.sub b d)) w1) (h2 : Q.le (Q.sub a c) w2) (h2' : Q.le (Q.neg (Q.sub a c)) w2), Q.le (Q.sub (Q.mul a b) (Q.mul c d)) (Q.add (Q.mul K1 w1) (Q.mul K2 w2)) :=
    @fun a b c d K1 K2 w1 w2 hK1 hK2 ha ha' hd hd' h1 h1' h2 h2' => 
      Q_le_congr (Q_eq_symm (Q_product_split a b c d)) (Q_eq_refl _)
        (Q_add_le_add (Q_mul_bound hK1 ha ha' h1 h1') (Q_mul_bound hK2 hd hd' h2 h2'))
  have Q_recip_of_pos : ∀ {q : Q} (h : q.num.n < q.num.p), Q.recip q = ⟨⟨q.d, 0⟩, q.num.p - (q.num.n + 1)⟩ :=
    @fun q h => if_pos h
  have Q_recip_of_neg : ∀ {q : Q} (h : q.num.p < q.num.n), Q.recip q = ⟨⟨0, q.d⟩, q.num.n - (q.num.p + 1)⟩ :=
    @fun q h => 
      if_neg fun h' => Nat.lt_irrefl _ (Nat.lt_trans h h')
  have Q_eq_zero_of : ∀ {q : Q} (e : q.num.p = q.num.n), Q.eq q Q.zero :=
    @fun q e => by
      show q.num.p * 1 + 0 * q.d = 0 * q.d + q.num.n * 1
      rw [e]; exact Nat.add_comm _ _
  have Q_ne_zero_of_lt : ∀ {q : Q} (h : q.num.n < q.num.p), ¬ Q.eq q Q.zero :=
    @fun q h => fun e => by
      have e' : q.num.p * 1 + 0 * q.d = 0 * q.d + q.num.n * 1 := e
      rw [Nat.mul_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at e'
      rw [e'] at h; exact Nat.lt_irrefl _ h
  have Q_ne_zero_of_gt : ∀ {q : Q} (h : q.num.p < q.num.n), ¬ Q.eq q Q.zero :=
    @fun q h => fun e => by
      have e' : q.num.p * 1 + 0 * q.d = 0 * q.d + q.num.n * 1 := e
      rw [Nat.mul_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at e'
      rw [e'] at h; exact Nat.lt_irrefl _ h
  have Q_mul_recip_pos : ∀ {q : Q} (h : q.num.n < q.num.p), Q.eq (Q.mul q (Q.recip q)) Q.one :=
    @fun q h => by
      rw [Q_recip_of_pos h]
      obtain ⟨k, hk⟩ := Nat.le.dest h
      have hs : q.num.p - (q.num.n + 1) = k := by
        rw [← hk, Nat.add_comm (q.num.n + 1) k]; exact N_sub_cancel k (q.num.n + 1)
      show (q.num.p * q.d + q.num.n * 0) * 1 + 0 * (Q.mul q ⟨⟨q.d, 0⟩, q.num.p - (q.num.n + 1)⟩).d =
        1 * (Q.mul q ⟨⟨q.d, 0⟩, q.num.p - (q.num.n + 1)⟩).d + (q.num.p * 0 + q.num.n * q.d) * 1
      rw [Q_d_mul]
      show (q.num.p * q.d + q.num.n * 0) * 1 + 0 * (q.d * (q.num.p - (q.num.n + 1) + 1)) =
        1 * (q.d * (q.num.p - (q.num.n + 1) + 1)) + (q.num.p * 0 + q.num.n * q.d) * 1
      rw [hs, ← hk]
      exact N_recip_pos_nat q.num.n k q.d
  have Q_mul_recip_neg : ∀ {q : Q} (h : q.num.p < q.num.n), Q.eq (Q.mul q (Q.recip q)) Q.one :=
    @fun q h => by
      rw [Q_recip_of_neg h]
      obtain ⟨k, hk⟩ := Nat.le.dest h
      have hs : q.num.n - (q.num.p + 1) = k := by
        rw [← hk, Nat.add_comm (q.num.p + 1) k]; exact N_sub_cancel k (q.num.p + 1)
      show (q.num.p * 0 + q.num.n * q.d) * 1 + 0 * (Q.mul q ⟨⟨0, q.d⟩, q.num.n - (q.num.p + 1)⟩).d =
        1 * (Q.mul q ⟨⟨0, q.d⟩, q.num.n - (q.num.p + 1)⟩).d + (q.num.p * q.d + q.num.n * 0) * 1
      rw [Q_d_mul]
      show (q.num.p * 0 + q.num.n * q.d) * 1 + 0 * (q.d * (q.num.n - (q.num.p + 1) + 1)) =
        1 * (q.d * (q.num.n - (q.num.p + 1) + 1)) + (q.num.p * q.d + q.num.n * 0) * 1
      rw [hs, ← hk]
      exact N_recip_neg_nat q.num.p k q.d
  have Q_mul_recip : ∀ {q : Q} (hq : ¬ Q.eq q Q.zero), Q.eq (Q.mul q (Q.recip q)) Q.one :=
    @fun q hq => 
      match Nat.lt_or_ge q.num.n q.num.p with
      | .inl h => Q_mul_recip_pos h
      | .inr h => Q_mul_recip_neg (Nat.lt_of_le_of_ne h fun e => hq (Q_eq_zero_of e))
  have Q_one_mul : ∀ (x : Q), Q.eq (Q.mul Q.one x) x :=
    @fun x => Q_eq_trans (Q_mul_comm Q.one x) (Q_mul_one x)
  have Q_div_mul_cancel : ∀ (x : Q) {y : Q} (hy : ¬ Q.eq y Q.zero), Q.eq (Q.mul (Q.div x y) y) x :=
    @fun x y hy => 
      Q_eq_trans (Q_mul_assoc x (Q.recip y) y)
        (Q_eq_trans (Q_mul_congr (Q_eq_refl x) (Q_eq_trans (Q_mul_comm _ _) (Q_mul_recip hy))) (Q_mul_one x))
  have Q_mul_div_cancel : ∀ (x : Q) {y : Q} (hy : ¬ Q.eq y Q.zero), Q.eq (Q.div (Q.mul x y) y) x :=
    @fun x y hy => 
      Q_eq_trans (Q_mul_assoc x y (Q.recip y)) (Q_eq_trans (Q_mul_congr (Q_eq_refl x) (Q_mul_recip hy)) (Q_mul_one x))
  have Q_recip_unique : ∀ {q r : Q} (hq : ¬ Q.eq q Q.zero) (h : Q.eq (Q.mul q r) Q.one), Q.eq r (Q.recip q) :=
    @fun q r hq h => 
      Q_eq_trans (Q_eq_symm (Q_mul_one r)) (Q_eq_trans (Q_mul_congr (Q_eq_refl r) (Q_eq_symm (Q_mul_recip hq)))
        (Q_eq_trans (Q_eq_symm (Q_mul_assoc r q (Q.recip q))) (Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_mul_comm r q) h)
          (Q_eq_refl _)) (Q_one_mul _))))
  have Q_recip_congr : ∀ {q q' : Q} (hq' : ¬ Q.eq q' Q.zero) (hq : ¬ Q.eq q Q.zero) (e : Q.eq q q'), Q.eq (Q.recip q) (Q.recip q') :=
    @fun q q' hq' hq e => 
      Q_recip_unique hq' (Q_eq_trans (Q_mul_congr (Q_eq_symm e) (Q_eq_refl _)) (Q_mul_recip hq))
  have Q_neg_mul : ∀ (a b : Q), Q.eq (Q.mul (Q.neg a) b) (Q.neg (Q.mul a b)) :=
    @fun a b => 
      Q_eq_trans (Q_mul_comm _ _) (Q_eq_trans (Q_mul_neg_right b a) (Q_neg_congr (Q_mul_comm b a)))
  have Q_sub_congr : ∀ {a a' b b' : Q} (ha : Q.eq a a') (hb : Q.eq b b'), Q.eq (Q.sub a b) (Q.sub a' b') :=
    @fun a a' b b' ha hb => 
      Q_add_congr ha (Q_neg_congr hb)
  have Q_sub_mul : ∀ (v w u : Q), Q.eq (Q.mul (Q.sub v w) u) (Q.sub (Q.mul v u) (Q.mul w u)) :=
    @fun v w u => 
      Q_eq_trans (Q_mul_comm _ _) (Q_eq_trans (Q_mul_sub u v w) (Q_sub_congr (Q_mul_comm u v) (Q_mul_comm u w)))
  have Q_recip_sub : ∀ {u v : Q} (hu : ¬ Q.eq u Q.zero) (hv : ¬ Q.eq v Q.zero), Q.eq (Q.sub (Q.recip u) (Q.recip v)) (Q.mul (Q.sub v u) (Q.mul (Q.recip u) (Q.recip v))) :=
    @fun u v hu hv => 
      Q_eq_symm (Q_eq_trans (Q_sub_mul _ _ _) (Q_sub_congr
        (Q_eq_trans (Q_mul_congr (Q_eq_refl v) (Q_mul_comm _ _)) (Q_eq_trans (Q_eq_symm (Q_mul_assoc _ _ _))
          (Q_eq_trans (Q_mul_congr (Q_mul_recip hv) (Q_eq_refl _)) (Q_one_mul _))))
        (Q_eq_trans (Q_eq_symm (Q_mul_assoc _ _ _)) (Q_eq_trans (Q_mul_congr (Q_mul_recip hu) (Q_eq_refl _))
          (Q_one_mul _)))))
  have Q_le_of_add_le_add_right : ∀ {a b c : Q} (h : Q.le (Q.add a c) (Q.add b c)), Q.le a b :=
    @fun a b c h => 
      have cancel : ∀ x, Q.eq (Q.add (Q.add x c) (Q.neg c)) x := fun x =>
        Q_eq_trans (Q_add_assoc _ _ _) (Q_eq_trans (Q_add_congr (Q_eq_refl _) (Q_add_neg c)) (Q_add_zero x))
      Q_le_congr (cancel a) (cancel b) (Q_add_le_add_left (Q.neg c) h)
  have Q_neg_nonpos : ∀ {a : Q} (h : Q.le Q.zero a), Q.le (Q.neg a) Q.zero :=
    @fun a h => 
      Q_le_congr (Q_zero_add (Q.neg a)) (Q_add_neg a) (Q_add_le_add_left (Q.neg a) h)
  have Q_recip_nonneg : ∀ {u : Q} (h : u.num.n < u.num.p), Q.le Q.zero (Q.recip u) :=
    @fun u h => by
      rw [Q_recip_of_pos h]; exact Q_zero_le_of rfl
  have Q_pos_of_le_inv : ∀ {N : Nat} {u : Q} (h : Q.le (Q.inv N) u), u.num.n < u.num.p :=
    @fun N u h => 
      match Nat.lt_or_ge u.num.n u.num.p with
      | .inl hl => hl
      | .inr hg => by
        have h' : 1 * u.d + u.num.n * (N + 1) ≤ u.num.p * (N + 1) + 0 * u.d := h
        rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h'
        have h2 : u.num.n * (N + 1) + 1 ≤ u.d + u.num.n * (N + 1) := by
          rw [Nat.add_comm u.d]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
        exact (Nat.lt_irrefl _ (Nat.le_trans h2 (Nat.le_trans h' (Nat.mul_le_mul_right (N + 1) hg)))).elim
  have Q_inv_mul_over : ∀ (N : Nat), Q.eq (Q.mul (Q.inv N) (Q.over (N + 1) 0)) Q.one :=
    @fun N => by
      show (1 * (N + 1)) * 1 + 0 * (0 + N + 1) = 1 * (0 + N + 1) + (0 + 0 * (N + 1)) * 1
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_mul, Nat.zero_mul]
      exact congrArg (· + 0) (Nat.mul_one _)
  have Q_recip_le : ∀ {N : Nat} {u : Q} (h : Q.le (Q.inv N) u), Q.le (Q.recip u) (Q.over (N + 1) 0) :=
    @fun N u h => 
      have hq : ¬ Q.eq u Q.zero := Q_ne_zero_of_lt (Q_pos_of_le_inv h)
      Q_le_congr (Q_mul_one _)
        (Q_eq_trans (Q_eq_symm (Q_mul_assoc _ u _)) (Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_mul_comm _ u)
          (Q_mul_recip hq)) (Q_eq_refl _)) (Q_one_mul _)))
        (Q_mul_le_mul_left (Q_recip_nonneg (Q_pos_of_le_inv h))
          (Q_le_trans (Q_le_of_eq (Q_eq_symm (Q_inv_mul_over N))) (Q_mul_le_mul_right (Q_over_nonneg _ _) h)))
  have Q_neg_recip_le : ∀ {N : Nat} {u : Q} (h : Q.le (Q.inv N) u), Q.le (Q.neg (Q.recip u)) (Q.over (N + 1) 0) :=
    @fun N u h => 
      Q_le_trans (Q_neg_nonpos (Q_recip_nonneg (Q_pos_of_le_inv h))) (Q_over_nonneg _ _)
  have Q_scaled_sq : ∀ (K n N : Nat), Q.le (Q.mul (Q.over K 0) (Q.inv ((n + 1) * K + N))) (Q.inv n) :=
    @fun K n N => by
      show (K * 1) * (n + 1) + 0 * (0 * ((n + 1) * K + N) + ((n + 1) * K + N) + 1) ≤
        1 * (0 * ((n + 1) * K + N) + ((n + 1) * K + N) + 1) + 0 * (n + 1)
      rw [Nat.mul_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.zero_add,
        Nat.one_mul, Nat.mul_comm K]
      exact Nat.le_trans (Nat.le_add_right _ N) (Nat.le_succ _)
  have Q_mul_left_comm : ∀ (a b c : Q), Q.eq (Q.mul a (Q.mul b c)) (Q.mul b (Q.mul a c)) :=
    @fun a b c => 
      Q_eq_trans (Q_eq_symm (Q_mul_assoc a b c)) (Q_eq_trans (Q_mul_congr (Q_mul_comm a b) (Q_eq_refl c)) (Q_mul_assoc b a c))
  have Q_right_distrib : ∀ (a b c : Q), Q.eq (Q.mul (Q.add a b) c) (Q.add (Q.mul a c) (Q.mul b c)) :=
    @fun a b c => 
      Q_eq_trans (Q_mul_comm _ _) (Q_eq_trans (Q_left_distrib c a b) (Q_add_congr (Q_mul_comm c a) (Q_mul_comm c b)))
  have Q_mul_zero : ∀ (x : Q), Q.eq (Q.mul x Q.zero) Q.zero :=
    @fun x => by
      show (x.num.p * 0 + x.num.n * 0) * 1 + 0 * (Q.mul x Q.zero).d = 0 * (Q.mul x Q.zero).d + (x.num.p * 0 + x.num.n * 0) * 1
      exact Nat.add_comm _ _
  have Q_zero_mul : ∀ (x : Q), Q.eq (Q.mul Q.zero x) Q.zero :=
    @fun x => Q_eq_trans (Q_mul_comm _ _) (Q_mul_zero x)
  have Q_swap3 : ∀ (A B C D : Q), Q.eq (Q.add (Q.add A B) (Q.add C D)) (Q.add (Q.add A C) (Q.add D B)) :=
    @fun A B C D => 
      Q_eq_trans (Q_swap_mid A B C D) (Q_add_congr (Q_eq_refl _) (Q_add_comm B D))
  have Q_one_ne_zero : ¬ Q.eq Q.one Q.zero :=
    by decide
  have Q_recip_ne_zero : ∀ {q : Q} (hq : ¬ Q.eq q Q.zero), ¬ Q.eq (Q.recip q) Q.zero :=
    @fun q hq => fun h =>
      Q_one_ne_zero (Q_eq_trans (Q_eq_symm (Q_mul_recip hq)) (Q_eq_trans (Q_mul_congr (Q_eq_refl q) h) (Q_mul_zero q)))
  have Q_recip_recip : ∀ {q : Q} (hq : ¬ Q.eq q Q.zero), Q.eq (Q.recip (Q.recip q)) q :=
    @fun q hq => 
      Q_eq_symm (Q_recip_unique (Q_recip_ne_zero hq) (Q_eq_trans (Q_mul_comm _ _) (Q_mul_recip hq)))
  have Alg_zero_add : ∀ {α : Type} (R : Alg.CR α) (x : α), R.eq (R.add R.zero x) x :=
    @fun α R x => R.eq_trans (R.add_comm _ _) (R.add_zero x)
  have Alg_add_left_comm : ∀ {α : Type} (R : Alg.CR α) (a b c : α), R.eq (R.add a (R.add b c)) (R.add b (R.add a c)) :=
    @fun α R a b c => 
      R.eq_trans (R.eq_symm (R.add_assoc a b c))
        (R.eq_trans (R.add_congr (R.add_comm a b) (R.eq_refl c)) (R.add_assoc b a c))
  have Alg_neg_unique : ∀ {α : Type} (R : Alg.CR α) {x y : α} (h : R.eq (R.add x y) R.zero), R.eq y (R.neg x) :=
    @fun α R x y h => 
      R.eq_trans (R.eq_symm (R.add_zero y))
        (R.eq_trans (R.add_congr (R.eq_refl y) (R.eq_symm (R.add_neg x)))
          (R.eq_trans (R.eq_symm (R.add_assoc y x (R.neg x)))
            (R.eq_trans (R.add_congr (R.eq_trans (R.add_comm y x) h) (R.eq_refl _)) (Alg_zero_add R _))))
  have Alg_cancel_zero : ∀ {α : Type} (R : Alg.CR α) {a b : α} (h : R.eq (R.add a b) a), R.eq b R.zero :=
    @fun α R a b h => 
      R.eq_trans (R.eq_symm (R.add_zero b))
        (R.eq_trans (R.add_congr (R.eq_refl b) (R.eq_symm (R.add_neg a)))
          (R.eq_trans (R.eq_symm (R.add_assoc b a (R.neg a)))
            (R.eq_trans (R.add_congr (R.eq_trans (R.add_comm b a) h) (R.eq_refl _)) (R.add_neg a))))
  have Alg_mul_zero : ∀ {α : Type} (R : Alg.CR α) (x : α), R.eq (R.mul x R.zero) R.zero :=
    @fun α R x => 
      Alg_cancel_zero R (R.eq_trans (R.eq_symm (R.left_distrib x R.zero R.zero)) (R.mul_congr (R.eq_refl x) (R.add_zero _)))
  have Alg_zero_mul : ∀ {α : Type} (R : Alg.CR α) (x : α), R.eq (R.mul R.zero x) R.zero :=
    @fun α R x => R.eq_trans (R.mul_comm _ _) (Alg_mul_zero R x)
  have Alg_one_mul : ∀ {α : Type} (R : Alg.CR α) (x : α), R.eq (R.mul R.one x) x :=
    @fun α R x => R.eq_trans (R.mul_comm _ _) (R.mul_one x)
  have Alg_right_distrib : ∀ {α : Type} (R : Alg.CR α) (a b c : α), R.eq (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c)) :=
    @fun α R a b c => 
      R.eq_trans (R.mul_comm _ _) (R.eq_trans (R.left_distrib c a b) (R.add_congr (R.mul_comm c a) (R.mul_comm c b)))
  have Alg_mul_left_comm : ∀ {α : Type} (R : Alg.CR α) (a b c : α), R.eq (R.mul a (R.mul b c)) (R.mul b (R.mul a c)) :=
    @fun α R a b c => 
      R.eq_trans (R.eq_symm (R.mul_assoc a b c))
        (R.eq_trans (R.mul_congr (R.mul_comm a b) (R.eq_refl c)) (R.mul_assoc b a c))
  have Alg_mul4 : ∀ {α : Type} (R : Alg.CR α) (a b c d : α), R.eq (R.mul (R.mul a b) (R.mul c d)) (R.mul (R.mul a c) (R.mul b d)) :=
    @fun α R a b c d => 
      R.eq_trans (R.mul_assoc a b (R.mul c d))
        (R.eq_trans (R.mul_congr (R.eq_refl a) (Alg_mul_left_comm R b c d)) (R.eq_symm (R.mul_assoc a c (R.mul b d))))
  have Alg_neg_mul : ∀ {α : Type} (R : Alg.CR α) (a b : α), R.eq (R.mul (R.neg a) b) (R.neg (R.mul a b)) :=
    @fun α R a b => 
      Alg_neg_unique R (R.eq_trans (R.eq_symm (Alg_right_distrib R a (R.neg a) b))
        (R.eq_trans (R.mul_congr (R.add_neg a) (R.eq_refl b)) (Alg_zero_mul R b)))
  have Alg_neg_add_distrib : ∀ {α : Type} (R : Alg.CR α) (a b : α), R.eq (R.neg (R.add a b)) (R.add (R.neg a) (R.neg b)) :=
    @fun α R a b => 
      R.eq_symm (Alg_neg_unique R (R.eq_trans (R.add_assoc a b _)
        (R.eq_trans (R.add_congr (R.eq_refl a) (Alg_add_left_comm R b (R.neg a) (R.neg b)))
          (R.eq_trans (R.eq_symm (R.add_assoc a (R.neg a) _))
            (R.eq_trans (R.add_congr (R.add_neg a) (R.add_neg b)) (R.add_zero _))))))
  have Alg_neg_zero : ∀ {α : Type} (R : Alg.CR α), R.eq (R.neg R.zero) R.zero :=
    @fun α R => R.eq_symm (Alg_neg_unique R (R.add_zero R.zero))
  have Alg_eq_of_sub : ∀ {α : Type} (R : Alg.CR α) {x y : α} (h : R.eq (R.add x (R.neg y)) R.zero), R.eq x y :=
    @fun α R x y h => 
      R.eq_trans (R.eq_symm (R.add_zero x))
        (R.eq_trans (R.add_congr (R.eq_refl x) (R.eq_symm (R.eq_trans (R.add_comm (R.neg y) y) (R.add_neg y))))
          (R.eq_trans (R.eq_symm (R.add_assoc x (R.neg y) y))
            (R.eq_trans (R.add_congr h (R.eq_refl y)) (Alg_zero_add R y))))
  have Alg_meq_eq : ∀ a b : List Nat, Alg.meq a b = true → a = b := by
    intro a
    induction a with
    | nil =>
      intro b h
      cases b with
      | nil => rfl
      | cons _ _ => exact Bool.noConfusion (show false = true from h)
    | cons i a ih =>
      intro b h
      cases b with
      | nil => exact Bool.noConfusion (show false = true from h)
      | cons j b =>
        have h' : (if i = j then Alg.meq a b else false) = true := h
        exact if hij : i = j then by
          rw [if_pos hij] at h'
          rw [hij, ih b h']
        else by
          rw [if_neg hij] at h'
          exact Bool.noConfusion h'
  have Alg_mIns_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (i : Nat) (m : List Nat), R.eq (Alg.evM R ρ (Alg.mIns i m)) (R.mul (Alg.get R ρ i) (Alg.evM R ρ m)) := by
    intro α R ρ i m
    induction m with
    | nil => exact R.eq_refl _
    | cons j m ih =>
      show R.eq (Alg.evM R ρ (if i ≤ j then i :: j :: m else j :: Alg.mIns i m)) (R.mul (Alg.get R ρ i) (R.mul (Alg.get R ρ j) (Alg.evM R ρ m)))
      exact if h : i ≤ j then by
        rw [if_pos h]; exact R.eq_refl _
      else by
        rw [if_neg h]
        exact R.eq_trans (R.mul_congr (R.eq_refl _) ih) (Alg_mul_left_comm R _ _ _)
  have Alg_mMul_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (a m : List Nat), R.eq (Alg.evM R ρ (Alg.mMul a m)) (R.mul (Alg.evM R ρ a) (Alg.evM R ρ m)) := by
    intro α R ρ a m
    induction a with
    | nil => exact R.eq_symm (Alg_one_mul R _)
    | cons i a ih => exact R.eq_trans (Alg_mIns_ev R ρ i (Alg.mMul a m)) (R.eq_trans (R.mul_congr (R.eq_refl _) ih) (R.eq_symm (R.mul_assoc _ _ _)))
  have Alg_pIns_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (t : Alg.T) (p : List Alg.T), R.eq (Alg.evP R ρ (Alg.pIns t p)) (R.add (R.mul (R.ofQ t.1) (Alg.evM R ρ t.2)) (Alg.evP R ρ p)) := by
    intro α R ρ t p
    induction p with
    | nil => exact R.eq_refl _
    | cons s p ih =>
      show R.eq (Alg.evP R ρ (if Alg.meq t.2 s.2 = true then (Q.add t.1 s.1, s.2) :: p
                else if Alg.mlt t.2 s.2 = true then t :: s :: p
                else s :: Alg.pIns t p)) (R.add (R.mul (R.ofQ t.1) (Alg.evM R ρ t.2)) (R.add (R.mul (R.ofQ s.1) (Alg.evM R ρ s.2)) (Alg.evP R ρ p)))
      exact if h1 : Alg.meq t.2 s.2 = true then by
        rw [if_pos h1, Alg_meq_eq _ _ h1]
        exact R.eq_trans (R.add_congr (R.eq_trans (R.mul_congr (R.ofQ_add t.1 s.1) (R.eq_refl _))
          (Alg_right_distrib R _ _ _)) (R.eq_refl _)) (R.add_assoc _ _ _)
      else if h2 : Alg.mlt t.2 s.2 = true then by
        rw [if_neg h1, if_pos h2]; exact R.eq_refl _
      else by
        rw [if_neg h1, if_neg h2]
        exact R.eq_trans (R.add_congr (R.eq_refl _) ih) (Alg_add_left_comm R _ _ _)
  have Alg_pAdd_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (p q : List Alg.T), R.eq (Alg.evP R ρ (Alg.pAdd p q)) (R.add (Alg.evP R ρ p) (Alg.evP R ρ q)) := by
    intro α R ρ p q
    induction p with
    | nil => exact R.eq_symm (Alg_zero_add R _)
    | cons t p ih => exact R.eq_trans (Alg_pIns_ev R ρ t (Alg.pAdd p q)) (R.eq_trans (R.add_congr (R.eq_refl _) ih) (R.eq_symm (R.add_assoc _ _ _)))
  have Alg_pNeg_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (p : List Alg.T), R.eq (Alg.evP R ρ (Alg.pNeg p)) (R.neg (Alg.evP R ρ p)) := by
    intro α R ρ p
    induction p with
    | nil => exact R.eq_symm (Alg_neg_zero R)
    | cons t p ih => exact R.eq_trans (R.add_congr (R.eq_trans (R.mul_congr (R.ofQ_neg t.1) (R.eq_refl _)) (Alg_neg_mul R _ _)) ih) (R.eq_symm (Alg_neg_add_distrib R _ _))
  have Alg_pMulT_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (t : Alg.T) (q : List Alg.T), R.eq (Alg.evP R ρ (Alg.pMulT t q)) (R.mul (R.mul (R.ofQ t.1) (Alg.evM R ρ t.2)) (Alg.evP R ρ q)) := by
    intro α R ρ t q
    induction q with
    | nil => exact R.eq_symm (Alg_mul_zero R _)
    | cons s q ih => exact R.eq_trans (R.add_congr (R.eq_trans (R.mul_congr (R.ofQ_mul t.1 s.1) (Alg_mMul_ev R ρ t.2 s.2)) (Alg_mul4 R _ _ _ _)) ih) (R.eq_symm (R.left_distrib _ _ _))
  have Alg_pMul_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (p q : List Alg.T), R.eq (Alg.evP R ρ (Alg.pMul p q)) (R.mul (Alg.evP R ρ p) (Alg.evP R ρ q)) := by
    intro α R ρ p q
    induction p with
    | nil => exact R.eq_symm (Alg_zero_mul R _)
    | cons t p ih => exact R.eq_trans (Alg_pAdd_ev R ρ _ _) (R.eq_trans (R.add_congr (Alg_pMulT_ev R ρ t q) ih) (R.eq_symm (Alg_right_distrib R _ _ _)))
  have Alg_nf_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (e : Alg.Ex), R.eq (Alg.evP R ρ (Alg.nf e)) (Alg.ev R ρ e) := by
    intro α R ρ e
    induction e with
    | v _ => exact R.eq_trans (R.add_zero _) (R.eq_trans (R.mul_congr R.ofQ_one (R.eq_refl _)) (R.eq_trans (Alg_one_mul R _) (R.mul_one _)))
    | c _ => exact R.eq_trans (R.add_zero _) (R.mul_one _)
    | add a b iha ihb => exact R.eq_trans (Alg_pAdd_ev R ρ _ _) (R.add_congr iha ihb)
    | mul a b iha ihb => exact R.eq_trans (Alg_pMul_ev R ρ _ _) (R.mul_congr iha ihb)
    | neg a iha => exact R.eq_trans (Alg_pNeg_ev R ρ _) (R.neg_congr iha)
    | sub a b iha ihb => exact R.eq_trans (Alg_pAdd_ev R ρ _ _) (R.add_congr iha (R.eq_trans (Alg_pNeg_ev R ρ _) (R.neg_congr ihb)))
  have Alg_pClean_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (p : List Alg.T), R.eq (Alg.evP R ρ (Alg.pClean p)) (Alg.evP R ρ p) := by
    intro α R ρ p
    induction p with
    | nil => exact R.eq_refl _
    | cons t p ih =>
      show R.eq (Alg.evP R ρ (if Q.eq t.1 Q.zero then Alg.pClean p else t :: Alg.pClean p)) (R.add (R.mul (R.ofQ t.1) (Alg.evM R ρ t.2)) (Alg.evP R ρ p))
      exact if h : Q.eq t.1 Q.zero then by
        rw [if_pos h]
        exact R.eq_trans ih (R.eq_symm (R.eq_trans
          (R.add_congr (R.eq_trans (R.mul_congr (R.eq_trans (R.ofQ_congr h) R.ofQ_zero) (R.eq_refl _)) (Alg_zero_mul R _))
            (R.eq_refl _)) (Alg_zero_add R _)))
      else by
        rw [if_neg h]
        exact R.add_congr (R.eq_refl _) ih
  have Alg_pEq_ev : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (p q : List Alg.T), Alg.pEq p q = true → R.eq (Alg.evP R ρ p) (Alg.evP R ρ q) := by
    intro α R ρ p
    induction p with
    | nil =>
      intro q h
      cases q with
      | nil => exact R.eq_refl _
      | cons _ _ => exact Bool.noConfusion (show false = true from h)
    | cons s p ih =>
      intro q h
      cases q with
      | nil => exact Bool.noConfusion (show false = true from h)
      | cons t q =>
        have h' : (if Q.eq s.1 t.1 then (if Alg.meq s.2 t.2 = true then Alg.pEq p q else false) else false) = true := h
        exact if hc : Q.eq s.1 t.1 then by
          rw [if_pos hc] at h'
          exact if hm : Alg.meq s.2 t.2 = true then by
            rw [if_pos hm] at h'
            show R.eq (R.add (R.mul (R.ofQ s.1) (Alg.evM R ρ s.2)) (Alg.evP R ρ p)) (R.add (R.mul (R.ofQ t.1) (Alg.evM R ρ t.2)) (Alg.evP R ρ q))
            rw [Alg_meq_eq _ _ hm]
            exact R.add_congr (R.mul_congr (R.ofQ_congr hc) (R.eq_refl _)) (ih q h')
          else by
            rw [if_neg hm] at h'
            exact Bool.noConfusion h'
        else by
          rw [if_neg hc] at h'
          exact Bool.noConfusion h'
  have Alg_prove : ∀ {α : Type} (R : Alg.CR α) (ρ : List α) (a b : Alg.Ex) (h : Alg.pEq (Alg.pClean (Alg.nf a)) (Alg.pClean (Alg.nf b)) = true), R.eq (Alg.ev R ρ a) (Alg.ev R ρ b) :=
    @fun α R ρ a b h => 
      R.eq_trans (R.eq_symm (Alg_nf_ev R ρ a))
        (R.eq_trans (R.eq_symm (Alg_pClean_ev R ρ _))
          (R.eq_trans (Alg_pEq_ev R ρ _ _ h) (R.eq_trans (Alg_pClean_ev R ρ _) (Alg_nf_ev R ρ b))))
  let QR : Alg.CR Q := { eq := Q.eq, add := Q.add, mul := Q.mul, neg := Q.neg, zero := Q.zero, one := Q.one, ofQ := fun q => q, eq_refl := Q_eq_refl, eq_symm := Q_eq_symm, eq_trans := Q_eq_trans, add_congr := Q_add_congr, mul_congr := Q_mul_congr, neg_congr := Q_neg_congr, add_comm := Q_add_comm, add_assoc := Q_add_assoc, add_zero := Q_add_zero, add_neg := Q_add_neg, mul_comm := Q_mul_comm, mul_assoc := Q_mul_assoc, mul_one := Q_mul_one, left_distrib := Q_left_distrib, ofQ_congr := fun h => h, ofQ_add := fun _ _ => Q_eq_refl _, ofQ_mul := fun _ _ => Q_eq_refl _, ofQ_neg := fun _ => Q_eq_refl _, ofQ_zero := Q_eq_refl _, ofQ_one := Q_eq_refl _ }
  have Alg_proveQ : ∀ (ρ : List Q) (a b : Alg.Ex) (h : Alg.pEq (Alg.pClean (Alg.nf a)) (Alg.pClean (Alg.nf b)) = true), Q.eq (Alg.ev QR ρ a) (Alg.ev QR ρ b) :=
    @fun ρ a b h => Alg_prove QR ρ a b h
  have evQ_eq : ∀ (ρ : List Q) (e : Alg.Ex), evQ ρ e = Alg.ev QR ρ e := by
    intro ρ e
    induction e with
    | v i =>
      show ρ.getD i Q.zero = Alg.get QR ρ i
      induction ρ generalizing i with
      | nil => cases i <;> rfl
      | cons x xs ih => cases i with
        | zero => rfl
        | succ n => exact ih n
    | c q => rfl
    | add a b iha ihb => exact (congrArg (fun t => Q.add t (evQ ρ b)) iha).trans (congrArg (Q.add _) ihb)
    | mul a b iha ihb => exact (congrArg (fun t => Q.mul t (evQ ρ b)) iha).trans (congrArg (Q.mul _) ihb)
    | neg a iha => exact congrArg Q.neg iha
    | sub a b iha ihb => exact (congrArg (fun t => Q.sub t (evQ ρ b)) iha).trans (congrArg (Q.sub _) ihb)
  have pqQ : ∀ (ρ : List Q) (a b : Alg.Ex), Alg.pEq (Alg.pClean (Alg.nf a)) (Alg.pClean (Alg.nf b)) = true →
      Q.eq (evQ ρ a) (evQ ρ b) := fun ρ a b h => (evQ_eq ρ a) ▸ (evQ_eq ρ b) ▸ Alg_proveQ ρ a b h
  have hv : ∀ n, sgn n = 1 ∨ sgn n = -1 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ k ih =>
      cases ih with
      | inl h => exact Or.inr (congrArg (fun x => -x) h)
      | inr h => exact Or.inl ((congrArg (fun x => -x) h).trans (by decide))
  have s1b : ∀ p q : Pt, Q.eq (dlt p q q) Q.zero ∧ Q.eq (dlt p p q) Q.zero ∧ Q.eq (dlt p q p) Q.zero :=
    fun p q =>
      ⟨(have h := (Alg_proveQ [p.x, p.y, q.x, q.y]
          (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 2) (.v 0))))
          (.c Q.zero) rfl); h),
       (have h := (Alg_proveQ [p.x, p.y, q.x, q.y]
          (.sub (.mul (.sub (.v 0) (.v 0)) (.sub (.v 3) (.v 1))) (.mul (.sub (.v 1) (.v 1)) (.sub (.v 2) (.v 0))))
          (.c Q.zero) rfl); h),
       (have h := (Alg_proveQ [p.x, p.y, q.x, q.y]
          (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 1) (.v 1))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 0) (.v 0))))
          (.c Q.zero) rfl); h)⟩
  have s1 : Q.eq (dlt pA pA pA) Q.zero ∧
      (∀ p q : Pt, Q.eq (dlt p q q) Q.zero ∧ Q.eq (dlt p p q) Q.zero ∧ Q.eq (dlt p q p) Q.zero) ∧
      Q.eq (Q.mul (dlt pA pB pC) (dlt pA pB pC)) (Q.mul (d2 pA pB) (d2 pA pB)) ∧ ¬ Q.eq (area2 pA pB pC) Q.zero :=
    ⟨by decide, s1b, by decide, by decide⟩
  have med : ∀ t : Q, Pt.eq (onMed pA pMa t) ⟨Q.sub (qi 2) (Q.mul (qi 3) t), Q.zero⟩ ∧
      Pt.eq (onMed pB pMb t) ⟨Q.zero, Q.sub (qi 2) (Q.mul (qi 3) t)⟩ ∧
      Pt.eq (onMed pC pMc t) ⟨Q.sub (Q.mul (qi 3) t) (qi 2), Q.sub (Q.mul (qi 3) t) (qi 2)⟩ :=
    fun t =>
      ⟨⟨(have h := (Alg_proveQ [t] (.add (.c (qi 2)) (.mul (.v 0) (.sub (.c pMa.x) (.c (qi 2)))))
          (.sub (.c (qi 2)) (.mul (.c (qi 3)) (.v 0))) rfl); h),
        (have h := (Alg_proveQ [t] (.add (.c (qi 0)) (.mul (.v 0) (.sub (.c pMa.y) (.c (qi 0))))) (.c Q.zero) rfl); h)⟩,
       ⟨(have h := (Alg_proveQ [t] (.add (.c (qi 0)) (.mul (.v 0) (.sub (.c pMb.x) (.c (qi 0))))) (.c Q.zero) rfl); h),
        (have h := (Alg_proveQ [t] (.add (.c (qi 2)) (.mul (.v 0) (.sub (.c pMb.y) (.c (qi 2)))))
          (.sub (.c (qi 2)) (.mul (.c (qi 3)) (.v 0))) rfl); h)⟩,
       ⟨(have h := (Alg_proveQ [t] (.add (.c pC.x) (.mul (.v 0) (.sub (.c pMc.x) (.c pC.x))))
          (.sub (.mul (.c (qi 3)) (.v 0)) (.c (qi 2))) rfl); h),
        (have h := (Alg_proveQ [t] (.add (.c pC.y) (.mul (.v 0) (.sub (.c pMc.y) (.c pC.y))))
          (.sub (.mul (.c (qi 3)) (.v 0)) (.c (qi 2))) rfl); h)⟩⟩
  have s2 : (Q.eq (d2 pA pB) (d2 pB pC) ∧ Q.eq (d2 pB pC) (d2 pC pA) ∧ Q.eq (d2 pC pA) (d2 pA pB)) ∧
      (Pt.eq pMa (pt (-1) 0) ∧ Pt.eq pMb (pt 0 (-1)) ∧ Pt.eq pMc (pt 1 1)) ∧
      (∀ t : Q, Pt.eq (onMed pA pMa t) ⟨Q.sub (qi 2) (Q.mul (qi 3) t), Q.zero⟩ ∧
        Pt.eq (onMed pB pMb t) ⟨Q.zero, Q.sub (qi 2) (Q.mul (qi 3) t)⟩ ∧
        Pt.eq (onMed pC pMc t) ⟨Q.sub (Q.mul (qi 3) t) (qi 2), Q.sub (Q.mul (qi 3) t) (qi 2)⟩) ∧
      (Pt.eq pO (pt 0 0) ∧ Pt.eq (cross pB pMb pC pMc) pO ∧ Pt.eq (cross pC pMc pA pMa) pO) ∧
      (propB [d2 pA pB, d2 pA pMa, d2 pO pA, d2 pO pMa] [12, 9, 4, 1] = true ∧
        propB [d2 pB pC, d2 pB pMb, d2 pO pB, d2 pO pMb] [12, 9, 4, 1] = true ∧
        propB [d2 pC pA, d2 pC pMc, d2 pO pC, d2 pO pMc] [12, 9, 4, 1] = true) ∧
      Q.eq (d2 pO pA) (Q.mul (qi 4) (d2 pO pMa)) :=
    ⟨by decide, by decide, med, by decide, by decide, by decide⟩
  have s3 : (∀ i j : Fin 7, Q.eq (Q.mul (d2 (loc i) (loc j)) (qi 12)) (Q.mul (d2 pA pB) (qi (tbl i j)))) ∧
      (∀ i : Fin 7, Pt.eq (loc i) (fixedBy i)) ∧ (∀ i : Fin 7, Q.eq (xi i) Q.zero) := ⟨by decide, by decide, by decide⟩
  have keep : ∀ p q : Pt, Q.eq (d2 (turn p) (turn q)) (d2 p q) := fun p q =>
    (have h := (Alg_proveQ [p.x, p.y, q.x, q.y]
      (.add (.sub (.mul (.sub (.neg (.v 3)) (.neg (.v 1))) (.sub (.neg (.v 3)) (.neg (.v 1))))
          (.mul (.sub (.neg (.v 3)) (.neg (.v 1))) (.sub (.sub (.v 2) (.v 3)) (.sub (.v 0) (.v 1)))))
        (.mul (.sub (.sub (.v 2) (.v 3)) (.sub (.v 0) (.v 1))) (.sub (.sub (.v 2) (.v 3)) (.sub (.v 0) (.v 1)))))
      (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1))))
        (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))) rfl); h)
  have three : ∀ p : Pt, Pt.eq (turn (turn (turn p))) p := fun p =>
    ⟨(have h := (Alg_proveQ [p.x, p.y] (.neg (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.v 0) rfl); h),
     (have h := (Alg_proveQ [p.x, p.y] (.sub (.neg (.sub (.v 0) (.v 1))) (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.v 1) rfl); h)⟩
  have s4 : (∀ p q : Pt, Q.eq (d2 (turn p) (turn q)) (d2 p q)) ∧
      (Pt.eq (turn pA) pB ∧ Pt.eq (turn pB) pC ∧ Pt.eq (turn pC) pA ∧
        Pt.eq (turn pMa) pMb ∧ Pt.eq (turn pMb) pMc ∧ Pt.eq (turn pMc) pMa ∧ Pt.eq (turn pO) pO) ∧
      (∀ p : Pt, Pt.eq (turn (turn (turn p))) p) ∧
      (Q.eq (d2 pO (turn pA)) (d2 pO pA) ∧ Q.eq (d2 pO (turn (turn pA))) (d2 pO pA) ∧
        Q.eq (d2 pO (turn pMa)) (d2 pO pMa) ∧ Q.eq (d2 pO (turn (turn pMa))) (d2 pO pMa)) ∧
      Q.eq (Q.sub (Q.mul Q.one Q.one) (Q.mul (qf (-1) 2) (qf (-1) 2))) (qf 3 4) ∧
      Q.eq (Q.mul (qi 4) (area2 pA pB pC)) (Q.mul (d2 pA pB) (d2 pA pMa)) ∧
      (Q.eq (Q.mul (qi 4) (dlt pA pMc pMb)) (dlt pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pA pMc pMb)) (area2 pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pMc pB pMa)) (area2 pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pMb pMa pC)) (area2 pA pB pC) ∧
        Q.eq (Q.mul (qi 16) (area2 pMa pMb pMc)) (area2 pA pB pC)) :=
    ⟨keep, by decide, three, by decide, by decide, by decide, by decide⟩
  have lvl : (∀ n, ∀ i j : Fin 7, lsq (lsub (seven n i) (seven n j)) = 4 * tbl i j) ∧
      (∀ n, ladd (corner n 2) (corner n 3) = corner (n + 1) 1 ∧
        ladd (corner n 3) (corner n 1) = corner (n + 1) 2 ∧
        ladd (corner n 1) (corner n 2) = corner (n + 1) 3) ∧
      (∀ n, lsub (ladd (corner (n + 1) 2) (corner (n + 1) 3)) (corner (n + 1) 1) = lsc 2 (corner n 1) ∧
        lsub (ladd (corner (n + 1) 3) (corner (n + 1) 1)) (corner (n + 1) 2) = lsc 2 (corner n 2) ∧
        lsub (ladd (corner (n + 1) 1) (corner (n + 1) 2)) (corner (n + 1) 3) = lsc 2 (corner n 3)) ∧
      (∀ n, ∀ i : Fin 7, lrot (lrot (lrot (seven n i))) = seven n i) ∧
      (∀ n, ∀ i : Fin 7, lsq (lsub (seven n i) (lfix n i)) = 0) ∧ (∀ n, ∀ i : Fin 7, xiAt n i = 0) := by
    refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
    · unfold seven
      rcases hv n with h | h <;> rw [h] <;> decide
    · unfold corner
      rw [show sgn (n + 1) = -sgn n from rfl]
      rcases hv n with h | h <;> rw [h] <;> decide
    · unfold corner
      rw [show sgn (n + 1) = -sgn n from rfl]
      rcases hv n with h | h <;> rw [h] <;> decide
    · unfold seven
      rcases hv n with h | h <;> rw [h] <;> decide
    · unfold lfix seven corner
      rcases hv n with h | h <;> rw [h] <;> decide
    · unfold xiAt k7At seven
      rcases hv n with h | h <;> rw [h] <;> decide
  have s5 := And.intro (show Pt.eq pM (⟨qf 1 2, Q.zero⟩ : Pt) ∧ Pt.eq pN (⟨Q.zero, qf 1 2⟩ : Pt) ∧
        Pt.eq pP (⟨qf (-1) 2, qf (-1) 2⟩ : Pt) ∧
        Q.eq (Q.mul (qi 4) (d2 pO pM)) (d2 pO pMa) ∧ Q.eq (Q.mul (qi 4) (d2 pO pN)) (d2 pO pMb) ∧ Q.eq (Q.mul (qi 4) (d2 pO pP)) (d2 pO pMc) ∧
        Q.eq (Q.mul (qi 4) (d2 pO (mid pN pP))) (d2 pO pM) ∧ Q.eq (Q.mul (qi 4) (d2 pO (mid pP pM))) (d2 pO pN) ∧
        Q.eq (Q.mul (qi 4) (d2 pO (mid pM pN))) (d2 pO pP) by decide)
    (And.intro (show Pt.eq pD (pt (-4) 0) ∧ Pt.eq pE (pt 0 (-4)) ∧ Pt.eq pF (pt 4 4) ∧
        Pt.eq (mid pE pF) pA ∧ Pt.eq (mid pF pD) pB ∧ Pt.eq (mid pD pE) pC ∧
        Q.eq (d2 pO pD) (Q.mul (qi 4) (d2 pO pA)) ∧ Q.eq (d2 pO pE) (Q.mul (qi 4) (d2 pO pB)) ∧ Q.eq (d2 pO pF) (Q.mul (qi 4) (d2 pO pC)) by decide)
    (And.intro (show Pt.eq pG (pt 4 0) ∧ Pt.eq pH (pt 0 4) ∧ Pt.eq pI (pt (-4) (-4)) ∧
        Q.eq (d2 pO pG) (d2 pO pD) ∧ Q.eq (d2 pO pH) (d2 pO pE) ∧ Q.eq (d2 pO pI) (d2 pO pF) by decide)
    (And.intro (show Q.eq pG.y Q.zero ∧ Q.eq pA.y Q.zero ∧ Q.eq pM.y Q.zero ∧ Q.eq pO.y Q.zero ∧
        Q.eq pMa.y Q.zero ∧ Q.eq pD.y Q.zero ∧
        Q.eq pH.x Q.zero ∧ Q.eq pB.x Q.zero ∧ Q.eq pN.x Q.zero ∧ Q.eq pO.x Q.zero ∧
        Q.eq pMb.x Q.zero ∧ Q.eq pE.x Q.zero ∧
        Q.eq pI.x pI.y ∧ Q.eq pC.x pC.y ∧ Q.eq pP.x pP.y ∧ Q.eq pO.x pO.y ∧
        Q.eq pMc.x pMc.y ∧ Q.eq pF.x pF.y by decide)
    (And.intro (show Pt.eq (turn pD) pE ∧ Pt.eq (turn pE) pF ∧ Pt.eq (turn pF) pD ∧
        Pt.eq (turn pG) pH ∧ Pt.eq (turn pH) pI ∧ Pt.eq (turn pI) pG ∧
        Pt.eq (turn pM) pN ∧ Pt.eq (turn pN) pP ∧ Pt.eq (turn pP) pM by decide)
    (And.intro (show Q.eq (d2 pD pE) (Q.mul (qi 4) (d2 pA pB)) ∧ Q.eq (Q.mul (qi 4) (d2 pMa pMb)) (d2 pA pB) ∧
        Q.eq (Q.mul (qi 4) (d2 pM pN)) (d2 pMa pMb) by decide) lvl)))))
  have s6 : Ph.eq (Ph.mul phi phi) (Ph.add phi Ph.one) ∧ Ph.eq (Ph.mul phi phiInv) Ph.one ∧
      Ph.eq (Ph.add (Ph.mul phiInv phiInv) phiInv) Ph.one ∧
      Ph.eq (Ph.sub Ph.one phiInv) (Ph.mul phiInv phiInv) ∧
      Q.lt (Q.sub (Q.add (Q.mul (qf 3 5) (qf 3 5)) (qf 3 5)) Q.one) Q.zero ∧
      Q.lt Q.zero (Q.sub (Q.add (Q.mul (qf 2 3) (qf 2 3)) (qf 2 3)) Q.one) := by decide
  have recipPair : ∀ x : Q, ¬ Q.eq x Q.zero → ¬ Q.eq (Q.sub Q.one x) Q.zero →
      Q.eq (Q.mul (Q.neg x) (Q.recip (Q.sub Q.one x))) (Q.recip (Q.sub Q.one (Q.recip x))) ∧
      Q.eq (Q.mul (Q.sub Q.one x) (Q.recip (Q.sub Q.one x))) Q.one := by
    intro x hx ha
    have hxr : Q.eq (Q.mul x (Q.recip x)) Q.one := Q_mul_recip hx
    have has : Q.eq (Q.mul (Q.sub Q.one x) (Q.recip (Q.sub Q.one x))) Q.one := Q_mul_recip ha
    have k1 : Q.eq (Q.mul (Q.sub Q.one (Q.recip x)) (Q.mul (Q.neg x) (Q.recip (Q.sub Q.one x))))
        (Q.add (Q.neg (Q.mul x (Q.recip (Q.sub Q.one x))))
          (Q.mul (Q.mul x (Q.recip x)) (Q.recip (Q.sub Q.one x)))) :=
      (have h := (Alg_proveQ [x, Q.recip x, Q.recip (Q.sub Q.one x)]
        (.mul (.sub (.c Q.one) (.v 1)) (.mul (.neg (.v 0)) (.v 2)))
        (.add (.neg (.mul (.v 0) (.v 2))) (.mul (.mul (.v 0) (.v 1)) (.v 2))) rfl); h)
    have k2 : Q.eq (Q.add (Q.neg (Q.mul x (Q.recip (Q.sub Q.one x))))
          (Q.mul Q.one (Q.recip (Q.sub Q.one x))))
        (Q.mul (Q.sub Q.one x) (Q.recip (Q.sub Q.one x))) :=
      (have h := (Alg_proveQ [x, Q.recip (Q.sub Q.one x)]
        (.add (.neg (.mul (.v 0) (.v 1))) (.mul (.c Q.one) (.v 1)))
        (.mul (.sub (.c Q.one) (.v 0)) (.v 1)) rfl); h)
    have k3 : Q.eq (Q.mul (Q.sub Q.one (Q.recip x)) (Q.mul (Q.neg x) (Q.recip (Q.sub Q.one x)))) Q.one :=
      Q_eq_trans k1 (Q_eq_trans (Q_add_congr (Q_eq_refl _) (Q_mul_congr hxr (Q_eq_refl _)))
        (Q_eq_trans k2 has))
    have hb : ¬ Q.eq (Q.sub Q.one (Q.recip x)) Q.zero := fun h =>
      Q_one_ne_zero (Q_eq_trans (Q_eq_symm k3)
        (Q_eq_trans (Q_mul_congr h (Q_eq_refl _)) (Q_zero_mul _)))
    exact ⟨Q_recip_unique hb k3, has⟩
  have mob : ∀ x : Q, ¬ Q.eq x Q.zero → ¬ Q.eq (Q.sub Q.one x) Q.zero →
      Q.eq (Q.add (Q.recip (Q.sub Q.one x)) (Q.recip (Q.sub Q.one (Q.recip x)))) Q.one := by
    intro x hx ha
    have ⟨r1, r2⟩ := recipPair x hx ha
    exact Q_eq_trans (Q_add_congr (Q_eq_refl _) (Q_eq_symm r1))
      (Q_eq_trans ((have h := (Alg_proveQ [x, Q.recip (Q.sub Q.one x)]
        (.add (.v 1) (.mul (.neg (.v 0)) (.v 1))) (.mul (.sub (.c Q.one) (.v 0)) (.v 1)) rfl); h)) r2)
  have refl : ∀ x : Q, ¬ Q.eq x Q.zero → ¬ Q.eq (Q.sub Q.one x) Q.zero →
      Q.eq (Q.sub Q.one (Q.recip (Q.sub Q.one x))) (Q.recip (Q.sub Q.one (Q.recip x))) := by
    intro x hx ha
    have ⟨r1, r2⟩ := recipPair x hx ha
    exact Q_eq_trans (Q_add_congr (Q_eq_symm r2) (Q_eq_refl _))
      (Q_eq_trans ((have h := (Alg_proveQ [x, Q.recip (Q.sub Q.one x)]
        (.sub (.mul (.sub (.c Q.one) (.v 0)) (.v 1)) (.v 1)) (.mul (.neg (.v 0)) (.v 1)) rfl); h)) r1)
  have zl : ∀ a b c : Q, Q.eq a Q.zero → Q.eq (Q.mul (Q.mul a b) c) Q.zero := fun a b c h =>
    Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_mul_congr h (Q_eq_refl b)) (Q_zero_mul b)) (Q_eq_refl c)) (Q_zero_mul c)
  have zr : ∀ a b c : Q, Q.eq b Q.zero → Q.eq (Q.mul (Q.mul a b) c) Q.zero := fun a b c h =>
    Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_mul_congr (Q_eq_refl a) h) (Q_mul_zero a)) (Q_eq_refl c)) (Q_zero_mul c)
  have mobU : ∀ x : Q, Q.eq (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.add (Q.recip (Q.sub Q.one x)) (Q.recip (Q.sub Q.one (Q.recip x))))) (Q.mul (Q.mul x (Q.sub Q.one x)) Q.one) := by
    intro x
    by_cases hx : Q.eq x Q.zero
    · exact Q_eq_trans (zl _ _ _ hx) (Q_eq_symm (zl _ _ _ hx))
    · by_cases ha : Q.eq (Q.sub Q.one x) Q.zero
      · exact Q_eq_trans (zr _ _ _ ha) (Q_eq_symm (zr _ _ _ ha))
      · exact Q_mul_congr (Q_eq_refl _) (mob x hx ha)
  have reflU : ∀ x : Q, Q.eq (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.sub Q.one (Q.recip (Q.sub Q.one x)))) (Q.mul (Q.mul x (Q.sub Q.one x)) (Q.recip (Q.sub Q.one (Q.recip x)))) := by
    intro x
    by_cases hx : Q.eq x Q.zero
    · exact Q_eq_trans (zl _ _ _ hx) (Q_eq_symm (zl _ _ _ hx))
    · by_cases ha : Q.eq (Q.sub Q.one x) Q.zero
      · exact Q_eq_trans (zr _ _ _ ha) (Q_eq_symm (zr _ _ _ ha))
      · exact Q_mul_congr (Q_eq_refl _) (refl x hx ha)
  have plt : ∀ k a b : Nat, a < b → a ^ (k + 1) < b ^ (k + 1) := by
    intro k a b h
    induction k with
    | zero =>
      show 1 * a < 1 * b
      rw [Nat.one_mul, Nat.one_mul]
      exact h
    | succ k ih =>
      show a ^ (k + 1) * a < b ^ (k + 1) * b
      have hp : 0 < b ^ (k + 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) ih
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt ih)) (Nat.mul_lt_mul_of_pos_left h hp)
  have pw : ∀ a b : Nat, decide (a ^ 72 = b ^ 72) = decide (a = b) := by
    intro a b
    rcases Nat.lt_or_ge a b with h | h
    · have hh : a ^ 72 < b ^ 72 := plt 71 a b h
      rw [decide_eq_false (Nat.ne_of_lt hh), decide_eq_false (Nat.ne_of_lt h)]
    · rcases Nat.lt_or_eq_of_le h with h2 | h2
      · have hh : b ^ 72 < a ^ 72 := plt 71 b a h2
        rw [decide_eq_false (Nat.ne_of_gt hh), decide_eq_false (Nat.ne_of_gt h2)]
      · rw [h2, decide_eq_true rfl, decide_eq_true rfl]
  have s7 := And.intro (show
      ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 1 = 3 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 3 = 9 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 4 = 3 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 9 = 3 ∧
        ((List.range 7).map fun i => (List.range 7).filter (fun j => i < j) |>.map fun j => tbl i j).flatten.count 12 = 3
      by decide)
    (show ((12 : Int) + 1 = 4 + 9 ∧ (4 : Int) + 9 = 13 ∧ (12 : Int) - 4 + 1 - 9 = 0) ∧
      bigF = [1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1] ∧
      onePlus 9 = pmul (pmul cyc2 cyc6) cyc18 ∧ onePlus 12 = pmul cyc8 cyc24 ∧
      bigF = pmul (pmul (pmul cyc2 cyc2) (pmul cyc8 cyc8)) (pmul cyc6 (pmul cyc18 cyc24)) ∧
      ptrim (pmul cyc6 cyc2) = onePlus 3 ∧ ptrim (pmul cyc18 (onePlus 3)) = onePlus 9 ∧
      ptrim (pmul cyc24 (onePlus 4)) = onePlus 12 ∧
      ptrim (pmul cyc2 [-1, 1]) = [-1, 0, 1] ∧ ptrim (pmul cyc8 [-1, 0, 0, 0, 1]) = padd (pmon 8) [-1] ∧
      (ptrim (pdiv x72 cyc2).2 = [] ∧ ptrim (pdiv x72 cyc8).2 = [] ∧ ptrim (pdiv x72 cyc6).2 = [] ∧
        ptrim (pdiv x72 cyc18).2 = [] ∧ ptrim (pdiv x72 cyc24).2 = []) ∧
      (ptrim (pmul cyc2 (pdiv x72 cyc2).1) = x72 ∧ ptrim (pmul cyc8 (pdiv x72 cyc8).1) = x72 ∧
        ptrim (pmul cyc6 (pdiv x72 cyc6).1) = x72 ∧ ptrim (pmul cyc18 (pdiv x72 cyc18).1) = x72 ∧
        ptrim (pmul cyc24 (pdiv x72 cyc24).1) = x72) by decide)
  have s8 : ∀ p : Pt, Q.eq (d2 pO (turn p)) (d2 pO p) := fun p =>
      ((have h := (Alg_proveQ [p.x, p.y]
        (.add (.sub (.mul (.sub (.neg (.v 1)) (.c pO.x)) (.sub (.neg (.v 1)) (.c pO.x)))
            (.mul (.sub (.neg (.v 1)) (.c pO.x)) (.sub (.sub (.v 0) (.v 1)) (.c pO.y))))
          (.mul (.sub (.sub (.v 0) (.v 1)) (.c pO.y)) (.sub (.sub (.v 0) (.v 1)) (.c pO.y))))
        (.add (.sub (.mul (.sub (.v 0) (.c pO.x)) (.sub (.v 0) (.c pO.x)))
            (.mul (.sub (.v 0) (.c pO.x)) (.sub (.v 1) (.c pO.y))))
          (.mul (.sub (.v 1) (.c pO.y)) (.sub (.v 1) (.c pO.y)))) rfl); h))
  have s9 : Q.eq (Q.div (d2 pA pB) (Q.add (d2 pA pMa) (d2 pO pMa))) (qf 6 5) ∧
      Q.eq (Q.div (d2 pA pB) (d2 pO pA)) (qi 3) ∧
      Q.eq (Q.div (Q.sub (d2 pA pMa) (d2 pO pMa)) (d2 pO pMa)) (qi 8) ∧
      Q.eq (Q.div (d2 pA pMa) (d2 pO pMa)) (qi 9) ∧
      Q.eq (Q.div (Q.add (Q.add (d2 pA pB) (d2 pO pA)) (Q.add (d2 pA pMa) (d2 pO pMa))) (d2 pA pB)) (qf 13 6) ∧
      Q.eq (Q.div (d2 pO pA) (Q.div (d2 pA pB) (d2 pO pA))) (qf 4 3) ∧
      Q.eq (Q.div (d2 pO pA) (d2 pO pMa)) (Q.mul (qi 2) (qi 2)) := by decide
  have g69 : ∀ n, Ph.eq (phpow (n + 1)) ⟨qfib n, qfib (n + 1)⟩ := by
    as_aux_lemma =>
      exact (by
          intro n
          induction n with
          | zero => decide
          | succ m ih =>
            exact ⟨Q_eq_trans (Q_add_congr (Q_mul_congr ih.1 (Q_eq_refl _)) (Q_mul_congr ih.2 (Q_eq_refl _))) (have h := (pqQ [qfib m, qfib (m + 1)] (.add (.mul (.v 0) (.c (phi.a))) (.mul (.v 1) (.c (phi.b)))) (.v 1) (by decide +kernel)); h),
              Q_eq_trans (Q_add_congr (Q_add_congr (Q_mul_congr ih.1 (Q_eq_refl _)) (Q_mul_congr ih.2 (Q_eq_refl _))) (Q_mul_congr ih.2 (Q_eq_refl _))) (have h := (pqQ [qfib m, qfib (m + 1)] (.add (.add (.mul (.v 0) (.c (phi.b))) (.mul (.v 1) (.c (phi.a)))) (.mul (.v 1) (.c (phi.b)))) (.add (.v 0) (.v 1)) (by decide +kernel)); h)⟩)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := s7
  exact ⟨s1, s2, s3, s4, s5, s6, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, pw, by decide, mobU⟩,
    ⟨s8, reflU⟩, s9,
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p q => (have h := (pqQ [p.x, p.y, q.x, q.y] (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1)))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))) (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.c (Q.inv 1)) (.add (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 2) (.v 0)))))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k => by
            have hdl : dl = [4, 4, 4, 1, 1, 1, 12, 12, 9, 3, 3, 12, 3, 9, 3, 3, 3, 9, 3, 3, 3] := by decide
            unfold Dg
            rw [hdl]
            exact (have h := (pqQ [qpow (qi 1) k, qpow (qi 3) k, qpow (qi 4) k, qpow (qi 9) k, qpow (qi 12) k] (.add (.v 2) (.add (.v 2) (.add (.v 2) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 4) (.add (.v 4) (.add (.v 3) (.add (.v 1) (.add (.v 1) (.add (.v 4) (.add (.v 1) (.add (.v 3) (.add (.v 1) (.add (.v 1) (.add (.v 1) (.add (.v 3) (.add (.v 1) (.add (.v 1) (.add (.v 1) (.c (Q.zero))))))))))))))))))))))) (.add (.add (.add (.add (.mul (.c (qi 3)) (.v 0)) (.mul (.c (qi 9)) (.v 1))) (.mul (.c (qi 3)) (.v 2))) (.mul (.c (qi 3)) (.v 3))) (.mul (.c (qi 3)) (.v 4))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k => by
            show Q.eq (Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 1) k) (qi 1)) (qi 1)) (qi 1)) (qi 1)) (qi 1))) (Q.mul (qi 9) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 3) k) (qi 3)) (qi 3)) (qi 3)) (qi 3)) (qi 3)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 4) k) (qi 4)) (qi 4)) (qi 4)) (qi 4)) (qi 4)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 9) k) (qi 9)) (qi 9)) (qi 9)) (qi 9)) (qi 9)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 12) k) (qi 12)) (qi 12)) (qi 12)) (qi 12)) (qi 12)))) (Q.add (Q.sub (Q.add (Q.sub (Q.mul (qi 29) (Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 1) k) (qi 1)) (qi 1)) (qi 1)) (qi 1))) (Q.mul (qi 9) (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 3) k) (qi 3)) (qi 3)) (qi 3)) (qi 3)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 4) k) (qi 4)) (qi 4)) (qi 4)) (qi 4)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 9) k) (qi 9)) (qi 9)) (qi 9)) (qi 9)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (Q.mul (qpow (qi 12) k) (qi 12)) (qi 12)) (qi 12)) (qi 12))))) (Q.mul (qi 295) (Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (qpow (qi 1) k) (qi 1)) (qi 1)) (qi 1))) (Q.mul (qi 9) (Q.mul (Q.mul (Q.mul (qpow (qi 3) k) (qi 3)) (qi 3)) (qi 3)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (qpow (qi 4) k) (qi 4)) (qi 4)) (qi 4)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (qpow (qi 9) k) (qi 9)) (qi 9)) (qi 9)))) (Q.mul (qi 3) (Q.mul (Q.mul (Q.mul (qpow (qi 12) k) (qi 12)) (qi 12)) (qi 12)))))) (Q.mul (qi 1275) (Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (Q.mul (Q.mul (qpow (qi 1) k) (qi 1)) (qi 1))) (Q.mul (qi 9) (Q.mul (Q.mul (qpow (qi 3) k) (qi 3)) (qi 3)))) (Q.mul (qi 3) (Q.mul (Q.mul (qpow (qi 4) k) (qi 4)) (qi 4)))) (Q.mul (qi 3) (Q.mul (Q.mul (qpow (qi 9) k) (qi 9)) (qi 9)))) (Q.mul (qi 3) (Q.mul (Q.mul (qpow (qi 12) k) (qi 12)) (qi 12)))))) (Q.mul (qi 2304) (Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (Q.mul (qpow (qi 1) k) (qi 1))) (Q.mul (qi 9) (Q.mul (qpow (qi 3) k) (qi 3)))) (Q.mul (qi 3) (Q.mul (qpow (qi 4) k) (qi 4)))) (Q.mul (qi 3) (Q.mul (qpow (qi 9) k) (qi 9)))) (Q.mul (qi 3) (Q.mul (qpow (qi 12) k) (qi 12)))))) (Q.mul (qi 1296) (Q.add (Q.add (Q.add (Q.add (Q.mul (qi 3) (qpow (qi 1) k)) (Q.mul (qi 9) (qpow (qi 3) k))) (Q.mul (qi 3) (qpow (qi 4) k))) (Q.mul (qi 3) (qpow (qi 9) k))) (Q.mul (qi 3) (qpow (qi 12) k)))))
            exact (have h := (pqQ [qpow (qi 1) k, qpow (qi 3) k, qpow (qi 4) k, qpow (qi 9) k, qpow (qi 12) k] (.add (.add (.add (.add (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.c (qi 1)))) (.mul (.c (qi 9)) (.mul (.mul (.mul (.mul (.mul (.v 1) (.c (qi 3))) (.c (qi 3))) (.c (qi 3))) (.c (qi 3))) (.c (qi 3))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.mul (.v 2) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.mul (.v 3) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.mul (.v 4) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))))) (.add (.sub (.add (.sub (.mul (.c (qi 29)) (.add (.add (.add (.add (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.c (qi 1)))) (.mul (.c (qi 9)) (.mul (.mul (.mul (.mul (.v 1) (.c (qi 3))) (.c (qi 3))) (.c (qi 3))) (.c (qi 3))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.v 2) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.v 3) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.mul (.v 4) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.c (qi 12)))))) (.mul (.c (qi 295)) (.add (.add (.add (.add (.mul (.c (qi 3)) (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1)))) (.mul (.c (qi 9)) (.mul (.mul (.mul (.v 1) (.c (qi 3))) (.c (qi 3))) (.c (qi 3))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.v 2) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.v 3) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))))) (.mul (.c (qi 3)) (.mul (.mul (.mul (.v 4) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))))))) (.mul (.c (qi 1275)) (.add (.add (.add (.add (.mul (.c (qi 3)) (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1)))) (.mul (.c (qi 9)) (.mul (.mul (.v 1) (.c (qi 3))) (.c (qi 3))))) (.mul (.c (qi 3)) (.mul (.mul (.v 2) (.c (qi 4))) (.c (qi 4))))) (.mul (.c (qi 3)) (.mul (.mul (.v 3) (.c (qi 9))) (.c (qi 9))))) (.mul (.c (qi 3)) (.mul (.mul (.v 4) (.c (qi 12))) (.c (qi 12))))))) (.mul (.c (qi 2304)) (.add (.add (.add (.add (.mul (.c (qi 3)) (.mul (.v 0) (.c (qi 1)))) (.mul (.c (qi 9)) (.mul (.v 1) (.c (qi 3))))) (.mul (.c (qi 3)) (.mul (.v 2) (.c (qi 4))))) (.mul (.c (qi 3)) (.mul (.v 3) (.c (qi 9))))) (.mul (.c (qi 3)) (.mul (.v 4) (.c (qi 12))))))) (.mul (.c (qi 1296)) (.add (.add (.add (.add (.mul (.c (qi 3)) (.v 0)) (.mul (.c (qi 9)) (.v 1))) (.mul (.c (qi 3)) (.v 2))) (.mul (.c (qi 3)) (.v 3))) (.mul (.c (qi 3)) (.v 4))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k => by
            have hr : rad = [0, 4, 4, 4, 1, 1, 1] := by decide
            unfold Qg
            rw [hr]
            exact (have h := (pqQ [qpow (qi 1) k, qpow (qi 4) k, qpow (qi 0) k] (.add (.mul (.v 2) (.c (qi 0))) (.add (.mul (.v 1) (.c (qi 4))) (.add (.mul (.v 1) (.c (qi 4))) (.add (.mul (.v 1) (.c (qi 4))) (.add (.mul (.v 0) (.c (qi 1))) (.add (.mul (.v 0) (.c (qi 1))) (.add (.mul (.v 0) (.c (qi 1))) (.c (Q.zero))))))))) (.mul (.c (qi 3)) (.add (.mul (.v 0) (.c (qi 1))) (.mul (.v 1) (.c (qi 4))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun k => (have h := (pqQ [qpow (qi 1) k, qpow (qi 4) k] (.mul (.c (qi 3)) (.add (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4))))) (.sub (.mul (.c (qi 5)) (.mul (.c (qi 3)) (.add (.mul (.v 0) (.c (qi 1))) (.mul (.v 1) (.c (qi 4)))))) (.mul (.c (qi 4)) (.mul (.c (qi 3)) (.add (.v 0) (.v 1))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun q => (have h := (pqQ [q.x, q.y] (.add (.mul (.add (.sub (.mul (.c (pO.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pO.x)) (.v 1)) (.mul (.c (pO.y)) (.v 0))))) (.mul (.c (pO.y)) (.v 1))) (.add (.sub (.mul (.c (pO.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pO.x)) (.v 1)) (.mul (.c (pO.y)) (.v 0))))) (.mul (.c (pO.y)) (.v 1)))) (.add (.mul (.add (.sub (.mul (.c (pA.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pA.x)) (.v 1)) (.mul (.c (pA.y)) (.v 0))))) (.mul (.c (pA.y)) (.v 1))) (.add (.sub (.mul (.c (pA.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pA.x)) (.v 1)) (.mul (.c (pA.y)) (.v 0))))) (.mul (.c (pA.y)) (.v 1)))) (.add (.mul (.add (.sub (.mul (.c (pB.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pB.x)) (.v 1)) (.mul (.c (pB.y)) (.v 0))))) (.mul (.c (pB.y)) (.v 1))) (.add (.sub (.mul (.c (pB.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pB.x)) (.v 1)) (.mul (.c (pB.y)) (.v 0))))) (.mul (.c (pB.y)) (.v 1)))) (.add (.mul (.add (.sub (.mul (.c (pC.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pC.x)) (.v 1)) (.mul (.c (pC.y)) (.v 0))))) (.mul (.c (pC.y)) (.v 1))) (.add (.sub (.mul (.c (pC.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pC.x)) (.v 1)) (.mul (.c (pC.y)) (.v 0))))) (.mul (.c (pC.y)) (.v 1)))) (.add (.mul (.add (.sub (.mul (.c (pMa.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pMa.x)) (.v 1)) (.mul (.c (pMa.y)) (.v 0))))) (.mul (.c (pMa.y)) (.v 1))) (.add (.sub (.mul (.c (pMa.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pMa.x)) (.v 1)) (.mul (.c (pMa.y)) (.v 0))))) (.mul (.c (pMa.y)) (.v 1)))) (.add (.mul (.add (.sub (.mul (.c (pMb.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pMb.x)) (.v 1)) (.mul (.c (pMb.y)) (.v 0))))) (.mul (.c (pMb.y)) (.v 1))) (.add (.sub (.mul (.c (pMb.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pMb.x)) (.v 1)) (.mul (.c (pMb.y)) (.v 0))))) (.mul (.c (pMb.y)) (.v 1)))) (.add (.mul (.add (.sub (.mul (.c (pMc.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pMc.x)) (.v 1)) (.mul (.c (pMc.y)) (.v 0))))) (.mul (.c (pMc.y)) (.v 1))) (.add (.sub (.mul (.c (pMc.x)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (pMc.x)) (.v 1)) (.mul (.c (pMc.y)) (.v 0))))) (.mul (.c (pMc.y)) (.v 1)))) (.c (Q.zero))))))))) (.mul (.c (qf 15 2)) (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 1) (.v 0))))) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k => (have h := (pqQ [qpow (qi 1) k, qpow (qi 3) k, qpow (qi 4) k, qpow (qi 9) k, qpow (qi 12) k] (.add (.add (.add (.add (.add (.mul (.c (qi 3)) (.v 0)) (.mul (.c (qi 9)) (.v 1))) (.mul (.c (qi 3)) (.v 2))) (.mul (.c (qi 3)) (.v 3))) (.mul (.c (qi 3)) (.v 4))) (.mul (.c (qi 3)) (.add (.v 0) (.v 2)))) (.add (.add (.add (.add (.mul (.c (qi 6)) (.v 0)) (.mul (.c (qi 9)) (.v 1))) (.mul (.c (qi 6)) (.v 2))) (.mul (.c (qi 3)) (.v 3))) (.mul (.c (qi 3)) (.v 4))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p q r => (have h := (pqQ [p.x, p.y, q.x, q.y, r.x, r.y] (.mul (.c (qi 16)) (.mul (.c (qf 3 16)) (.mul (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 5) (.v 1))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 4) (.v 0)))) (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 5) (.v 1))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 4) (.v 0))))))) (.sub (.sub (.sub (.mul (.c (qi 2)) (.add (.add (.mul (.add (.sub (.mul (.sub (.v 4) (.v 2)) (.sub (.v 4) (.v 2))) (.mul (.sub (.v 4) (.v 2)) (.sub (.v 5) (.v 3)))) (.mul (.sub (.v 5) (.v 3)) (.sub (.v 5) (.v 3)))) (.add (.sub (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 1) (.v 5)))) (.mul (.sub (.v 1) (.v 5)) (.sub (.v 1) (.v 5))))) (.mul (.add (.sub (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 1) (.v 5)))) (.mul (.sub (.v 1) (.v 5)) (.sub (.v 1) (.v 5)))) (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1)))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))))) (.mul (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1)))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))) (.add (.sub (.mul (.sub (.v 4) (.v 2)) (.sub (.v 4) (.v 2))) (.mul (.sub (.v 4) (.v 2)) (.sub (.v 5) (.v 3)))) (.mul (.sub (.v 5) (.v 3)) (.sub (.v 5) (.v 3))))))) (.mul (.add (.sub (.mul (.sub (.v 4) (.v 2)) (.sub (.v 4) (.v 2))) (.mul (.sub (.v 4) (.v 2)) (.sub (.v 5) (.v 3)))) (.mul (.sub (.v 5) (.v 3)) (.sub (.v 5) (.v 3)))) (.add (.sub (.mul (.sub (.v 4) (.v 2)) (.sub (.v 4) (.v 2))) (.mul (.sub (.v 4) (.v 2)) (.sub (.v 5) (.v 3)))) (.mul (.sub (.v 5) (.v 3)) (.sub (.v 5) (.v 3)))))) (.mul (.add (.sub (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 1) (.v 5)))) (.mul (.sub (.v 1) (.v 5)) (.sub (.v 1) (.v 5)))) (.add (.sub (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 1) (.v 5)))) (.mul (.sub (.v 1) (.v 5)) (.sub (.v 1) (.v 5)))))) (.mul (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1)))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))) (.add (.sub (.mul (.sub (.v 2) (.v 0)) (.sub (.v 2) (.v 0))) (.mul (.sub (.v 2) (.v 0)) (.sub (.v 3) (.v 1)))) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun f => by
            have hp : pairs = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] := by decide
            have hq : pos49 = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6)] := by decide
            unfold qform
            rw [hp, hq]
            show Q.eq (Q.add (Q.mul (qi (dd 0 1)) (Q.mul (Q.sub (f 0) (f 1)) (Q.sub (f 0) (f 1)))) (Q.add (Q.mul (qi (dd 0 2)) (Q.mul (Q.sub (f 0) (f 2)) (Q.sub (f 0) (f 2)))) (Q.add (Q.mul (qi (dd 0 3)) (Q.mul (Q.sub (f 0) (f 3)) (Q.sub (f 0) (f 3)))) (Q.add (Q.mul (qi (dd 0 4)) (Q.mul (Q.sub (f 0) (f 4)) (Q.sub (f 0) (f 4)))) (Q.add (Q.mul (qi (dd 0 5)) (Q.mul (Q.sub (f 0) (f 5)) (Q.sub (f 0) (f 5)))) (Q.add (Q.mul (qi (dd 0 6)) (Q.mul (Q.sub (f 0) (f 6)) (Q.sub (f 0) (f 6)))) (Q.add (Q.mul (qi (dd 1 2)) (Q.mul (Q.sub (f 1) (f 2)) (Q.sub (f 1) (f 2)))) (Q.add (Q.mul (qi (dd 1 3)) (Q.mul (Q.sub (f 1) (f 3)) (Q.sub (f 1) (f 3)))) (Q.add (Q.mul (qi (dd 1 4)) (Q.mul (Q.sub (f 1) (f 4)) (Q.sub (f 1) (f 4)))) (Q.add (Q.mul (qi (dd 1 5)) (Q.mul (Q.sub (f 1) (f 5)) (Q.sub (f 1) (f 5)))) (Q.add (Q.mul (qi (dd 1 6)) (Q.mul (Q.sub (f 1) (f 6)) (Q.sub (f 1) (f 6)))) (Q.add (Q.mul (qi (dd 2 3)) (Q.mul (Q.sub (f 2) (f 3)) (Q.sub (f 2) (f 3)))) (Q.add (Q.mul (qi (dd 2 4)) (Q.mul (Q.sub (f 2) (f 4)) (Q.sub (f 2) (f 4)))) (Q.add (Q.mul (qi (dd 2 5)) (Q.mul (Q.sub (f 2) (f 5)) (Q.sub (f 2) (f 5)))) (Q.add (Q.mul (qi (dd 2 6)) (Q.mul (Q.sub (f 2) (f 6)) (Q.sub (f 2) (f 6)))) (Q.add (Q.mul (qi (dd 3 4)) (Q.mul (Q.sub (f 3) (f 4)) (Q.sub (f 3) (f 4)))) (Q.add (Q.mul (qi (dd 3 5)) (Q.mul (Q.sub (f 3) (f 5)) (Q.sub (f 3) (f 5)))) (Q.add (Q.mul (qi (dd 3 6)) (Q.mul (Q.sub (f 3) (f 6)) (Q.sub (f 3) (f 6)))) (Q.add (Q.mul (qi (dd 4 5)) (Q.mul (Q.sub (f 4) (f 5)) (Q.sub (f 4) (f 5)))) (Q.add (Q.mul (qi (dd 4 6)) (Q.mul (Q.sub (f 4) (f 6)) (Q.sub (f 4) (f 6)))) (Q.add (Q.mul (qi (dd 5 6)) (Q.mul (Q.sub (f 5) (f 6)) (Q.sub (f 5) (f 6)))) (Q.zero)))))))))))))))))))))) (Q.add (Q.mul (qi (mget lmat 0 0)) (Q.mul (f 0) (f 0))) (Q.add (Q.mul (qi (mget lmat 0 1)) (Q.mul (f 0) (f 1))) (Q.add (Q.mul (qi (mget lmat 0 2)) (Q.mul (f 0) (f 2))) (Q.add (Q.mul (qi (mget lmat 0 3)) (Q.mul (f 0) (f 3))) (Q.add (Q.mul (qi (mget lmat 0 4)) (Q.mul (f 0) (f 4))) (Q.add (Q.mul (qi (mget lmat 0 5)) (Q.mul (f 0) (f 5))) (Q.add (Q.mul (qi (mget lmat 0 6)) (Q.mul (f 0) (f 6))) (Q.add (Q.mul (qi (mget lmat 1 0)) (Q.mul (f 1) (f 0))) (Q.add (Q.mul (qi (mget lmat 1 1)) (Q.mul (f 1) (f 1))) (Q.add (Q.mul (qi (mget lmat 1 2)) (Q.mul (f 1) (f 2))) (Q.add (Q.mul (qi (mget lmat 1 3)) (Q.mul (f 1) (f 3))) (Q.add (Q.mul (qi (mget lmat 1 4)) (Q.mul (f 1) (f 4))) (Q.add (Q.mul (qi (mget lmat 1 5)) (Q.mul (f 1) (f 5))) (Q.add (Q.mul (qi (mget lmat 1 6)) (Q.mul (f 1) (f 6))) (Q.add (Q.mul (qi (mget lmat 2 0)) (Q.mul (f 2) (f 0))) (Q.add (Q.mul (qi (mget lmat 2 1)) (Q.mul (f 2) (f 1))) (Q.add (Q.mul (qi (mget lmat 2 2)) (Q.mul (f 2) (f 2))) (Q.add (Q.mul (qi (mget lmat 2 3)) (Q.mul (f 2) (f 3))) (Q.add (Q.mul (qi (mget lmat 2 4)) (Q.mul (f 2) (f 4))) (Q.add (Q.mul (qi (mget lmat 2 5)) (Q.mul (f 2) (f 5))) (Q.add (Q.mul (qi (mget lmat 2 6)) (Q.mul (f 2) (f 6))) (Q.add (Q.mul (qi (mget lmat 3 0)) (Q.mul (f 3) (f 0))) (Q.add (Q.mul (qi (mget lmat 3 1)) (Q.mul (f 3) (f 1))) (Q.add (Q.mul (qi (mget lmat 3 2)) (Q.mul (f 3) (f 2))) (Q.add (Q.mul (qi (mget lmat 3 3)) (Q.mul (f 3) (f 3))) (Q.add (Q.mul (qi (mget lmat 3 4)) (Q.mul (f 3) (f 4))) (Q.add (Q.mul (qi (mget lmat 3 5)) (Q.mul (f 3) (f 5))) (Q.add (Q.mul (qi (mget lmat 3 6)) (Q.mul (f 3) (f 6))) (Q.add (Q.mul (qi (mget lmat 4 0)) (Q.mul (f 4) (f 0))) (Q.add (Q.mul (qi (mget lmat 4 1)) (Q.mul (f 4) (f 1))) (Q.add (Q.mul (qi (mget lmat 4 2)) (Q.mul (f 4) (f 2))) (Q.add (Q.mul (qi (mget lmat 4 3)) (Q.mul (f 4) (f 3))) (Q.add (Q.mul (qi (mget lmat 4 4)) (Q.mul (f 4) (f 4))) (Q.add (Q.mul (qi (mget lmat 4 5)) (Q.mul (f 4) (f 5))) (Q.add (Q.mul (qi (mget lmat 4 6)) (Q.mul (f 4) (f 6))) (Q.add (Q.mul (qi (mget lmat 5 0)) (Q.mul (f 5) (f 0))) (Q.add (Q.mul (qi (mget lmat 5 1)) (Q.mul (f 5) (f 1))) (Q.add (Q.mul (qi (mget lmat 5 2)) (Q.mul (f 5) (f 2))) (Q.add (Q.mul (qi (mget lmat 5 3)) (Q.mul (f 5) (f 3))) (Q.add (Q.mul (qi (mget lmat 5 4)) (Q.mul (f 5) (f 4))) (Q.add (Q.mul (qi (mget lmat 5 5)) (Q.mul (f 5) (f 5))) (Q.add (Q.mul (qi (mget lmat 5 6)) (Q.mul (f 5) (f 6))) (Q.add (Q.mul (qi (mget lmat 6 0)) (Q.mul (f 6) (f 0))) (Q.add (Q.mul (qi (mget lmat 6 1)) (Q.mul (f 6) (f 1))) (Q.add (Q.mul (qi (mget lmat 6 2)) (Q.mul (f 6) (f 2))) (Q.add (Q.mul (qi (mget lmat 6 3)) (Q.mul (f 6) (f 3))) (Q.add (Q.mul (qi (mget lmat 6 4)) (Q.mul (f 6) (f 4))) (Q.add (Q.mul (qi (mget lmat 6 5)) (Q.mul (f 6) (f 5))) (Q.add (Q.mul (qi (mget lmat 6 6)) (Q.mul (f 6) (f 6))) (Q.zero))))))))))))))))))))))))))))))))))))))))))))))))))
            exact (have h := (pqQ [f 0, f 1, f 2, f 3, f 4, f 5, f 6] (.add (.mul (.c (qi (dd 0 1))) (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1)))) (.add (.mul (.c (qi (dd 0 2))) (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2)))) (.add (.mul (.c (qi (dd 0 3))) (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3)))) (.add (.mul (.c (qi (dd 0 4))) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4)))) (.add (.mul (.c (qi (dd 0 5))) (.mul (.sub (.v 0) (.v 5)) (.sub (.v 0) (.v 5)))) (.add (.mul (.c (qi (dd 0 6))) (.mul (.sub (.v 0) (.v 6)) (.sub (.v 0) (.v 6)))) (.add (.mul (.c (qi (dd 1 2))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.add (.mul (.c (qi (dd 1 3))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3)))) (.add (.mul (.c (qi (dd 1 4))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.add (.mul (.c (qi (dd 1 5))) (.mul (.sub (.v 1) (.v 5)) (.sub (.v 1) (.v 5)))) (.add (.mul (.c (qi (dd 1 6))) (.mul (.sub (.v 1) (.v 6)) (.sub (.v 1) (.v 6)))) (.add (.mul (.c (qi (dd 2 3))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3)))) (.add (.mul (.c (qi (dd 2 4))) (.mul (.sub (.v 2) (.v 4)) (.sub (.v 2) (.v 4)))) (.add (.mul (.c (qi (dd 2 5))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.add (.mul (.c (qi (dd 2 6))) (.mul (.sub (.v 2) (.v 6)) (.sub (.v 2) (.v 6)))) (.add (.mul (.c (qi (dd 3 4))) (.mul (.sub (.v 3) (.v 4)) (.sub (.v 3) (.v 4)))) (.add (.mul (.c (qi (dd 3 5))) (.mul (.sub (.v 3) (.v 5)) (.sub (.v 3) (.v 5)))) (.add (.mul (.c (qi (dd 3 6))) (.mul (.sub (.v 3) (.v 6)) (.sub (.v 3) (.v 6)))) (.add (.mul (.c (qi (dd 4 5))) (.mul (.sub (.v 4) (.v 5)) (.sub (.v 4) (.v 5)))) (.add (.mul (.c (qi (dd 4 6))) (.mul (.sub (.v 4) (.v 6)) (.sub (.v 4) (.v 6)))) (.add (.mul (.c (qi (dd 5 6))) (.mul (.sub (.v 5) (.v 6)) (.sub (.v 5) (.v 6)))) (.c (Q.zero))))))))))))))))))))))) (.add (.mul (.c (qi (mget lmat 0 0))) (.mul (.v 0) (.v 0))) (.add (.mul (.c (qi (mget lmat 0 1))) (.mul (.v 0) (.v 1))) (.add (.mul (.c (qi (mget lmat 0 2))) (.mul (.v 0) (.v 2))) (.add (.mul (.c (qi (mget lmat 0 3))) (.mul (.v 0) (.v 3))) (.add (.mul (.c (qi (mget lmat 0 4))) (.mul (.v 0) (.v 4))) (.add (.mul (.c (qi (mget lmat 0 5))) (.mul (.v 0) (.v 5))) (.add (.mul (.c (qi (mget lmat 0 6))) (.mul (.v 0) (.v 6))) (.add (.mul (.c (qi (mget lmat 1 0))) (.mul (.v 1) (.v 0))) (.add (.mul (.c (qi (mget lmat 1 1))) (.mul (.v 1) (.v 1))) (.add (.mul (.c (qi (mget lmat 1 2))) (.mul (.v 1) (.v 2))) (.add (.mul (.c (qi (mget lmat 1 3))) (.mul (.v 1) (.v 3))) (.add (.mul (.c (qi (mget lmat 1 4))) (.mul (.v 1) (.v 4))) (.add (.mul (.c (qi (mget lmat 1 5))) (.mul (.v 1) (.v 5))) (.add (.mul (.c (qi (mget lmat 1 6))) (.mul (.v 1) (.v 6))) (.add (.mul (.c (qi (mget lmat 2 0))) (.mul (.v 2) (.v 0))) (.add (.mul (.c (qi (mget lmat 2 1))) (.mul (.v 2) (.v 1))) (.add (.mul (.c (qi (mget lmat 2 2))) (.mul (.v 2) (.v 2))) (.add (.mul (.c (qi (mget lmat 2 3))) (.mul (.v 2) (.v 3))) (.add (.mul (.c (qi (mget lmat 2 4))) (.mul (.v 2) (.v 4))) (.add (.mul (.c (qi (mget lmat 2 5))) (.mul (.v 2) (.v 5))) (.add (.mul (.c (qi (mget lmat 2 6))) (.mul (.v 2) (.v 6))) (.add (.mul (.c (qi (mget lmat 3 0))) (.mul (.v 3) (.v 0))) (.add (.mul (.c (qi (mget lmat 3 1))) (.mul (.v 3) (.v 1))) (.add (.mul (.c (qi (mget lmat 3 2))) (.mul (.v 3) (.v 2))) (.add (.mul (.c (qi (mget lmat 3 3))) (.mul (.v 3) (.v 3))) (.add (.mul (.c (qi (mget lmat 3 4))) (.mul (.v 3) (.v 4))) (.add (.mul (.c (qi (mget lmat 3 5))) (.mul (.v 3) (.v 5))) (.add (.mul (.c (qi (mget lmat 3 6))) (.mul (.v 3) (.v 6))) (.add (.mul (.c (qi (mget lmat 4 0))) (.mul (.v 4) (.v 0))) (.add (.mul (.c (qi (mget lmat 4 1))) (.mul (.v 4) (.v 1))) (.add (.mul (.c (qi (mget lmat 4 2))) (.mul (.v 4) (.v 2))) (.add (.mul (.c (qi (mget lmat 4 3))) (.mul (.v 4) (.v 3))) (.add (.mul (.c (qi (mget lmat 4 4))) (.mul (.v 4) (.v 4))) (.add (.mul (.c (qi (mget lmat 4 5))) (.mul (.v 4) (.v 5))) (.add (.mul (.c (qi (mget lmat 4 6))) (.mul (.v 4) (.v 6))) (.add (.mul (.c (qi (mget lmat 5 0))) (.mul (.v 5) (.v 0))) (.add (.mul (.c (qi (mget lmat 5 1))) (.mul (.v 5) (.v 1))) (.add (.mul (.c (qi (mget lmat 5 2))) (.mul (.v 5) (.v 2))) (.add (.mul (.c (qi (mget lmat 5 3))) (.mul (.v 5) (.v 3))) (.add (.mul (.c (qi (mget lmat 5 4))) (.mul (.v 5) (.v 4))) (.add (.mul (.c (qi (mget lmat 5 5))) (.mul (.v 5) (.v 5))) (.add (.mul (.c (qi (mget lmat 5 6))) (.mul (.v 5) (.v 6))) (.add (.mul (.c (qi (mget lmat 6 0))) (.mul (.v 6) (.v 0))) (.add (.mul (.c (qi (mget lmat 6 1))) (.mul (.v 6) (.v 1))) (.add (.mul (.c (qi (mget lmat 6 2))) (.mul (.v 6) (.v 2))) (.add (.mul (.c (qi (mget lmat 6 3))) (.mul (.v 6) (.v 3))) (.add (.mul (.c (qi (mget lmat 6 4))) (.mul (.v 6) (.v 4))) (.add (.mul (.c (qi (mget lmat 6 5))) (.mul (.v 6) (.v 5))) (.add (.mul (.c (qi (mget lmat 6 6))) (.mul (.v 6) (.v 6))) (.c (Q.zero))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun x => (have h := (pqQ [x] (.sub (.mul (.c (Q.one)) (.sub (.c (Q.one)) (.v 0))) (.mul (.v 0) (.v 0))) (.neg (.sub (.add (.mul (.v 0) (.v 0)) (.v 0)) (.c (Q.one)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    g69,
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun x => (have h := (pqQ [x] (.mul (.mul (.mul (.sub (.v 0) (.c (qi 1))) (.sub (.v 0) (.c (qi 4)))) (.sub (.v 0) (.c (qi 9)))) (.sub (.v 0) (.c (qi 12)))) (.mul (.sub (.mul (.sub (.v 0) (.c (qf 13 2))) (.sub (.v 0) (.c (qf 13 2)))) (.c (qf 121 4))) (.sub (.mul (.sub (.v 0) (.c (qf 13 2))) (.sub (.v 0) (.c (qf 13 2)))) (.c (qf 25 4)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun x => ⟨(have h := (pqQ [x] (.sub (.c (qi 13)) (.sub (.c (qi 13)) (.v 0))) (.v 0) (by decide +kernel)); h),
            (have h := (pqQ [x] (.add (.sub (.mul (.sub (.c (qi 13)) (.v 0)) (.sub (.c (qi 13)) (.v 0))) (.mul (.c (qi 13)) (.sub (.c (qi 13)) (.v 0)))) (.c (qi 12))) (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.c (qi 13)) (.v 0))) (.c (qi 12))) (by decide +kernel)); h),
            (have h := (pqQ [x] (.add (.sub (.mul (.sub (.c (qi 13)) (.v 0)) (.sub (.c (qi 13)) (.v 0))) (.mul (.c (qi 13)) (.sub (.c (qi 13)) (.v 0)))) (.c (qi 36))) (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.c (qi 13)) (.v 0))) (.c (qi 36))) (by decide +kernel)); h),
            (have h := (pqQ [x] (.mul (.mul (.mul (.sub (.sub (.c (qi 13)) (.v 0)) (.c (qi 1))) (.sub (.sub (.c (qi 13)) (.v 0)) (.c (qi 4)))) (.sub (.sub (.c (qi 13)) (.v 0)) (.c (qi 9)))) (.sub (.sub (.c (qi 13)) (.v 0)) (.c (qi 12)))) (.mul (.mul (.mul (.sub (.v 0) (.c (qi 1))) (.sub (.v 0) (.c (qi 4)))) (.sub (.v 0) (.c (qi 9)))) (.sub (.v 0) (.c (qi 12)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun a b => ⟨(have h := (pqQ [a, b] (.sub (.add (.mul (.v 0) (.c (qi 12))) (.v 1)) (.add (.mul (.v 0) (.c (qi 1))) (.v 1))) (.mul (.c (qi 11)) (.v 0)) (by decide +kernel)); h),
            (have h := (pqQ [a, b] (.sub (.add (.add (.add (.add (.mul (.v 0) (.c (qi 12))) (.v 1)) (.add (.mul (.v 0) (.c (qi 4))) (.v 1))) (.add (.mul (.v 0) (.c (qi 1))) (.v 1))) (.add (.mul (.v 0) (.c (qi 9))) (.v 1))) (.c (qi 26))) (.add (.mul (.c (qi 26)) (.sub (.v 0) (.c (Q.one)))) (.mul (.c (qi 4)) (.v 1))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun c b => (have h := (pqQ [c, b] (.add (.sub (.sub (.add (.v 0) (.mul (.v 1) (.c (qi 12)))) (.add (.v 0) (.mul (.v 1) (.c (qi 4))))) (.add (.v 0) (.mul (.v 1) (.c (qi 9))))) (.add (.v 0) (.mul (.v 1) (.c (qi 1))))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun a b c d => (have h := (pqQ [a, b, c, d] (.add (.sub (.sub (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 12)))) (.mul (.v 2) (.mul (.c (qi 12)) (.c (qi 12))))) (.mul (.v 3) (.mul (.c (qi 12)) (.mul (.c (qi 12)) (.c (qi 12)))))) (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 4)))) (.mul (.v 2) (.mul (.c (qi 4)) (.c (qi 4))))) (.mul (.v 3) (.mul (.c (qi 4)) (.mul (.c (qi 4)) (.c (qi 4))))))) (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 9)))) (.mul (.v 2) (.mul (.c (qi 9)) (.c (qi 9))))) (.mul (.v 3) (.mul (.c (qi 9)) (.mul (.c (qi 9)) (.c (qi 9))))))) (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 1)))) (.mul (.v 2) (.mul (.c (qi 1)) (.c (qi 1))))) (.mul (.v 3) (.mul (.c (qi 1)) (.mul (.c (qi 1)) (.c (qi 1))))))) (.mul (.c (qi 24)) (.add (.mul (.c (qi 2)) (.v 2)) (.mul (.c (qi 39)) (.v 3)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun a b c d x => (have h := (pqQ [a, b, c, d, x] (.add (.add (.add (.v 0) (.mul (.v 1) (.v 4))) (.mul (.v 2) (.mul (.v 4) (.v 4)))) (.mul (.v 3) (.mul (.v 4) (.mul (.v 4) (.v 4))))) (.add (.add (.add (.v 0) (.mul (.v 1) (.v 4))) (.mul (.mul (.c (qf 1 2)) (.v 3)) (.sub (.mul (.c (qi 2)) (.mul (.v 4) (.mul (.v 4) (.v 4)))) (.mul (.c (qi 39)) (.mul (.v 4) (.v 4)))))) (.mul (.mul (.c (qf 1 2)) (.add (.mul (.c (qi 2)) (.v 2)) (.mul (.c (qi 39)) (.v 3)))) (.mul (.v 4) (.v 4)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun a b q h => (have h := (pqQ [a, b, q, h (qi 12), h (qi 4), h (qi 1), h (qi 9)] (.add (.sub (.sub (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 12)))) (.mul (.v 2) (.sub (.mul (.c (qi 2)) (.mul (.c (qi 12)) (.mul (.c (qi 12)) (.c (qi 12))))) (.mul (.c (qi 39)) (.mul (.c (qi 12)) (.c (qi 12))))))) (.mul (.mul (.mul (.mul (.sub (.c (qi 12)) (.c (qi 1))) (.sub (.c (qi 12)) (.c (qi 4)))) (.sub (.c (qi 12)) (.c (qi 9)))) (.sub (.c (qi 12)) (.c (qi 12)))) (.v 3))) (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 4)))) (.mul (.v 2) (.sub (.mul (.c (qi 2)) (.mul (.c (qi 4)) (.mul (.c (qi 4)) (.c (qi 4))))) (.mul (.c (qi 39)) (.mul (.c (qi 4)) (.c (qi 4))))))) (.mul (.mul (.mul (.mul (.sub (.c (qi 4)) (.c (qi 1))) (.sub (.c (qi 4)) (.c (qi 4)))) (.sub (.c (qi 4)) (.c (qi 9)))) (.sub (.c (qi 4)) (.c (qi 12)))) (.v 4)))) (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 9)))) (.mul (.v 2) (.sub (.mul (.c (qi 2)) (.mul (.c (qi 9)) (.mul (.c (qi 9)) (.c (qi 9))))) (.mul (.c (qi 39)) (.mul (.c (qi 9)) (.c (qi 9))))))) (.mul (.mul (.mul (.mul (.sub (.c (qi 9)) (.c (qi 1))) (.sub (.c (qi 9)) (.c (qi 4)))) (.sub (.c (qi 9)) (.c (qi 9)))) (.sub (.c (qi 9)) (.c (qi 12)))) (.v 6)))) (.add (.add (.add (.v 0) (.mul (.v 1) (.c (qi 1)))) (.mul (.v 2) (.sub (.mul (.c (qi 2)) (.mul (.c (qi 1)) (.mul (.c (qi 1)) (.c (qi 1))))) (.mul (.c (qi 39)) (.mul (.c (qi 1)) (.c (qi 1))))))) (.mul (.mul (.mul (.mul (.sub (.c (qi 1)) (.c (qi 1))) (.sub (.c (qi 1)) (.c (qi 4)))) (.sub (.c (qi 1)) (.c (qi 9)))) (.sub (.c (qi 1)) (.c (qi 12)))) (.v 5)))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun n => (have h := (pqQ [qpow (qi 1) n, qpow (qi 4) n, qpow (qi 9) n, qpow (qi 12) n] (.add (.add (.add (.mul (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.mul (.mul (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))) (.c (qi 4)))) (.mul (.mul (.mul (.mul (.v 2) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))) (.c (qi 9)))) (.mul (.mul (.mul (.mul (.v 3) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.c (qi 12)))) (.sub (.add (.sub (.mul (.c (qi 26)) (.add (.add (.add (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.mul (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4))) (.c (qi 4)))) (.mul (.mul (.mul (.v 2) (.c (qi 9))) (.c (qi 9))) (.c (qi 9)))) (.mul (.mul (.mul (.v 3) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))))) (.mul (.c (qi 217)) (.add (.add (.add (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4)))) (.mul (.mul (.v 2) (.c (qi 9))) (.c (qi 9)))) (.mul (.mul (.v 3) (.c (qi 12))) (.c (qi 12)))))) (.mul (.c (qi 624)) (.add (.add (.add (.mul (.v 0) (.c (qi 1))) (.mul (.v 1) (.c (qi 4)))) (.mul (.v 2) (.c (qi 9)))) (.mul (.v 3) (.c (qi 12)))))) (.mul (.c (qi 432)) (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun n => (have h := (pqQ [qpow (qi 1) n, qpow (qi 4) n, qpow (qi 9) n, qpow (qi 12) n] (.add (.sub (.sub (.mul (.mul (.mul (.mul (.v 3) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.mul (.mul (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4))) (.c (qi 4))) (.c (qi 4)))) (.mul (.mul (.mul (.mul (.v 2) (.c (qi 9))) (.c (qi 9))) (.c (qi 9))) (.c (qi 9)))) (.mul (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))) (.c (qi 1)))) (.sub (.add (.sub (.mul (.c (qi 26)) (.add (.sub (.sub (.mul (.mul (.mul (.v 3) (.c (qi 12))) (.c (qi 12))) (.c (qi 12))) (.mul (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4))) (.c (qi 4)))) (.mul (.mul (.mul (.v 2) (.c (qi 9))) (.c (qi 9))) (.c (qi 9)))) (.mul (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1))) (.c (qi 1))))) (.mul (.c (qi 217)) (.add (.sub (.sub (.mul (.mul (.v 3) (.c (qi 12))) (.c (qi 12))) (.mul (.mul (.v 1) (.c (qi 4))) (.c (qi 4)))) (.mul (.mul (.v 2) (.c (qi 9))) (.c (qi 9)))) (.mul (.mul (.v 0) (.c (qi 1))) (.c (qi 1)))))) (.mul (.c (qi 624)) (.add (.sub (.sub (.mul (.v 3) (.c (qi 12))) (.mul (.v 1) (.c (qi 4)))) (.mul (.v 2) (.c (qi 9)))) (.mul (.v 0) (.c (qi 1)))))) (.mul (.c (qi 432)) (.add (.sub (.sub (.v 3) (.v 1)) (.v 2)) (.v 0)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k => (have h := (pqQ [qpow (qi 1) k, qpow (qi 3) k, qpow (qi 4) k, qpow (qi 9) k, qpow (qi 12) k] (.add (.add (.add (.add (.mul (.c (qi 3)) (.v 0)) (.mul (.c (qi 9)) (.v 1))) (.mul (.c (qi 3)) (.v 2))) (.mul (.c (qi 3)) (.v 3))) (.mul (.c (qi 3)) (.v 4))) (.add (.mul (.c (qi 3)) (.add (.add (.add (.v 0) (.v 2)) (.v 3)) (.v 4))) (.mul (.c (qi 9)) (.v 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by
          have sqn : ∀ x : Q, Q.le Q.zero (Q.mul x x) := fun x =>
            match Q_le_total Q.zero x with
            | Or.inl h => Q_le_congr (Q_zero_mul x) (Q_eq_refl _) (Q_mul_le_mul_right h h)
            | Or.inr h => Q_le_congr (Q_zero_mul _) (Q_mul_neg_neg x x) (Q_mul_le_mul_right (Q_neg_nonneg h) (Q_neg_nonneg h))
          have wn : ∀ w s : Q, Q.le Q.zero w → Q.le Q.zero s → Q.le Q.zero (Q.mul w s) := fun w s hw hs =>
            Q_le_congr (Q_zero_mul s) (Q_eq_refl _) (Q_mul_le_mul_right hs hw)
          have an : ∀ a b : Q, Q.le Q.zero a → Q.le Q.zero b → Q.le Q.zero (Q.add a b) := fun a b ha hb =>
            Q_le_congr (Q_zero_add Q.zero) (Q_eq_refl _) (Q_add_le_add ha hb)
          intro f
          have hp : pairs = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] := by decide
          unfold qform
          rw [hp]
          show Q.le Q.zero (Q.add (Q.mul (qi (dd 0 1)) (Q.mul (Q.sub (f 0) (f 1)) (Q.sub (f 0) (f 1)))) (Q.add (Q.mul (qi (dd 0 2)) (Q.mul (Q.sub (f 0) (f 2)) (Q.sub (f 0) (f 2)))) (Q.add (Q.mul (qi (dd 0 3)) (Q.mul (Q.sub (f 0) (f 3)) (Q.sub (f 0) (f 3)))) (Q.add (Q.mul (qi (dd 0 4)) (Q.mul (Q.sub (f 0) (f 4)) (Q.sub (f 0) (f 4)))) (Q.add (Q.mul (qi (dd 0 5)) (Q.mul (Q.sub (f 0) (f 5)) (Q.sub (f 0) (f 5)))) (Q.add (Q.mul (qi (dd 0 6)) (Q.mul (Q.sub (f 0) (f 6)) (Q.sub (f 0) (f 6)))) (Q.add (Q.mul (qi (dd 1 2)) (Q.mul (Q.sub (f 1) (f 2)) (Q.sub (f 1) (f 2)))) (Q.add (Q.mul (qi (dd 1 3)) (Q.mul (Q.sub (f 1) (f 3)) (Q.sub (f 1) (f 3)))) (Q.add (Q.mul (qi (dd 1 4)) (Q.mul (Q.sub (f 1) (f 4)) (Q.sub (f 1) (f 4)))) (Q.add (Q.mul (qi (dd 1 5)) (Q.mul (Q.sub (f 1) (f 5)) (Q.sub (f 1) (f 5)))) (Q.add (Q.mul (qi (dd 1 6)) (Q.mul (Q.sub (f 1) (f 6)) (Q.sub (f 1) (f 6)))) (Q.add (Q.mul (qi (dd 2 3)) (Q.mul (Q.sub (f 2) (f 3)) (Q.sub (f 2) (f 3)))) (Q.add (Q.mul (qi (dd 2 4)) (Q.mul (Q.sub (f 2) (f 4)) (Q.sub (f 2) (f 4)))) (Q.add (Q.mul (qi (dd 2 5)) (Q.mul (Q.sub (f 2) (f 5)) (Q.sub (f 2) (f 5)))) (Q.add (Q.mul (qi (dd 2 6)) (Q.mul (Q.sub (f 2) (f 6)) (Q.sub (f 2) (f 6)))) (Q.add (Q.mul (qi (dd 3 4)) (Q.mul (Q.sub (f 3) (f 4)) (Q.sub (f 3) (f 4)))) (Q.add (Q.mul (qi (dd 3 5)) (Q.mul (Q.sub (f 3) (f 5)) (Q.sub (f 3) (f 5)))) (Q.add (Q.mul (qi (dd 3 6)) (Q.mul (Q.sub (f 3) (f 6)) (Q.sub (f 3) (f 6)))) (Q.add (Q.mul (qi (dd 4 5)) (Q.mul (Q.sub (f 4) (f 5)) (Q.sub (f 4) (f 5)))) (Q.add (Q.mul (qi (dd 4 6)) (Q.mul (Q.sub (f 4) (f 6)) (Q.sub (f 4) (f 6)))) (Q.add (Q.mul (qi (dd 5 6)) (Q.mul (Q.sub (f 5) (f 6)) (Q.sub (f 5) (f 6)))) Q.zero)))))))))))))))))))))
          exact (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero)))))))))))))))))))))))),
    (by
      as_aux_lemma =>
        exact (by
          have sqn : ∀ x : Q, Q.le Q.zero (Q.mul x x) := fun x =>
            match Q_le_total Q.zero x with
            | Or.inl h => Q_le_congr (Q_zero_mul x) (Q_eq_refl _) (Q_mul_le_mul_right h h)
            | Or.inr h => Q_le_congr (Q_zero_mul _) (Q_mul_neg_neg x x) (Q_mul_le_mul_right (Q_neg_nonneg h) (Q_neg_nonneg h))
          have wn : ∀ w s : Q, Q.le Q.zero w → Q.le Q.zero s → Q.le Q.zero (Q.mul w s) := fun w s hw hs =>
            Q_le_congr (Q_zero_mul s) (Q_eq_refl _) (Q_mul_le_mul_right hs hw)
          have an : ∀ a b : Q, Q.le Q.zero a → Q.le Q.zero b → Q.le Q.zero (Q.add a b) := fun a b ha hb =>
            Q_le_congr (Q_zero_add Q.zero) (Q_eq_refl _) (Q_add_le_add ha hb)
          have anti : ∀ x y : Q, Q.le x y → Q.le y x → Q.eq x y := fun _ _ h1 h2 => Nat.le_antisymm h1 h2
          have splitz : ∀ a b : Q, Q.le Q.zero a → Q.le Q.zero b → Q.eq (Q.add a b) Q.zero →
              Q.eq a Q.zero ∧ Q.eq b Q.zero := fun a b ha hb h =>
            ⟨anti _ _ (Q_le_congr (Q_add_zero a) h (Q_add_le_add (Q_le_refl a) hb)) ha,
             anti _ _ (Q_le_congr (Q_zero_add b) h (Q_add_le_add ha (Q_le_refl b))) hb⟩
          have sqz : ∀ x : Q, Q.eq (Q.mul x x) Q.zero → Q.eq x Q.zero := fun x h => by
            by_cases hx : Q.eq x Q.zero
            · exact hx
            · exact Q_eq_trans (Q_eq_symm (Q_mul_one x)) (Q_eq_trans (Q_mul_congr (Q_eq_refl x) (Q_eq_symm (Q_mul_recip hx)))
                (Q_eq_trans (Q_eq_symm (Q_mul_assoc x x (Q.recip x))) (Q_eq_trans (Q_mul_congr h (Q_eq_refl _)) (Q_zero_mul _))))
          have wz : ∀ w s : Q, ¬ Q.eq w Q.zero → Q.eq (Q.mul w s) Q.zero → Q.eq s Q.zero := fun w s hw h =>
            Q_eq_trans (Q_eq_symm (Q_one_mul s)) (Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_eq_symm (Q_mul_recip hw))
              (Q_mul_comm w (Q.recip w))) (Q_eq_refl s))
              (Q_eq_trans (Q_mul_assoc (Q.recip w) w s) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) h) (Q_mul_zero _))))
          have subz : ∀ a b : Q, Q.eq (Q.sub a b) Q.zero → Q.eq a b := fun a b h =>
            Q_eq_trans (Q_eq_symm (Q_sub_add_cancel a b)) (Q_eq_trans (Q_add_congr h (Q_eq_refl b)) (Q_zero_add b))
          have z2 : ∀ a b : Q, Q.eq a Q.zero → Q.eq b Q.zero → Q.eq (Q.add a b) Q.zero := fun a b ha hb =>
            Q_eq_trans (Q_add_congr ha hb) (Q_zero_add Q.zero)
          intro f
          have hp : pairs = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)] := by decide
          have e : qform f = (Q.add (Q.mul (qi (dd 0 1)) (Q.mul (Q.sub (f 0) (f 1)) (Q.sub (f 0) (f 1)))) (Q.add (Q.mul (qi (dd 0 2)) (Q.mul (Q.sub (f 0) (f 2)) (Q.sub (f 0) (f 2)))) (Q.add (Q.mul (qi (dd 0 3)) (Q.mul (Q.sub (f 0) (f 3)) (Q.sub (f 0) (f 3)))) (Q.add (Q.mul (qi (dd 0 4)) (Q.mul (Q.sub (f 0) (f 4)) (Q.sub (f 0) (f 4)))) (Q.add (Q.mul (qi (dd 0 5)) (Q.mul (Q.sub (f 0) (f 5)) (Q.sub (f 0) (f 5)))) (Q.add (Q.mul (qi (dd 0 6)) (Q.mul (Q.sub (f 0) (f 6)) (Q.sub (f 0) (f 6)))) (Q.add (Q.mul (qi (dd 1 2)) (Q.mul (Q.sub (f 1) (f 2)) (Q.sub (f 1) (f 2)))) (Q.add (Q.mul (qi (dd 1 3)) (Q.mul (Q.sub (f 1) (f 3)) (Q.sub (f 1) (f 3)))) (Q.add (Q.mul (qi (dd 1 4)) (Q.mul (Q.sub (f 1) (f 4)) (Q.sub (f 1) (f 4)))) (Q.add (Q.mul (qi (dd 1 5)) (Q.mul (Q.sub (f 1) (f 5)) (Q.sub (f 1) (f 5)))) (Q.add (Q.mul (qi (dd 1 6)) (Q.mul (Q.sub (f 1) (f 6)) (Q.sub (f 1) (f 6)))) (Q.add (Q.mul (qi (dd 2 3)) (Q.mul (Q.sub (f 2) (f 3)) (Q.sub (f 2) (f 3)))) (Q.add (Q.mul (qi (dd 2 4)) (Q.mul (Q.sub (f 2) (f 4)) (Q.sub (f 2) (f 4)))) (Q.add (Q.mul (qi (dd 2 5)) (Q.mul (Q.sub (f 2) (f 5)) (Q.sub (f 2) (f 5)))) (Q.add (Q.mul (qi (dd 2 6)) (Q.mul (Q.sub (f 2) (f 6)) (Q.sub (f 2) (f 6)))) (Q.add (Q.mul (qi (dd 3 4)) (Q.mul (Q.sub (f 3) (f 4)) (Q.sub (f 3) (f 4)))) (Q.add (Q.mul (qi (dd 3 5)) (Q.mul (Q.sub (f 3) (f 5)) (Q.sub (f 3) (f 5)))) (Q.add (Q.mul (qi (dd 3 6)) (Q.mul (Q.sub (f 3) (f 6)) (Q.sub (f 3) (f 6)))) (Q.add (Q.mul (qi (dd 4 5)) (Q.mul (Q.sub (f 4) (f 5)) (Q.sub (f 4) (f 5)))) (Q.add (Q.mul (qi (dd 4 6)) (Q.mul (Q.sub (f 4) (f 6)) (Q.sub (f 4) (f 6)))) (Q.add (Q.mul (qi (dd 5 6)) (Q.mul (Q.sub (f 5) (f 6)) (Q.sub (f 5) (f 6)))) Q.zero))))))))))))))))))))) := by
            unfold qform
            rw [hp]
            rfl
          rw [e]
          by_cases hz : Q.eq (Q.add (Q.mul (qi (dd 0 1)) (Q.mul (Q.sub (f 0) (f 1)) (Q.sub (f 0) (f 1)))) (Q.add (Q.mul (qi (dd 0 2)) (Q.mul (Q.sub (f 0) (f 2)) (Q.sub (f 0) (f 2)))) (Q.add (Q.mul (qi (dd 0 3)) (Q.mul (Q.sub (f 0) (f 3)) (Q.sub (f 0) (f 3)))) (Q.add (Q.mul (qi (dd 0 4)) (Q.mul (Q.sub (f 0) (f 4)) (Q.sub (f 0) (f 4)))) (Q.add (Q.mul (qi (dd 0 5)) (Q.mul (Q.sub (f 0) (f 5)) (Q.sub (f 0) (f 5)))) (Q.add (Q.mul (qi (dd 0 6)) (Q.mul (Q.sub (f 0) (f 6)) (Q.sub (f 0) (f 6)))) (Q.add (Q.mul (qi (dd 1 2)) (Q.mul (Q.sub (f 1) (f 2)) (Q.sub (f 1) (f 2)))) (Q.add (Q.mul (qi (dd 1 3)) (Q.mul (Q.sub (f 1) (f 3)) (Q.sub (f 1) (f 3)))) (Q.add (Q.mul (qi (dd 1 4)) (Q.mul (Q.sub (f 1) (f 4)) (Q.sub (f 1) (f 4)))) (Q.add (Q.mul (qi (dd 1 5)) (Q.mul (Q.sub (f 1) (f 5)) (Q.sub (f 1) (f 5)))) (Q.add (Q.mul (qi (dd 1 6)) (Q.mul (Q.sub (f 1) (f 6)) (Q.sub (f 1) (f 6)))) (Q.add (Q.mul (qi (dd 2 3)) (Q.mul (Q.sub (f 2) (f 3)) (Q.sub (f 2) (f 3)))) (Q.add (Q.mul (qi (dd 2 4)) (Q.mul (Q.sub (f 2) (f 4)) (Q.sub (f 2) (f 4)))) (Q.add (Q.mul (qi (dd 2 5)) (Q.mul (Q.sub (f 2) (f 5)) (Q.sub (f 2) (f 5)))) (Q.add (Q.mul (qi (dd 2 6)) (Q.mul (Q.sub (f 2) (f 6)) (Q.sub (f 2) (f 6)))) (Q.add (Q.mul (qi (dd 3 4)) (Q.mul (Q.sub (f 3) (f 4)) (Q.sub (f 3) (f 4)))) (Q.add (Q.mul (qi (dd 3 5)) (Q.mul (Q.sub (f 3) (f 5)) (Q.sub (f 3) (f 5)))) (Q.add (Q.mul (qi (dd 3 6)) (Q.mul (Q.sub (f 3) (f 6)) (Q.sub (f 3) (f 6)))) (Q.add (Q.mul (qi (dd 4 5)) (Q.mul (Q.sub (f 4) (f 5)) (Q.sub (f 4) (f 5)))) (Q.add (Q.mul (qi (dd 4 6)) (Q.mul (Q.sub (f 4) (f 6)) (Q.sub (f 4) (f 6)))) (Q.add (Q.mul (qi (dd 5 6)) (Q.mul (Q.sub (f 5) (f 6)) (Q.sub (f 5) (f 6)))) Q.zero))))))))))))))))))))) Q.zero
          · have hall : ∀ i : Fin 7, Q.eq (f i) (f 0) := by
              obtain ⟨z1, r1⟩ := splitz _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero))))))))))))))))))))) hz
              obtain ⟨z2, r2⟩ := splitz _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero)))))))))))))))))))) r1
              obtain ⟨z3, r3⟩ := splitz _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero))))))))))))))))))) r2
              obtain ⟨z4, r4⟩ := splitz _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero)))))))))))))))))) r3
              obtain ⟨z5, r5⟩ := splitz _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero))))))))))))))))) r4
              obtain ⟨z6, r6⟩ := splitz _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (an _ _ (wn _ _ (by decide) (sqn _)) (Q_le_refl Q.zero)))))))))))))))) r5
              intro i
              match i with
              | ⟨0, _⟩ => exact Q_eq_refl _
              | ⟨1, _⟩ => exact Q_eq_symm (subz _ _ (sqz _ (wz _ _ (by decide) z1)))
              | ⟨2, _⟩ => exact Q_eq_symm (subz _ _ (sqz _ (wz _ _ (by decide) z2)))
              | ⟨3, _⟩ => exact Q_eq_symm (subz _ _ (sqz _ (wz _ _ (by decide) z3)))
              | ⟨4, _⟩ => exact Q_eq_symm (subz _ _ (sqz _ (wz _ _ (by decide) z4)))
              | ⟨5, _⟩ => exact Q_eq_symm (subz _ _ (sqz _ (wz _ _ (by decide) z5)))
              | ⟨6, _⟩ => exact Q_eq_symm (subz _ _ (sqz _ (wz _ _ (by decide) z6)))
              | ⟨k + 7, h⟩ => exact (Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) h)).elim
            rw [decide_eq_true hz, decide_eq_true hall]
          · have hn : ¬ ∀ i : Fin 7, Q.eq (f i) (f 0) := fun hall => hz (by
              have dzz : ∀ i j, i < 7 → j < 7 → Q.eq (Q.sub (f i) (f j)) Q.zero := fun i j hi hj =>
                Q_eq_trans (Q_sub_congr (hall ⟨i, hi⟩) (hall ⟨j, hj⟩)) (Q_sub_self (f 0))
              exact (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 0 1 (by decide) (by decide)) (dzz 0 1 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 0 2 (by decide) (by decide)) (dzz 0 2 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 0 3 (by decide) (by decide)) (dzz 0 3 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 0 4 (by decide) (by decide)) (dzz 0 4 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 0 5 (by decide) (by decide)) (dzz 0 5 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 0 6 (by decide) (by decide)) (dzz 0 6 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 1 2 (by decide) (by decide)) (dzz 1 2 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 1 3 (by decide) (by decide)) (dzz 1 3 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 1 4 (by decide) (by decide)) (dzz 1 4 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 1 5 (by decide) (by decide)) (dzz 1 5 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 1 6 (by decide) (by decide)) (dzz 1 6 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 2 3 (by decide) (by decide)) (dzz 2 3 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 2 4 (by decide) (by decide)) (dzz 2 4 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 2 5 (by decide) (by decide)) (dzz 2 5 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 2 6 (by decide) (by decide)) (dzz 2 6 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 3 4 (by decide) (by decide)) (dzz 3 4 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 3 5 (by decide) (by decide)) (dzz 3 5 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 3 6 (by decide) (by decide)) (dzz 3 6 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 4 5 (by decide) (by decide)) (dzz 4 5 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 4 6 (by decide) (by decide)) (dzz 4 6 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (z2 _ _ (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_mul_congr (dzz 5 6 (by decide) (by decide)) (dzz 5 6 (by decide) (by decide)))) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) (Q_zero_mul Q.zero)) (Q_mul_zero _))) (Q_eq_refl Q.zero)))))))))))))))))))))))
            rw [decide_eq_false hz, decide_eq_false hn])),
    (by
      as_aux_lemma =>
        exact (by
          intro x
          by_cases ha : Q.eq (Q.sub Q.one x) Q.zero
          · exact Q_eq_trans (Q_eq_trans (Q_mul_congr ha (Q_eq_refl _)) (Q_zero_mul _))
              (Q_eq_symm (Q_eq_trans (Q_mul_congr ha (Q_eq_refl _)) (Q_zero_mul _)))
          · exact Q_mul_congr (Q_eq_refl _) (Q_eq_trans (Q_sub_congr (Q_eq_refl Q.one) (Q_recip_recip ha))
              (have h := (pqQ [x] (.sub (.c (Q.one)) (.sub (.c (Q.one)) (.v 0))) (.v 0) (by decide +kernel)); h)))),
    (by
      as_aux_lemma =>
        exact (by
          intro x
          have zl : ∀ a b c : Q, Q.eq a Q.zero → Q.eq (Q.mul (Q.mul a b) c) Q.zero := fun a b c h =>
            Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_mul_congr h (Q_eq_refl b)) (Q_zero_mul b)) (Q_eq_refl c)) (Q_zero_mul c)
          have zr : ∀ a b c : Q, Q.eq b Q.zero → Q.eq (Q.mul (Q.mul a b) c) Q.zero := fun a b c h =>
            Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_mul_congr (Q_eq_refl a) h) (Q_mul_zero a)) (Q_eq_refl c)) (Q_zero_mul c)
          by_cases hx : Q.eq x Q.zero
          · exact Q_eq_trans (zl _ _ _ hx) (Q_eq_symm (zl _ _ _ hx))
          · by_cases ha : Q.eq (Q.sub Q.one x) Q.zero
            · exact Q_eq_trans (zr _ _ _ ha) (Q_eq_symm (zr _ _ _ ha))
            · have hm1 : Q.eq (Q.sub x Q.one) (Q.neg (Q.sub Q.one x)) := (have h := (pqQ [x] (.sub (.v 0) (.c (Q.one))) (.neg (.sub (.c (Q.one)) (.v 0))) (by decide +kernel)); h)
              have hb : ¬ Q.eq (Q.sub x Q.one) Q.zero := fun h => ha (Q_eq_trans (Q_eq_symm (Q_neg_neg _))
                (Q_eq_trans (Q_neg_congr (Q_eq_trans (Q_eq_symm hm1) h)) Q_neg_zero))
              have rb := Q_mul_recip hb
              have rx := Q_mul_recip hx
              have wz : ∀ w s : Q, ¬ Q.eq w Q.zero → Q.eq (Q.mul w s) Q.zero → Q.eq s Q.zero := fun w s hw h =>
                Q_eq_trans (Q_eq_symm (Q_one_mul s)) (Q_eq_trans (Q_mul_congr (Q_eq_trans (Q_eq_symm (Q_mul_recip hw))
                  (Q_mul_comm w (Q.recip w))) (Q_eq_refl s))
                  (Q_eq_trans (Q_mul_assoc (Q.recip w) w s) (Q_eq_trans (Q_mul_congr (Q_eq_refl _) h) (Q_mul_zero _))))
              have hs : ¬ Q.eq (Q.mul x (Q.recip (Q.sub x Q.one))) Q.zero := fun h =>
                Q_recip_ne_zero hb (wz x _ hx h)
              have k1 : Q.eq (Q.mul (Q.mul x (Q.recip (Q.sub x Q.one))) (Q.mul (Q.sub x Q.one) (Q.recip x)))
                  (Q.mul (Q.mul x (Q.recip x)) (Q.mul (Q.sub x Q.one) (Q.recip (Q.sub x Q.one)))) := (have h := (pqQ [x, Q.recip (Q.sub x Q.one), Q.recip x] (.mul (.mul (.v 0) (.v 1)) (.mul (.sub (.v 0) (.c (Q.one))) (.v 2))) (.mul (.mul (.v 0) (.v 2)) (.mul (.sub (.v 0) (.c (Q.one))) (.v 1))) (by decide +kernel)); h)
              have k2 : Q.eq (Q.mul (Q.mul x (Q.recip (Q.sub x Q.one))) (Q.mul (Q.sub x Q.one) (Q.recip x))) Q.one :=
                Q_eq_trans k1 (Q_eq_trans (Q_mul_congr rx rb) (Q_mul_one Q.one))
              have k3 : Q.eq (Q.recip (Q.mul x (Q.recip (Q.sub x Q.one)))) (Q.mul (Q.sub x Q.one) (Q.recip x)) :=
                Q_eq_symm (Q_recip_unique hs k2)
              have k4 : Q.eq (Q.sub Q.one (Q.mul (Q.sub x Q.one) (Q.recip x))) (Q.add (Q.sub Q.one (Q.mul x (Q.recip x))) (Q.recip x)) := (have h := (pqQ [x, Q.recip x] (.sub (.c (Q.one)) (.mul (.sub (.v 0) (.c (Q.one))) (.v 1))) (.add (.sub (.c (Q.one)) (.mul (.v 0) (.v 1))) (.v 1)) (by decide +kernel)); h)
              have k5 : Q.eq (Q.sub Q.one (Q.recip (Q.mul x (Q.recip (Q.sub x Q.one))))) (Q.recip x) :=
                Q_eq_trans (Q_sub_congr (Q_eq_refl Q.one) k3) (Q_eq_trans k4
                  (Q_eq_trans (Q_add_congr (Q_eq_trans (Q_sub_congr (Q_eq_refl Q.one) rx) (Q_sub_self Q.one)) (Q_eq_refl _))
                    (Q_zero_add _)))
              exact Q_mul_congr (Q_eq_refl _) (Q_eq_trans (Q_recip_congr (Q_recip_ne_zero hx)
                (fun h => Q_recip_ne_zero hx (Q_eq_trans (Q_eq_symm k5) h)) k5) (Q_recip_recip hx)))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by
          intro a b
          match a, b with
          | 0, b => rw [decide_eq_false (fun (h : 0 * b = 1) => Nat.noConfusion ((Nat.zero_mul b).symm.trans h)),
              decide_eq_false (fun (h : 0 = 1 ∧ b = 1) => Nat.noConfusion h.1)]
          | c + 1, 0 => rw [decide_eq_false (fun (h : (c + 1) * 0 = 1) => Nat.noConfusion h),
              decide_eq_false (fun (h : c + 1 = 1 ∧ 0 = 1) => Nat.noConfusion h.2)]
          | 1, 1 => rfl
          | 1, b + 2 => rw [decide_eq_false (fun (h : 1 * (b + 2) = 1) => Nat.noConfusion (Nat.succ.inj ((Nat.one_mul (b + 2)).symm.trans h))),
              decide_eq_false (fun (h : 1 = 1 ∧ b + 2 = 1) => Nat.noConfusion (Nat.succ.inj h.2))]
          | c + 2, b + 1 => rw [decide_eq_false (fun (h : (c + 2) * (b + 1) = 1) => Nat.noConfusion (Nat.succ.inj h)),
              decide_eq_false (fun (h : c + 2 = 1 ∧ b + 1 = 1) => Nat.noConfusion (Nat.succ.inj h.1))])),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun p => ⟨(have h := (pqQ [p.x, p.y] (.neg (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.v 0) (by decide +kernel)); h),
            (have h := (pqQ [p.x, p.y] (.sub (.neg (.sub (.v 0) (.v 1))) (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.v 1) (by decide +kernel)); h)⟩, by decide⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun p => ⟨(have h := (pqQ [p.x, p.y] (.add (.add (.neg (.sub (.v 0) (.v 1))) (.neg (.v 1))) (.v 0)) (.c (qi 0)) (by decide +kernel)); h), (have h := (pqQ [p.x, p.y] (.add (.add (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1))) (.sub (.v 0) (.v 1))) (.v 1)) (.c (qi 0)) (by decide +kernel)); h)⟩, by decide⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨rfl, g69⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun p => ⟨(have h := (pqQ [p.x, p.y] (.neg (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.v 0) (by decide +kernel)); h),
            (have h := (pqQ [p.x, p.y] (.sub (.neg (.sub (.v 0) (.v 1))) (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.v 1) (by decide +kernel)); h)⟩, by decide⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (g69)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨lvl.2.2.2.1, rfl⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (g69)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ cj O hc hs x => (hc x (O x)).trans (congrArg cj (hs x x)))),
    (by
      as_aux_lemma =>
        exact (fun y => (have h := (pqQ [y.x, y.y] (.add (.sub (.mul (.c (Q.zero)) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.c (Q.zero)) (.v 1)) (.mul (.c (Q.zero)) (.v 0))))) (.mul (.c (Q.zero)) (.v 1))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun _ _ => ⟨rfl, rfl⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun p q => (have h := (pqQ [p.x, p.y, q.x, q.y] (.add (.sub (.mul (.neg (.v 1)) (.neg (.v 3))) (.mul (.c (Q.inv 1)) (.add (.mul (.neg (.v 1)) (.sub (.v 2) (.v 3))) (.mul (.sub (.v 0) (.v 1)) (.neg (.v 3)))))) (.mul (.sub (.v 0) (.v 1)) (.sub (.v 2) (.v 3)))) (.add (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))))) (.mul (.v 1) (.v 3))) (by decide +kernel)); h), fun p q => (have h := (pqQ [p.x, p.y, q.x, q.y] (.add (.sub (.mul (.neg (.v 0)) (.neg (.v 2))) (.mul (.c (Q.inv 1)) (.add (.mul (.neg (.v 0)) (.neg (.v 3))) (.mul (.neg (.v 1)) (.neg (.v 2)))))) (.mul (.neg (.v 1)) (.neg (.v 3)))) (.add (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))))) (.mul (.v 1) (.v 3))) (by decide +kernel)); h), fun p q => ⟨(have h := (pqQ [p.x, p.y, q.x, q.y] (.neg (.add (.v 1) (.v 3))) (.add (.neg (.v 1)) (.neg (.v 3))) (by decide +kernel)); h), (have h := (pqQ [p.x, p.y, q.x, q.y] (.sub (.add (.v 0) (.v 2)) (.add (.v 1) (.v 3))) (.add (.sub (.v 0) (.v 1)) (.sub (.v 2) (.v 3))) (by decide +kernel)); h)⟩, by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun p => ⟨(have h := (pqQ [p.x, p.y] (.mul (.c (Q.zero)) (.v 0)) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [p.x, p.y] (.mul (.c (Q.zero)) (.v 1)) (.c (Q.zero)) (by decide +kernel)); h)⟩, fun t => (have h := (pqQ [t] (.add (.sub (.mul (.sub (.mul (.v 0) (.v 0)) (.c (Q.one))) (.sub (.mul (.v 0) (.v 0)) (.c (Q.one)))) (.mul (.sub (.mul (.v 0) (.v 0)) (.c (Q.one))) (.sub (.mul (.v 0) (.v 0)) (.add (.v 0) (.v 0))))) (.mul (.sub (.mul (.v 0) (.v 0)) (.add (.v 0) (.v 0))) (.sub (.mul (.v 0) (.v 0)) (.add (.v 0) (.v 0))))) (.mul (.add (.sub (.mul (.v 0) (.v 0)) (.v 0)) (.c (Q.one))) (.add (.sub (.mul (.v 0) (.v 0)) (.v 0)) (.c (Q.one)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p q a b c => (have h := (pqQ [p, q, a, b, c] (.mul (.add (.v 0) (.v 1)) (.add (.mul (.v 0) (.mul (.sub (.v 2) (.v 4)) (.sub (.v 2) (.v 4)))) (.mul (.v 1) (.mul (.sub (.v 3) (.v 4)) (.sub (.v 3) (.v 4)))))) (.add (.mul (.mul (.v 0) (.v 1)) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3)))) (.mul (.sub (.mul (.add (.v 0) (.v 1)) (.v 4)) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3)))) (.sub (.mul (.add (.v 0) (.v 1)) (.v 4)) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3)))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ h => h ▸ rfl)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ f g hf hg x y => (hg (f x) (f y)).trans (hf x y))),
    (by
      as_aux_lemma =>
        exact (fun _ _ b₀ _ _ h x => ⟨fun ⟨_, hc⟩ => (h x).1 hc, fun hx => ⟨b₀, (h x).2 hx⟩⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ φ h _ hXY _ => hXY φ h)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ φ => ⟨fun h Y hXY hcl => h Y (fun ψ hψ => hψ Y hXY hcl) hcl, fun h _ hXY _ => hXY φ h⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun w => (have h := (pqQ [w.getD 0 Q.zero, w.getD 1 Q.zero, w.getD 2 Q.zero, w.getD 3 Q.zero, w.getD 4 Q.zero, w.getD 5 Q.zero, w.getD 6 Q.zero, w.getD 7 Q.zero, w.getD 8 Q.zero, w.getD 9 Q.zero, w.getD 10 Q.zero, w.getD 11 Q.zero, w.getD 12 Q.zero, w.getD 13 Q.zero, w.getD 14 Q.zero, w.getD 15 Q.zero, w.getD 16 Q.zero, w.getD 17 Q.zero, w.getD 18 Q.zero, w.getD 19 Q.zero, w.getD 20 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.v 0)) (.v 6)) (.v 7)) (.v 8)) (.v 9)) (.v 10)) (.neg (.v 1))) (.neg (.v 6))) (.v 11)) (.v 12)) (.v 13)) (.v 14)) (.neg (.v 2))) (.neg (.v 7))) (.neg (.v 11))) (.v 15)) (.v 16)) (.v 17)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.v 0)) (.v 8)) (.v 9)) (.v 10)) (.neg (.v 1))) (.v 12)) (.v 13)) (.v 14)) (.neg (.v 2))) (.v 15)) (.v 16)) (.v 17)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun ax ay bx by m => (have h := (pqQ [ax, ay, bx, by, m] (.sub (.add (.sub (.mul (.neg (.v 3)) (.neg (.v 3))) (.mul (.c (Q.inv 1)) (.add (.mul (.neg (.v 3)) (.sub (.v 2) (.v 3))) (.mul (.sub (.v 2) (.v 3)) (.neg (.v 3)))))) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3)))) (.mul (.mul (.v 4) (.v 4)) (.add (.sub (.mul (.neg (.v 1)) (.neg (.v 1))) (.mul (.c (Q.inv 1)) (.add (.mul (.neg (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 0) (.v 1)) (.neg (.v 1)))))) (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1)))))) (.sub (.add (.sub (.mul (.v 2) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 2) (.v 3)) (.mul (.v 3) (.v 2))))) (.mul (.v 3) (.v 3))) (.mul (.mul (.v 4) (.v 4)) (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 1) (.v 0))))) (.mul (.v 1) (.v 1))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun nf => (have h := (pqQ [nf] (.sub (.mul (.c (qf 11 3)) (.c (qi 3))) (.mul (.mul (.c (qf 4 3)) (.c (Q.inv 1))) (.v 0))) (.sub (.c (qi 11)) (.mul (.c (qf 2 3)) (.v 0))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun a b c d => ⟨(have h := (pqQ [a, b, c, d] (.add (.mul (.v 0) (.c (Q.zero))) (.mul (.v 1) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [a, b, c, d] (.add (.mul (.v 2) (.c (Q.zero))) (.mul (.v 3) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p q ka kb c => (have h := (pqQ [p, q, ka, kb, c] (.mul (.add (.v 0) (.v 1)) (.add (.mul (.v 0) (.mul (.sub (.v 2) (.v 4)) (.sub (.v 2) (.v 4)))) (.mul (.v 1) (.mul (.sub (.v 3) (.v 4)) (.sub (.v 3) (.v 4)))))) (.add (.mul (.mul (.v 0) (.v 1)) (.mul (.sub (.v 2) (.v 3)) (.sub (.v 2) (.v 3)))) (.mul (.sub (.mul (.add (.v 0) (.v 1)) (.v 4)) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3)))) (.sub (.mul (.add (.v 0) (.v 1)) (.v 4)) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3)))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun _ f R tf tR hne => ⟨fun a b => ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => absurd h2.1 hne), fun hb => Or.inl ⟨rfl, hb⟩⟩, fun a b => ⟨fun h => h.elim (fun h1 => absurd h1.1.symm hne) (fun h2 => h2.2), fun hr => Or.inr ⟨rfl, hr⟩⟩⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ f a => ⟨⟨f a, rfl⟩, fun _ _ h1 h2 => h1.trans h2.symm⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ _ _ _ => Iff.rfl, by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ => ⟨fun ⟨c, ⟨b, hr, hs⟩, ht⟩ => ⟨b, hr, c, hs, ht⟩, fun ⟨b, hr, c, hs, ht⟩ => ⟨c, ⟨b, hr, hs⟩, ht⟩⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ f g a c => ⟨fun ⟨b, hb, hc⟩ => hc.trans (congrArg g hb), fun h => ⟨f a, rfl, h⟩⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ _ f g hf hg a b h => hf a b (hg (f a) (f b) h), fun _ _ _ f f' g g' hf1 hf2 hg1 hg2 => ⟨fun a => (congrArg f' (hg1 (f a))).trans (hf1 a), fun c => (congrArg g (hf2 (g' c))).trans (hg2 c)⟩⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ hUE hEU φ => ⟨fun h Y hUY hcl => h Y (fun e he => hEU e he Y hUY hcl) hcl, fun h Y hEY hcl => h Y (fun u hu => hUE u hu Y hEY hcl) hcl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ τ σ hτ hσ hr1 hr2 => ⟨fun φ h => (hτ φ).1 h, fun ψ h => ⟨(hσ ψ).1 h, (hr2 ψ).2 h⟩, fun φ h => (hr1 φ).2 h, fun ψ h => (hr2 ψ).2 h⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ => ⟨fun _ => rfl, fun _ _ h => h, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ hX h Y hEY hcl => h Y (fun x hx => hX x hx Y hEY hcl) hcl)),
    (by
      as_aux_lemma =>
        exact (by
            intro k f h he
            have key : ∀ (k : Nat) (f : Nat → Nat), (∀ t, t < k → f (t + 1) < f t) → f k + k ≤ f 0 := by
              intro k
              induction k with
              | zero => intro f _; exact Nat.le_refl _
              | succ n ih =>
                intro f h
                have h2 : Nat.succ (f (n + 1)) + n ≤ f n + n := Nat.add_le_add_right (h n (Nat.lt_succ_self n)) n
                have h3 : f (n + 1) + (n + 1) ≤ f n + n := Eq.mp (congrArg (fun z => z ≤ f n + n) (Nat.succ_add (f (n + 1)) n)) h2
                exact Nat.le_trans h3 (ih f (fun t ht => h t (Nat.lt_succ_of_lt ht)))
            cases k with
            | zero => rfl
            | succ m =>
              have h1 : f (m + 1) + (m + 1) ≤ f 0 := key (m + 1) f h
              have h4 : f 0 + (m + 1) ≤ f 0 := Eq.mp (congrArg (fun z => z + (m + 1) ≤ f 0) he) h1
              exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right (f 0) m)) h4) (Nat.lt_irrefl (f 0)))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ q h p₁ p₂ he => (h p₁).symm.trans ((congrArg q he).trans (h p₂)))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ g _ _ h => congrArg g h)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun a b c d => ⟨(have h := (pqQ [a, b, c, d] (.add (.mul (.v 0) (.c (Q.zero))) (.mul (.v 1) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [a, b, c, d] (.add (.mul (.v 2) (.c (Q.zero))) (.mul (.v 3) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun a b c d => (have h := (pqQ [a, b, c, d] (.add (.sub (.mul (.c (Q.zero)) (.add (.mul (.v 0) (.c (Q.zero))) (.mul (.v 1) (.c (Q.zero))))) (.mul (.c (Q.inv 1)) (.add (.mul (.c (Q.zero)) (.add (.mul (.v 2) (.c (Q.zero))) (.mul (.v 3) (.c (Q.zero))))) (.mul (.c (Q.zero)) (.add (.mul (.v 0) (.c (Q.zero))) (.mul (.v 1) (.c (Q.zero)))))))) (.mul (.c (Q.zero)) (.add (.mul (.v 2) (.c (Q.zero))) (.mul (.v 3) (.c (Q.zero)))))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨(⟨Q.zero, Q.zero⟩ : Pt), vb16⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun x y => (have h := (pqQ [x, y] (.mul (.c (qi 4)) (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.v 0) (.v 1))) (.mul (.v 1) (.v 1)))) (.add (.mul (.sub (.add (.v 0) (.v 0)) (.v 1)) (.sub (.add (.v 0) (.v 0)) (.v 1))) (.mul (.c (qi 3)) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p => ⟨(have h := (pqQ [p.x, p.y] (.mul (.c (Q.zero)) (.v 0)) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [p.x, p.y] (.mul (.c (Q.zero)) (.v 1)) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ zero ip _ _ h1 h2 => ⟨zero, fun O hO => (congrArg (ip zero) (h2 O hO)).trans (h1 zero)⟩)),
    (by
      as_aux_lemma =>
        exact (vb17)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by
            intro σ P law hist h0 hl hs n
            induction n with
            | zero => exact h0
            | succ n ih => exact (hs n).trans ((congrArg (law n) ih).trans (hl n)))),
    (by
      as_aux_lemma =>
        exact (by
            intro σ P hist h0 hs n
            induction n with
            | zero => exact h0
            | succ n ih => exact (hs n).trans ih)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ ⟨n, hn⟩ h => hn (h n))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by
            intro σ _ P hist h0 ⟨n, hn⟩
            have key : ∀ n, hist n ≠ P → ∃ m, hist m = P ∧ hist (m + 1) ≠ P := by
              intro n
              induction n with
              | zero => intro h; exact absurd h0 h
              | succ k ih =>
                intro h
                match decEq (hist k) P with
                | isTrue hk => exact ⟨k, hk, h⟩
                | isFalse hk => exact ih hk
            match key n hn with
            | ⟨m, hm, hm1⟩ => exact ⟨m, hm, hm1, fun law hl he => hm1 (he.trans ((congrArg law hm).trans hl))⟩)),
    (by
      as_aux_lemma =>
        exact (by
            intro σ _ P hist hno h0 n
            induction n with
            | zero => exact h0
            | succ k ih =>
              match decEq (hist (k + 1)) P with
              | isTrue h => exact h
              | isFalse h => exact absurd ⟨k, ih, h⟩ hno)),
    (by
      as_aux_lemma =>
        exact (fun _ _ act F P hP hF hfix => ⟨fun g => (hF g P).symm.trans (congrArg F (hP g)), hfix (F P) (fun g => (hF g P).symm.trans (congrArg F (hP g)))⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ act F P hP hF hfix y ⟨g, hg⟩ he => hg (he ▸ (hF g P).symm.trans (congrArg F (hP g))))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun _ h hn => hn h)),
    (by
      as_aux_lemma =>
        exact (fun K c h1 h2 => match h2 c with | ⟨n, hn⟩ => Nat.lt_irrefl n (Nat.lt_of_le_of_lt (h1 n) hn))),
    (by
      as_aux_lemma =>
        exact (fun K c0 h B => ⟨B + c0 + 1, match Nat.lt_or_ge B (K (B + c0 + 1)) with
              | Or.inl hl => hl
              | Or.inr hg => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self (B + c0)) (Nat.le_trans (h (B + c0 + 1)) (Nat.add_le_add_right hg c0))) (Nat.lt_irrefl (B + c0))⟩)),
    (by
      as_aux_lemma =>
        exact (va17)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ h hP s hs hf => hP ((h s hs) ▸ hf))),
    (by
      as_aux_lemma =>
        exact (⟨vb35, vb38, vb37⟩)),
    (by
      as_aux_lemma =>
        exact (vb32)),
    (by
      as_aux_lemma =>
        exact (vb33)),
    (by
      as_aux_lemma =>
        exact (⟨vb36, vb37, vb38, vb35⟩)),
    (by
      as_aux_lemma =>
        exact (⟨vb36, vb37⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h e he v hc => he (h e v hc))),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ flux h1 h2 x => (h1 x).symm.trans (h2 (fun y => y = x)), fun w => (have h := (pqQ [w.getD 0 Q.zero, w.getD 1 Q.zero, w.getD 2 Q.zero, w.getD 3 Q.zero, w.getD 4 Q.zero, w.getD 5 Q.zero, w.getD 6 Q.zero, w.getD 7 Q.zero, w.getD 8 Q.zero, w.getD 9 Q.zero, w.getD 10 Q.zero, w.getD 11 Q.zero, w.getD 12 Q.zero, w.getD 13 Q.zero, w.getD 14 Q.zero, w.getD 15 Q.zero, w.getD 16 Q.zero, w.getD 17 Q.zero, w.getD 18 Q.zero, w.getD 19 Q.zero, w.getD 20 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.neg (.v 0))) (.v 6)) (.v 7)) (.v 8)) (.v 9)) (.v 10)) (.neg (.v 1))) (.neg (.v 6))) (.v 11)) (.v 12)) (.v 13)) (.v 14)) (.neg (.v 2))) (.neg (.v 7))) (.neg (.v 11))) (.v 15)) (.v 16)) (.v 17)) (.neg (.v 3))) (.neg (.v 8))) (.neg (.v 12))) (.neg (.v 15))) (.v 18)) (.v 19)) (.neg (.v 4))) (.neg (.v 9))) (.neg (.v 13))) (.neg (.v 16))) (.neg (.v 18))) (.v 20)) (.neg (.v 5))) (.neg (.v 10))) (.neg (.v 14))) (.neg (.v 17))) (.neg (.v 19))) (.neg (.v 20))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun l h D r => (have h := (pqQ [l, h, D, r] (.sub (.add (.mul (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.add (.mul (.v 0) (.v 2)) (.v 3))) (.mul (.v 1) (.v 2)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun a b w => (have h := (pqQ [a, b, w] (.neg (.sub (.add (.mul (.v 0) (.neg (.mul (.v 2) (.v 0)))) (.mul (.neg (.v 1)) (.mul (.v 2) (.v 1)))) (.add (.mul (.v 0) (.mul (.v 2) (.v 0))) (.mul (.v 1) (.mul (.v 2) (.v 1)))))) (.mul (.mul (.c (qi 2)) (.v 2)) (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h), fun a b w => (have h := (pqQ [a, b, w] (.sub (.sub (.mul (.v 0) (.mul (.v 2) (.v 1))) (.mul (.neg (.v 1)) (.neg (.mul (.v 2) (.v 0))))) (.sub (.mul (.v 0) (.mul (.v 2) (.v 1))) (.mul (.v 1) (.mul (.v 2) (.v 0))))) (.c (Q.zero)) (by decide +kernel)); h), va25⟩)),
    (by
      as_aux_lemma =>
        exact (⟨vb47, vb48, vb49⟩)),
    (by
      as_aux_lemma =>
        exact (⟨vb47, vb48, vb49⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ h a _ _ => h a)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h a _ _ => h a)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h => ⟨h, fun e hn he => hn (h e he)⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h c hc e he v hcv => he (h c hc e v hcv))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h ⟨c, hc, e, v, hne, hcv⟩ => hne (h c hc e v hcv))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun m => ⟨(have h := (pqQ [m.getD 0 Q.zero, m.getD 1 Q.zero, m.getD 2 Q.zero, m.getD 3 Q.zero, m.getD 4 Q.zero, m.getD 5 Q.zero, m.getD 6 Q.zero, m.getD 7 Q.zero, m.getD 8 Q.zero, m.getD 9 Q.zero, m.getD 10 Q.zero, m.getD 11 Q.zero] (.add (.add (.add (.mul (.v 0) (.add (.sub (.mul (.v 1) (.sub (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 10)))) (.mul (.v 2) (.sub (.mul (.v 5) (.v 11)) (.mul (.v 7) (.v 9))))) (.mul (.v 3) (.sub (.mul (.v 5) (.v 10)) (.mul (.v 6) (.v 9)))))) (.mul (.v 1) (.neg (.add (.sub (.mul (.v 0) (.sub (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 10)))) (.mul (.v 2) (.sub (.mul (.v 4) (.v 11)) (.mul (.v 7) (.v 8))))) (.mul (.v 3) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 6) (.v 8)))))))) (.mul (.v 2) (.add (.sub (.mul (.v 0) (.sub (.mul (.v 5) (.v 11)) (.mul (.v 7) (.v 9)))) (.mul (.v 1) (.sub (.mul (.v 4) (.v 11)) (.mul (.v 7) (.v 8))))) (.mul (.v 3) (.sub (.mul (.v 4) (.v 9)) (.mul (.v 5) (.v 8))))))) (.mul (.v 3) (.neg (.add (.sub (.mul (.v 0) (.sub (.mul (.v 5) (.v 10)) (.mul (.v 6) (.v 9)))) (.mul (.v 1) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 6) (.v 8))))) (.mul (.v 2) (.sub (.mul (.v 4) (.v 9)) (.mul (.v 5) (.v 8)))))))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [m.getD 0 Q.zero, m.getD 1 Q.zero, m.getD 2 Q.zero, m.getD 3 Q.zero, m.getD 4 Q.zero, m.getD 5 Q.zero, m.getD 6 Q.zero, m.getD 7 Q.zero, m.getD 8 Q.zero, m.getD 9 Q.zero, m.getD 10 Q.zero, m.getD 11 Q.zero] (.add (.add (.add (.mul (.v 4) (.add (.sub (.mul (.v 1) (.sub (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 10)))) (.mul (.v 2) (.sub (.mul (.v 5) (.v 11)) (.mul (.v 7) (.v 9))))) (.mul (.v 3) (.sub (.mul (.v 5) (.v 10)) (.mul (.v 6) (.v 9)))))) (.mul (.v 5) (.neg (.add (.sub (.mul (.v 0) (.sub (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 10)))) (.mul (.v 2) (.sub (.mul (.v 4) (.v 11)) (.mul (.v 7) (.v 8))))) (.mul (.v 3) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 6) (.v 8)))))))) (.mul (.v 6) (.add (.sub (.mul (.v 0) (.sub (.mul (.v 5) (.v 11)) (.mul (.v 7) (.v 9)))) (.mul (.v 1) (.sub (.mul (.v 4) (.v 11)) (.mul (.v 7) (.v 8))))) (.mul (.v 3) (.sub (.mul (.v 4) (.v 9)) (.mul (.v 5) (.v 8))))))) (.mul (.v 7) (.neg (.add (.sub (.mul (.v 0) (.sub (.mul (.v 5) (.v 10)) (.mul (.v 6) (.v 9)))) (.mul (.v 1) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 6) (.v 8))))) (.mul (.v 2) (.sub (.mul (.v 4) (.v 9)) (.mul (.v 5) (.v 8)))))))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [m.getD 0 Q.zero, m.getD 1 Q.zero, m.getD 2 Q.zero, m.getD 3 Q.zero, m.getD 4 Q.zero, m.getD 5 Q.zero, m.getD 6 Q.zero, m.getD 7 Q.zero, m.getD 8 Q.zero, m.getD 9 Q.zero, m.getD 10 Q.zero, m.getD 11 Q.zero] (.add (.add (.add (.mul (.v 8) (.add (.sub (.mul (.v 1) (.sub (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 10)))) (.mul (.v 2) (.sub (.mul (.v 5) (.v 11)) (.mul (.v 7) (.v 9))))) (.mul (.v 3) (.sub (.mul (.v 5) (.v 10)) (.mul (.v 6) (.v 9)))))) (.mul (.v 9) (.neg (.add (.sub (.mul (.v 0) (.sub (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 10)))) (.mul (.v 2) (.sub (.mul (.v 4) (.v 11)) (.mul (.v 7) (.v 8))))) (.mul (.v 3) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 6) (.v 8)))))))) (.mul (.v 10) (.add (.sub (.mul (.v 0) (.sub (.mul (.v 5) (.v 11)) (.mul (.v 7) (.v 9)))) (.mul (.v 1) (.sub (.mul (.v 4) (.v 11)) (.mul (.v 7) (.v 8))))) (.mul (.v 3) (.sub (.mul (.v 4) (.v 9)) (.mul (.v 5) (.v 8))))))) (.mul (.v 11) (.neg (.add (.sub (.mul (.v 0) (.sub (.mul (.v 5) (.v 10)) (.mul (.v 6) (.v 9)))) (.mul (.v 1) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 6) (.v 8))))) (.mul (.v 2) (.sub (.mul (.v 4) (.v 9)) (.mul (.v 5) (.v 8)))))))) (.c (Q.zero)) (by decide +kernel)); h)⟩, rfl⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, by decide +kernel, fun p => ⟨(have h := (pqQ [p.x, p.y] (.add (.add (.v 0) (.neg (.v 1))) (.neg (.sub (.v 0) (.v 1)))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [p.x, p.y] (.add (.add (.v 1) (.sub (.v 0) (.v 1))) (.sub (.neg (.v 1)) (.sub (.v 0) (.v 1)))) (.c (Q.zero)) (by decide +kernel)); h)⟩⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun c => (have h := (pqQ [c] (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.c (Q.zero)))))))) (.mul (.c (qi 6)) (.v 0)) (by decide +kernel)); h), fun g => (have h := (pqQ [g] (.mul (.mul (.v 0) (.c (Q.recip (qi 6)))) (.c (qi 6))) (.v 0) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 7) (.v 7))) (.mul (.v 1) (.mul (.v 8) (.v 8)))) (.mul (.v 2) (.mul (.v 9) (.v 9)))) (.mul (.v 3) (.mul (.v 10) (.v 10)))) (.mul (.v 4) (.mul (.v 11) (.v 11)))) (.mul (.v 5) (.mul (.v 12) (.v 12)))) (.mul (.v 6) (.mul (.v 13) (.v 13)))) (.mul (.mul (.c (qi 2)) (.v 14)) (.mul (.v 7) (.v 8)))) (.mul (.mul (.c (qi 2)) (.v 15)) (.mul (.v 7) (.v 9)))) (.mul (.mul (.c (qi 2)) (.v 16)) (.mul (.v 7) (.v 10)))) (.mul (.mul (.c (qi 2)) (.v 17)) (.mul (.v 7) (.v 11)))) (.mul (.mul (.c (qi 2)) (.v 18)) (.mul (.v 7) (.v 12)))) (.mul (.mul (.c (qi 2)) (.v 19)) (.mul (.v 7) (.v 13)))) (.mul (.mul (.c (qi 2)) (.v 20)) (.mul (.v 8) (.v 9)))) (.mul (.mul (.c (qi 2)) (.v 21)) (.mul (.v 8) (.v 10)))) (.mul (.mul (.c (qi 2)) (.v 22)) (.mul (.v 8) (.v 11)))) (.mul (.mul (.c (qi 2)) (.v 23)) (.mul (.v 8) (.v 12)))) (.mul (.mul (.c (qi 2)) (.v 24)) (.mul (.v 8) (.v 13)))) (.mul (.mul (.c (qi 2)) (.v 25)) (.mul (.v 9) (.v 10)))) (.mul (.mul (.c (qi 2)) (.v 26)) (.mul (.v 9) (.v 11)))) (.mul (.mul (.c (qi 2)) (.v 27)) (.mul (.v 9) (.v 12)))) (.mul (.mul (.c (qi 2)) (.v 28)) (.mul (.v 9) (.v 13)))) (.mul (.mul (.c (qi 2)) (.v 29)) (.mul (.v 10) (.v 11)))) (.mul (.mul (.c (qi 2)) (.v 30)) (.mul (.v 10) (.v 12)))) (.mul (.mul (.c (qi 2)) (.v 31)) (.mul (.v 10) (.v 13)))) (.mul (.mul (.c (qi 2)) (.v 32)) (.mul (.v 11) (.v 12)))) (.mul (.mul (.c (qi 2)) (.v 33)) (.mul (.v 11) (.v 13)))) (.mul (.mul (.c (qi 2)) (.v 34)) (.mul (.v 12) (.v 13)))) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 0) (.v 14)) (.v 15)) (.v 16)) (.v 17)) (.v 18)) (.v 19)) (.mul (.v 7) (.v 7))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 1) (.v 14)) (.v 20)) (.v 21)) (.v 22)) (.v 23)) (.v 24)) (.mul (.v 8) (.v 8)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 2) (.v 15)) (.v 20)) (.v 25)) (.v 26)) (.v 27)) (.v 28)) (.mul (.v 9) (.v 9)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 3) (.v 16)) (.v 21)) (.v 25)) (.v 29)) (.v 30)) (.v 31)) (.mul (.v 10) (.v 10)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 4) (.v 17)) (.v 22)) (.v 26)) (.v 29)) (.v 32)) (.v 33)) (.mul (.v 11) (.v 11)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 5) (.v 18)) (.v 23)) (.v 27)) (.v 30)) (.v 32)) (.v 34)) (.mul (.v 12) (.v 12)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 6) (.v 19)) (.v 24)) (.v 28)) (.v 31)) (.v 33)) (.v 34)) (.mul (.v 13) (.v 13)))) (.mul (.v 14) (.mul (.add (.v 7) (.v 8)) (.add (.v 7) (.v 8))))) (.mul (.v 15) (.mul (.add (.v 7) (.v 9)) (.add (.v 7) (.v 9))))) (.mul (.v 16) (.mul (.add (.v 7) (.v 10)) (.add (.v 7) (.v 10))))) (.mul (.v 17) (.mul (.add (.v 7) (.v 11)) (.add (.v 7) (.v 11))))) (.mul (.v 18) (.mul (.add (.v 7) (.v 12)) (.add (.v 7) (.v 12))))) (.mul (.v 19) (.mul (.add (.v 7) (.v 13)) (.add (.v 7) (.v 13))))) (.mul (.v 20) (.mul (.add (.v 8) (.v 9)) (.add (.v 8) (.v 9))))) (.mul (.v 21) (.mul (.add (.v 8) (.v 10)) (.add (.v 8) (.v 10))))) (.mul (.v 22) (.mul (.add (.v 8) (.v 11)) (.add (.v 8) (.v 11))))) (.mul (.v 23) (.mul (.add (.v 8) (.v 12)) (.add (.v 8) (.v 12))))) (.mul (.v 24) (.mul (.add (.v 8) (.v 13)) (.add (.v 8) (.v 13))))) (.mul (.v 25) (.mul (.add (.v 9) (.v 10)) (.add (.v 9) (.v 10))))) (.mul (.v 26) (.mul (.add (.v 9) (.v 11)) (.add (.v 9) (.v 11))))) (.mul (.v 27) (.mul (.add (.v 9) (.v 12)) (.add (.v 9) (.v 12))))) (.mul (.v 28) (.mul (.add (.v 9) (.v 13)) (.add (.v 9) (.v 13))))) (.mul (.v 29) (.mul (.add (.v 10) (.v 11)) (.add (.v 10) (.v 11))))) (.mul (.v 30) (.mul (.add (.v 10) (.v 12)) (.add (.v 10) (.v 12))))) (.mul (.v 31) (.mul (.add (.v 10) (.v 13)) (.add (.v 10) (.v 13))))) (.mul (.v 32) (.mul (.add (.v 11) (.v 12)) (.add (.v 11) (.v 12))))) (.mul (.v 33) (.mul (.add (.v 11) (.v 13)) (.add (.v 11) (.v 13))))) (.mul (.v 34) (.mul (.add (.v 12) (.v 13)) (.add (.v 12) (.v 13))))) (by decide +kernel)); h), fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 7) (.v 7))) (.mul (.v 1) (.mul (.v 8) (.v 8)))) (.mul (.v 2) (.mul (.v 9) (.v 9)))) (.mul (.v 3) (.mul (.v 10) (.v 10)))) (.mul (.v 4) (.mul (.v 11) (.v 11)))) (.mul (.v 5) (.mul (.v 12) (.v 12)))) (.mul (.v 6) (.mul (.v 13) (.v 13)))) (.neg (.mul (.mul (.c (qi 2)) (.v 14)) (.mul (.v 7) (.v 8))))) (.neg (.mul (.mul (.c (qi 2)) (.v 15)) (.mul (.v 7) (.v 9))))) (.neg (.mul (.mul (.c (qi 2)) (.v 16)) (.mul (.v 7) (.v 10))))) (.neg (.mul (.mul (.c (qi 2)) (.v 17)) (.mul (.v 7) (.v 11))))) (.neg (.mul (.mul (.c (qi 2)) (.v 18)) (.mul (.v 7) (.v 12))))) (.neg (.mul (.mul (.c (qi 2)) (.v 19)) (.mul (.v 7) (.v 13))))) (.neg (.mul (.mul (.c (qi 2)) (.v 20)) (.mul (.v 8) (.v 9))))) (.neg (.mul (.mul (.c (qi 2)) (.v 21)) (.mul (.v 8) (.v 10))))) (.neg (.mul (.mul (.c (qi 2)) (.v 22)) (.mul (.v 8) (.v 11))))) (.neg (.mul (.mul (.c (qi 2)) (.v 23)) (.mul (.v 8) (.v 12))))) (.neg (.mul (.mul (.c (qi 2)) (.v 24)) (.mul (.v 8) (.v 13))))) (.neg (.mul (.mul (.c (qi 2)) (.v 25)) (.mul (.v 9) (.v 10))))) (.neg (.mul (.mul (.c (qi 2)) (.v 26)) (.mul (.v 9) (.v 11))))) (.neg (.mul (.mul (.c (qi 2)) (.v 27)) (.mul (.v 9) (.v 12))))) (.neg (.mul (.mul (.c (qi 2)) (.v 28)) (.mul (.v 9) (.v 13))))) (.neg (.mul (.mul (.c (qi 2)) (.v 29)) (.mul (.v 10) (.v 11))))) (.neg (.mul (.mul (.c (qi 2)) (.v 30)) (.mul (.v 10) (.v 12))))) (.neg (.mul (.mul (.c (qi 2)) (.v 31)) (.mul (.v 10) (.v 13))))) (.neg (.mul (.mul (.c (qi 2)) (.v 32)) (.mul (.v 11) (.v 12))))) (.neg (.mul (.mul (.c (qi 2)) (.v 33)) (.mul (.v 11) (.v 13))))) (.neg (.mul (.mul (.c (qi 2)) (.v 34)) (.mul (.v 12) (.v 13))))) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 0) (.v 14)) (.v 15)) (.v 16)) (.v 17)) (.v 18)) (.v 19)) (.mul (.v 7) (.v 7))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 1) (.v 14)) (.v 20)) (.v 21)) (.v 22)) (.v 23)) (.v 24)) (.mul (.v 8) (.v 8)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 2) (.v 15)) (.v 20)) (.v 25)) (.v 26)) (.v 27)) (.v 28)) (.mul (.v 9) (.v 9)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 3) (.v 16)) (.v 21)) (.v 25)) (.v 29)) (.v 30)) (.v 31)) (.mul (.v 10) (.v 10)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 4) (.v 17)) (.v 22)) (.v 26)) (.v 29)) (.v 32)) (.v 33)) (.mul (.v 11) (.v 11)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 5) (.v 18)) (.v 23)) (.v 27)) (.v 30)) (.v 32)) (.v 34)) (.mul (.v 12) (.v 12)))) (.mul (.sub (.sub (.sub (.sub (.sub (.sub (.v 6) (.v 19)) (.v 24)) (.v 28)) (.v 31)) (.v 33)) (.v 34)) (.mul (.v 13) (.v 13)))) (.mul (.v 14) (.mul (.sub (.v 7) (.v 8)) (.sub (.v 7) (.v 8))))) (.mul (.v 15) (.mul (.sub (.v 7) (.v 9)) (.sub (.v 7) (.v 9))))) (.mul (.v 16) (.mul (.sub (.v 7) (.v 10)) (.sub (.v 7) (.v 10))))) (.mul (.v 17) (.mul (.sub (.v 7) (.v 11)) (.sub (.v 7) (.v 11))))) (.mul (.v 18) (.mul (.sub (.v 7) (.v 12)) (.sub (.v 7) (.v 12))))) (.mul (.v 19) (.mul (.sub (.v 7) (.v 13)) (.sub (.v 7) (.v 13))))) (.mul (.v 20) (.mul (.sub (.v 8) (.v 9)) (.sub (.v 8) (.v 9))))) (.mul (.v 21) (.mul (.sub (.v 8) (.v 10)) (.sub (.v 8) (.v 10))))) (.mul (.v 22) (.mul (.sub (.v 8) (.v 11)) (.sub (.v 8) (.v 11))))) (.mul (.v 23) (.mul (.sub (.v 8) (.v 12)) (.sub (.v 8) (.v 12))))) (.mul (.v 24) (.mul (.sub (.v 8) (.v 13)) (.sub (.v 8) (.v 13))))) (.mul (.v 25) (.mul (.sub (.v 9) (.v 10)) (.sub (.v 9) (.v 10))))) (.mul (.v 26) (.mul (.sub (.v 9) (.v 11)) (.sub (.v 9) (.v 11))))) (.mul (.v 27) (.mul (.sub (.v 9) (.v 12)) (.sub (.v 9) (.v 12))))) (.mul (.v 28) (.mul (.sub (.v 9) (.v 13)) (.sub (.v 9) (.v 13))))) (.mul (.v 29) (.mul (.sub (.v 10) (.v 11)) (.sub (.v 10) (.v 11))))) (.mul (.v 30) (.mul (.sub (.v 10) (.v 12)) (.sub (.v 10) (.v 12))))) (.mul (.v 31) (.mul (.sub (.v 10) (.v 13)) (.sub (.v 10) (.v 13))))) (.mul (.v 32) (.mul (.sub (.v 11) (.v 12)) (.sub (.v 11) (.v 12))))) (.mul (.v 33) (.mul (.sub (.v 11) (.v 13)) (.sub (.v 11) (.v 13))))) (.mul (.v 34) (.mul (.sub (.v 12) (.v 13)) (.sub (.v 12) (.v 13))))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by
            intro g ξ h0 hinc
            constructor
            · intro h i hi
              cases hx : ξ i with
              | zero => rfl
              | succ k =>
                have h1 : g i 0 < g i (k + 1) := hinc i 0 (k + 1) (Nat.zero_lt_succ k)
                have h2 : g i (ξ i) = 0 := h i hi
                rw [hx] at h2
                rw [h0 i, h2] at h1
                exact absurd h1 (Nat.lt_irrefl 0)
            · intro h i hi
              rw [h i hi]
              exact h0 i)),
    (by
      as_aux_lemma =>
        exact (⟨fun c K s => (have h := (pqQ [c, K, s] (.sub (.mul (.v 0) (.v 2)) (.mul (.v 1) (.mul (.v 2) (.v 2)))) (.mul (.v 2) (.sub (.v 0) (.mul (.v 1) (.v 2)))) (by decide +kernel)); h), fun _ _ s hs h => Nat.mul_lt_mul_of_lt_of_le h (Nat.le_refl s) hs⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ h1 h2 => ⟨fun i hi => ⟨h1 i hi, fun z => h2 z i hi⟩, ⟨fun hall => h1 0 (by decide) (hall 0 (by decide)), h2⟩⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun a0 a1 a2 a3 b0 b1 b2 b3 => (have h := (pqQ [a0, a1, a2, a3, b0, b1, b2, b3] (.sub (.mul (.add (.mul (.v 0) (.v 4)) (.mul (.v 1) (.v 6))) (.add (.mul (.v 2) (.v 5)) (.mul (.v 3) (.v 7)))) (.mul (.add (.mul (.v 0) (.v 5)) (.mul (.v 1) (.v 7))) (.add (.mul (.v 2) (.v 4)) (.mul (.v 3) (.v 6))))) (.mul (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (by decide +kernel)); h), by
            intro a b ha hb h
            match a, b, ha, hb, h with
            | 0, _, ha, _, _ => exact absurd ha (Nat.not_succ_le_zero 0)
            | _, 0, _, hb, _ => exact absurd hb (Nat.not_succ_le_zero 0)
            | 1, 1, _, _, _ => exact ⟨rfl, rfl⟩
            | 1, m + 2, _, _, h => exact absurd h (fun h' => Nat.noConfusion (Nat.succ.inj h'))
            | k + 2, m + 1, _, _, h => exact absurd h (fun h' => Nat.noConfusion (Nat.succ.inj h'))⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun E g V W => (have h := (pqQ [E, g, V, W] (.add (.mul (.mul (.v 1) (.v 0)) (.v 2)) (.mul (.v 0) (.v 3))) (.mul (.v 0) (.add (.v 3) (.mul (.v 1) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h ⟨s, hs⟩ => ⟨s, h s hs⟩)),
    (by
      as_aux_lemma =>
        exact (vc14)),
    (by
      as_aux_lemma =>
        exact (by
            intro c x r hc hx
            match c, x, hc, hx with
            | 0, _, hc, _ => exact absurd hc (Nat.lt_irrefl 0)
            | _, 0, _, hx => exact absurd hx (Nat.lt_irrefl 0)
            | k + 1, m + 1, _, _ => exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left ((k + 1) * (m + 1)) r))),
    (by
      as_aux_lemma =>
        exact (vc16)),
    (by
      as_aux_lemma =>
        exact (vc17)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ hXY h Z hYZ hcl => h Z (fun x hx => hYZ x (hXY x hx)) hcl)),
    (by
      as_aux_lemma =>
        exact (by
            intro F R E L hL
            have key : ∀ n k, k < n → Cn R E (L k) := by
              intro n
              induction n with
              | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
              | succ n ih =>
                intro k hk
                match Nat.lt_or_ge k n with
                | Or.inl h => exact ih k h
                | Or.inr h =>
                  have hkn : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) h
                  rw [hkn]
                  match hL n with
                  | Or.inl hE => exact fun Y hEY _ => hEY (L n) hE
                  | Or.inr hC => exact fun Y hEY hcl => hC Y (fun φ ⟨k', hk', he⟩ => Eq.mpr (congrArg Y he) (ih k' hk' Y hEY hcl)) hcl
            intro n
            exact key (n + 1) n (Nat.lt_succ_self n))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ φ h he _ hUY _ => hUY φ (h φ he))),
    (by
      as_aux_lemma =>
        exact (vc9)),
    (by
      as_aux_lemma =>
        exact (vc10)),
    (by
      as_aux_lemma =>
        exact (fun c => (have h := (pqQ [c] (.mul (.c (Q.recip (qi 6))) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.add (.v 0) (.c (Q.zero))))))))) (.v 0) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨vc10, vc9⟩)),
    (by
      as_aux_lemma =>
        exact (vb6)),
    (by
      as_aux_lemma =>
        exact (fun F R E U h1 h2 φ => ⟨va21 F R U φ, (vb6 F R E U h1 h2 φ).symm⟩)),
    (by
      as_aux_lemma =>
        exact (fun F R E => ⟨fun T hT h1 h2 φ => ⟨h1 φ, fun hE => (hT φ).2 (fun Y hTY hcl => hE Y (fun e he => h2 e he Y hTY hcl) hcl)⟩, ⟨Cn R E, fun φ => (va21 F R E φ).symm, fun _ h => h, fun e he => fun Y hY _ => hY e (fun Z hEZ _ => hEZ e he)⟩⟩)),
    (by
      as_aux_lemma =>
        exact (fun F R E T hT hne ⟨h1, h2⟩ => hne ((vc34 F R E).1 T hT h1 h2))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (vb16)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ => ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2⟩)),
    (by
      as_aux_lemma =>
        exact (by
            have h0 : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0 := fun a b h =>
              match a, b, h with
              | 0, 0, _ => ⟨rfl, rfl⟩
              | _, _ + 1, h => Nat.noConfusion h
              | _ + 1, 0, h => Nat.noConfusion h
            have hsq : ∀ a : Nat, a * a = 0 → a = 0 := fun a h =>
              match a, h with
              | 0, _ => rfl
              | _ + 1, h => Nat.noConfusion h
            intro xs
            induction xs with
            | nil => exact ⟨fun _ x hx => nomatch hx, fun _ => rfl⟩
            | cons a t ih =>
              constructor
              · intro h x hx
                have hh : a * a + t.foldr (fun x s => x * x + s) 0 = 0 := h
                match hx with
                | List.Mem.head _ => exact hsq a (h0 _ _ hh).1
                | List.Mem.tail _ hx' => exact ih.1 (h0 _ _ hh).2 x hx'
              · intro h
                have ha : a = 0 := h a (List.Mem.head t)
                have ht : t.foldr (fun x s => x * x + s) 0 = 0 := ih.2 (fun x hx => h x (List.Mem.tail a hx))
                show a * a + t.foldr (fun x s => x * x + s) 0 = 0
                rw [ha, ht])),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun G m1 m2 r => (have h := (pqQ [G, m1, m2, Q.recip r] (.mul (.neg (.mul (.v 0) (.mul (.v 1) (.v 2)))) (.mul (.c (Q.one)) (.v 3))) (.mul (.neg (.mul (.v 0) (.mul (.v 1) (.v 2)))) (.v 3)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ => ⟨fun _ h => Or.inl h, Or.inr rfl⟩)),
    (by
      as_aux_lemma =>
        exact (by
            have h0 : ∀ a b : Nat, nmax a b = 0 → a = 0 ∧ b = 0 := fun a b h =>
              match a, b, h with
              | 0, 0, _ => ⟨rfl, rfl⟩
              | 0, _ + 1, h => Nat.noConfusion h
              | _ + 1, 0, h => Nat.noConfusion h
              | _ + 1, _ + 1, h => Nat.noConfusion h
            intro xs
            induction xs with
            | nil => exact ⟨fun _ x hx => nomatch hx, fun _ => rfl⟩
            | cons a t ih =>
              constructor
              · intro h x hx
                have hh : nmax a (t.foldr nmax 0) = 0 := h
                match hx with
                | List.Mem.head _ => exact (h0 _ _ hh).1
                | List.Mem.tail _ hx' => exact ih.1 (h0 _ _ hh).2 x hx'
              · intro h
                have ha : a = 0 := h a (List.Mem.head t)
                have ht : t.foldr nmax 0 = 0 := ih.2 (fun x hx => h x (List.Mem.tail a hx))
                show nmax a (t.foldr nmax 0) = 0
                rw [ha, ht])),
    (by
      as_aux_lemma =>
        exact (fun m v => (have h := (pqQ [m, v] (.mul (.neg (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.c (qi (-1))))) (.mul (.v 1) (.v 1))) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 1) (.v 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 21) (.v 22))) (.mul (.v 1) (.mul (.v 21) (.v 23)))) (.mul (.v 2) (.mul (.v 21) (.v 24)))) (.mul (.v 3) (.mul (.v 21) (.v 25)))) (.mul (.v 4) (.mul (.v 21) (.v 26)))) (.mul (.v 5) (.mul (.v 21) (.v 27)))) (.mul (.v 6) (.mul (.v 22) (.v 23)))) (.mul (.v 7) (.mul (.v 22) (.v 24)))) (.mul (.v 8) (.mul (.v 22) (.v 25)))) (.mul (.v 9) (.mul (.v 22) (.v 26)))) (.mul (.v 10) (.mul (.v 22) (.v 27)))) (.mul (.v 11) (.mul (.v 23) (.v 24)))) (.mul (.v 12) (.mul (.v 23) (.v 25)))) (.mul (.v 13) (.mul (.v 23) (.v 26)))) (.mul (.v 14) (.mul (.v 23) (.v 27)))) (.mul (.v 15) (.mul (.v 24) (.v 25)))) (.mul (.v 16) (.mul (.v 24) (.v 26)))) (.mul (.v 17) (.mul (.v 24) (.v 27)))) (.mul (.v 18) (.mul (.v 25) (.v 26)))) (.mul (.v 19) (.mul (.v 25) (.v 27)))) (.mul (.v 20) (.mul (.v 26) (.v 27)))) (.mul (.c (Q.inv 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 21) (.v 22))) (.mul (.v 1) (.mul (.v 21) (.v 23)))) (.mul (.v 2) (.mul (.v 21) (.v 24)))) (.mul (.v 3) (.mul (.v 21) (.v 25)))) (.mul (.v 4) (.mul (.v 21) (.v 26)))) (.mul (.v 5) (.mul (.v 21) (.v 27)))) (.mul (.v 0) (.mul (.v 22) (.v 21)))) (.mul (.v 6) (.mul (.v 22) (.v 23)))) (.mul (.v 7) (.mul (.v 22) (.v 24)))) (.mul (.v 8) (.mul (.v 22) (.v 25)))) (.mul (.v 9) (.mul (.v 22) (.v 26)))) (.mul (.v 10) (.mul (.v 22) (.v 27)))) (.mul (.v 1) (.mul (.v 23) (.v 21)))) (.mul (.v 6) (.mul (.v 23) (.v 22)))) (.mul (.v 11) (.mul (.v 23) (.v 24)))) (.mul (.v 12) (.mul (.v 23) (.v 25)))) (.mul (.v 13) (.mul (.v 23) (.v 26)))) (.mul (.v 14) (.mul (.v 23) (.v 27)))) (.mul (.v 2) (.mul (.v 24) (.v 21)))) (.mul (.v 7) (.mul (.v 24) (.v 22)))) (.mul (.v 11) (.mul (.v 24) (.v 23)))) (.mul (.v 15) (.mul (.v 24) (.v 25)))) (.mul (.v 16) (.mul (.v 24) (.v 26)))) (.mul (.v 17) (.mul (.v 24) (.v 27)))) (.mul (.v 3) (.mul (.v 25) (.v 21)))) (.mul (.v 8) (.mul (.v 25) (.v 22)))) (.mul (.v 12) (.mul (.v 25) (.v 23)))) (.mul (.v 15) (.mul (.v 25) (.v 24)))) (.mul (.v 18) (.mul (.v 25) (.v 26)))) (.mul (.v 19) (.mul (.v 25) (.v 27)))) (.mul (.v 4) (.mul (.v 26) (.v 21)))) (.mul (.v 9) (.mul (.v 26) (.v 22)))) (.mul (.v 13) (.mul (.v 26) (.v 23)))) (.mul (.v 16) (.mul (.v 26) (.v 24)))) (.mul (.v 18) (.mul (.v 26) (.v 25)))) (.mul (.v 20) (.mul (.v 26) (.v 27)))) (.mul (.v 5) (.mul (.v 27) (.v 21)))) (.mul (.v 10) (.mul (.v 27) (.v 22)))) (.mul (.v 14) (.mul (.v 27) (.v 23)))) (.mul (.v 17) (.mul (.v 27) (.v 24)))) (.mul (.v 19) (.mul (.v 27) (.v 25)))) (.mul (.v 20) (.mul (.v 27) (.v 26))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero] (.mul (.c (Q.inv 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.add (.v 28) (.c (Q.zero))) (.mul (.v 21) (.v 21))) (.mul (.v 0) (.mul (.v 21) (.v 22)))) (.mul (.v 1) (.mul (.v 21) (.v 23)))) (.mul (.v 2) (.mul (.v 21) (.v 24)))) (.mul (.v 3) (.mul (.v 21) (.v 25)))) (.mul (.v 4) (.mul (.v 21) (.v 26)))) (.mul (.v 5) (.mul (.v 21) (.v 27)))) (.mul (.v 0) (.mul (.v 22) (.v 21)))) (.mul (.add (.v 29) (.c (Q.zero))) (.mul (.v 22) (.v 22)))) (.mul (.v 6) (.mul (.v 22) (.v 23)))) (.mul (.v 7) (.mul (.v 22) (.v 24)))) (.mul (.v 8) (.mul (.v 22) (.v 25)))) (.mul (.v 9) (.mul (.v 22) (.v 26)))) (.mul (.v 10) (.mul (.v 22) (.v 27)))) (.mul (.v 1) (.mul (.v 23) (.v 21)))) (.mul (.v 6) (.mul (.v 23) (.v 22)))) (.mul (.add (.v 30) (.c (Q.zero))) (.mul (.v 23) (.v 23)))) (.mul (.v 11) (.mul (.v 23) (.v 24)))) (.mul (.v 12) (.mul (.v 23) (.v 25)))) (.mul (.v 13) (.mul (.v 23) (.v 26)))) (.mul (.v 14) (.mul (.v 23) (.v 27)))) (.mul (.v 2) (.mul (.v 24) (.v 21)))) (.mul (.v 7) (.mul (.v 24) (.v 22)))) (.mul (.v 11) (.mul (.v 24) (.v 23)))) (.mul (.add (.v 31) (.c (Q.zero))) (.mul (.v 24) (.v 24)))) (.mul (.v 15) (.mul (.v 24) (.v 25)))) (.mul (.v 16) (.mul (.v 24) (.v 26)))) (.mul (.v 17) (.mul (.v 24) (.v 27)))) (.mul (.v 3) (.mul (.v 25) (.v 21)))) (.mul (.v 8) (.mul (.v 25) (.v 22)))) (.mul (.v 12) (.mul (.v 25) (.v 23)))) (.mul (.v 15) (.mul (.v 25) (.v 24)))) (.mul (.add (.v 32) (.c (Q.zero))) (.mul (.v 25) (.v 25)))) (.mul (.v 18) (.mul (.v 25) (.v 26)))) (.mul (.v 19) (.mul (.v 25) (.v 27)))) (.mul (.v 4) (.mul (.v 26) (.v 21)))) (.mul (.v 9) (.mul (.v 26) (.v 22)))) (.mul (.v 13) (.mul (.v 26) (.v 23)))) (.mul (.v 16) (.mul (.v 26) (.v 24)))) (.mul (.v 18) (.mul (.v 26) (.v 25)))) (.mul (.add (.v 33) (.c (Q.zero))) (.mul (.v 26) (.v 26)))) (.mul (.v 20) (.mul (.v 26) (.v 27)))) (.mul (.v 5) (.mul (.v 27) (.v 21)))) (.mul (.v 10) (.mul (.v 27) (.v 22)))) (.mul (.v 14) (.mul (.v 27) (.v 23)))) (.mul (.v 17) (.mul (.v 27) (.v 24)))) (.mul (.v 19) (.mul (.v 27) (.v 25)))) (.mul (.v 20) (.mul (.v 27) (.v 26)))) (.mul (.add (.v 34) (.c (Q.zero))) (.mul (.v 27) (.v 27))))) (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.c (Q.inv 1)) (.v 28)) (.mul (.v 21) (.v 21))) (.mul (.mul (.c (Q.inv 1)) (.v 29)) (.mul (.v 22) (.v 22)))) (.mul (.mul (.c (Q.inv 1)) (.v 30)) (.mul (.v 23) (.v 23)))) (.mul (.mul (.c (Q.inv 1)) (.v 31)) (.mul (.v 24) (.v 24)))) (.mul (.mul (.c (Q.inv 1)) (.v 32)) (.mul (.v 25) (.v 25)))) (.mul (.mul (.c (Q.inv 1)) (.v 33)) (.mul (.v 26) (.v 26)))) (.mul (.mul (.c (Q.inv 1)) (.v 34)) (.mul (.v 27) (.v 27)))) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 21) (.v 22))) (.mul (.v 1) (.mul (.v 21) (.v 23)))) (.mul (.v 2) (.mul (.v 21) (.v 24)))) (.mul (.v 3) (.mul (.v 21) (.v 25)))) (.mul (.v 4) (.mul (.v 21) (.v 26)))) (.mul (.v 5) (.mul (.v 21) (.v 27)))) (.mul (.v 6) (.mul (.v 22) (.v 23)))) (.mul (.v 7) (.mul (.v 22) (.v 24)))) (.mul (.v 8) (.mul (.v 22) (.v 25)))) (.mul (.v 9) (.mul (.v 22) (.v 26)))) (.mul (.v 10) (.mul (.v 22) (.v 27)))) (.mul (.v 11) (.mul (.v 23) (.v 24)))) (.mul (.v 12) (.mul (.v 23) (.v 25)))) (.mul (.v 13) (.mul (.v 23) (.v 26)))) (.mul (.v 14) (.mul (.v 23) (.v 27)))) (.mul (.v 15) (.mul (.v 24) (.v 25)))) (.mul (.v 16) (.mul (.v 24) (.v 26)))) (.mul (.v 17) (.mul (.v 24) (.v 27)))) (.mul (.v 18) (.mul (.v 25) (.v 26)))) (.mul (.v 19) (.mul (.v 25) (.v 27)))) (.mul (.v 20) (.mul (.v 26) (.v 27))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun m00 m01 m02 m11 m12 m22 x0 x1 x2 h => (have h := (pqQ [m00, m01, m02, m11, m12, m22, x0, x1, x2, h] (.sub (.mul (.c (Q.inv 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.add (.v 6) (.v 9)) (.add (.v 6) (.v 9)))) (.mul (.v 1) (.mul (.add (.v 6) (.v 9)) (.v 7)))) (.mul (.v 2) (.mul (.add (.v 6) (.v 9)) (.v 8)))) (.mul (.v 1) (.mul (.v 7) (.add (.v 6) (.v 9))))) (.mul (.v 3) (.mul (.v 7) (.v 7)))) (.mul (.v 4) (.mul (.v 7) (.v 8)))) (.mul (.v 2) (.mul (.v 8) (.add (.v 6) (.v 9))))) (.mul (.v 4) (.mul (.v 8) (.v 7)))) (.mul (.v 5) (.mul (.v 8) (.v 8))))) (.mul (.c (Q.inv 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 6) (.v 6))) (.mul (.v 1) (.mul (.v 6) (.v 7)))) (.mul (.v 2) (.mul (.v 6) (.v 8)))) (.mul (.v 1) (.mul (.v 7) (.v 6)))) (.mul (.v 3) (.mul (.v 7) (.v 7)))) (.mul (.v 4) (.mul (.v 7) (.v 8)))) (.mul (.v 2) (.mul (.v 8) (.v 6)))) (.mul (.v 4) (.mul (.v 8) (.v 7)))) (.mul (.v 5) (.mul (.v 8) (.v 8)))))) (.add (.mul (.v 9) (.add (.add (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.mul (.v 2) (.v 8)))) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 9) (.v 9)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun S P m k S0 A h => (have h := (pqQ [S, P, m, k, S0, A, h] (.sub (.sub (.sub (.neg (.mul (.mul (.c (Q.inv 1)) (.v 2)) (.mul (.v 1) (.v 1)))) (.mul (.mul (.c (Q.inv 1)) (.v 3)) (.mul (.sub (.add (.v 0) (.v 6)) (.v 4)) (.sub (.add (.v 0) (.v 6)) (.v 4))))) (.mul (.add (.v 0) (.v 6)) (.v 5))) (.sub (.sub (.neg (.mul (.mul (.c (Q.inv 1)) (.v 2)) (.mul (.v 1) (.v 1)))) (.mul (.mul (.c (Q.inv 1)) (.v 3)) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))))) (.mul (.v 0) (.v 5)))) (.sub (.mul (.v 6) (.sub (.neg (.mul (.v 3) (.sub (.v 0) (.v 4)))) (.v 5))) (.mul (.mul (.c (Q.inv 1)) (.v 3)) (.mul (.v 6) (.v 6)))) (by decide +kernel)); h), fun S P m k S0 A h => (have h := (pqQ [S, P, m, k, S0, A, h] (.sub (.sub (.sub (.neg (.mul (.mul (.c (Q.inv 1)) (.v 2)) (.mul (.add (.v 1) (.v 6)) (.add (.v 1) (.v 6))))) (.mul (.mul (.c (Q.inv 1)) (.v 3)) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))))) (.mul (.v 0) (.v 5))) (.sub (.sub (.neg (.mul (.mul (.c (Q.inv 1)) (.v 2)) (.mul (.v 1) (.v 1)))) (.mul (.mul (.c (Q.inv 1)) (.v 3)) (.mul (.sub (.v 0) (.v 4)) (.sub (.v 0) (.v 4))))) (.mul (.v 0) (.v 5)))) (.sub (.mul (.v 6) (.neg (.mul (.v 2) (.v 1)))) (.mul (.mul (.c (Q.inv 1)) (.v 2)) (.mul (.v 6) (.v 6)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun m Sd G V L D => (have h := (pqQ [m, Sd, G, V, L, D] (.sub (.mul (.mul (.v 0) (.v 1)) (.v 1)) (.add (.sub (.sub (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 2) (.v 2)))) (.v 3)) (.mul (.v 4) (.v 5)))) (.sub (.add (.add (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 2) (.v 2)))) (.v 3)) (.mul (.v 4) (.v 5))) (by decide +kernel)); h), fun m Sd => (have h := (pqQ [m, Sd] (.mul (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 1))) (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun Hq Hp Yq Yp => (have h := (pqQ [Hq, Hp, Yq, Yp] (.sub (.mul (.v 1) (.v 3)) (.mul (.neg (.v 0)) (.v 2))) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun E H => (have h := (pqQ [E, H] (.sub (.add (.neg (.v 0)) (.v 1)) (.sub (.v 1) (.v 0))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun m v a Vp => (have h := (pqQ [m, v, a, Vp] (.add (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.mul (.v 3) (.v 1))) (.mul (.v 1) (.add (.mul (.v 0) (.v 2)) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun L0 L1 L2 c0 c1 c2 => (have h := (pqQ [L0, L1, L2, c0, c1, c2] (.sub (.add (.mul (.v 1) (.v 4)) (.mul (.v 0) (.v 5))) (.add (.mul (.v 2) (.v 3)) (.mul (.v 1) (.v 4)))) (.sub (.mul (.v 0) (.v 5)) (.mul (.v 2) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vd2)),
    (by
      as_aux_lemma =>
        exact (⟨fun P0 P1 P2 B0 B1 B2 h => (have h := (pqQ [P0, P1, P2, B0, B1, B2, h] (.sub (.add (.add (.mul (.sub (.v 0) (.add (.v 3) (.v 6))) (.sub (.v 0) (.add (.v 3) (.v 6)))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5))))) (.add (.mul (.mul (.c (qi 2)) (.v 6)) (.sub (.v 3) (.v 0))) (.mul (.v 6) (.v 6))) (by decide +kernel)); h), fun P0 P1 P2 B0 B1 B2 h => (have h := (pqQ [P0, P1, P2, B0, B1, B2, h] (.sub (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.add (.v 4) (.v 6))) (.sub (.v 1) (.add (.v 4) (.v 6))))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5))))) (.add (.mul (.mul (.c (qi 2)) (.v 6)) (.sub (.v 4) (.v 1))) (.mul (.v 6) (.v 6))) (by decide +kernel)); h), fun P0 P1 P2 B0 B1 B2 h => (have h := (pqQ [P0, P1, P2, B0, B1, B2, h] (.sub (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.add (.v 5) (.v 6))) (.sub (.v 2) (.add (.v 5) (.v 6))))) (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5))))) (.add (.mul (.mul (.c (qi 2)) (.v 6)) (.sub (.v 5) (.v 2))) (.mul (.v 6) (.v 6))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h => (have h := (pqQ [P0, P1, P2, B0, B1, B2, S0, S1, S2, T0, T1, T2, A0, A1, A2, lm, ls, la, h] (.sub (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.add (.v 3) (.v 18))) (.sub (.v 0) (.add (.v 3) (.v 18)))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.add (.v 3) (.v 18))) (.mul (.v 7) (.v 4))) (.mul (.v 8) (.v 5))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.add (.v 3) (.v 18))) (.mul (.v 10) (.v 4))) (.mul (.v 11) (.v 5))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.add (.v 3) (.v 18))) (.mul (.v 13) (.v 4))) (.mul (.v 14) (.v 5))))) (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.v 4))) (.mul (.v 8) (.v 5))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))) (.mul (.v 11) (.v 5))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.v 3)) (.mul (.v 13) (.v 4))) (.mul (.v 14) (.v 5)))))) (.add (.mul (.v 18) (.add (.add (.add (.mul (.c (qi 2)) (.sub (.v 3) (.v 0))) (.mul (.v 15) (.v 6))) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12)))) (.mul (.v 18) (.v 18))) (by decide +kernel)); h), fun P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h => (have h := (pqQ [P0, P1, P2, B0, B1, B2, S0, S1, S2, T0, T1, T2, A0, A1, A2, lm, ls, la, h] (.sub (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.add (.v 4) (.v 18))) (.sub (.v 1) (.add (.v 4) (.v 18))))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.add (.v 4) (.v 18)))) (.mul (.v 8) (.v 5))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.add (.v 4) (.v 18)))) (.mul (.v 11) (.v 5))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.v 3)) (.mul (.v 13) (.add (.v 4) (.v 18)))) (.mul (.v 14) (.v 5))))) (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.v 4))) (.mul (.v 8) (.v 5))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))) (.mul (.v 11) (.v 5))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.v 3)) (.mul (.v 13) (.v 4))) (.mul (.v 14) (.v 5)))))) (.add (.mul (.v 18) (.add (.add (.add (.mul (.c (qi 2)) (.sub (.v 4) (.v 1))) (.mul (.v 15) (.v 7))) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13)))) (.mul (.v 18) (.v 18))) (by decide +kernel)); h), fun P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la h => (have h := (pqQ [P0, P1, P2, B0, B1, B2, S0, S1, S2, T0, T1, T2, A0, A1, A2, lm, ls, la, h] (.sub (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.add (.v 5) (.v 18))) (.sub (.v 2) (.add (.v 5) (.v 18))))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.v 4))) (.mul (.v 8) (.add (.v 5) (.v 18)))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))) (.mul (.v 11) (.add (.v 5) (.v 18)))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.v 3)) (.mul (.v 13) (.v 4))) (.mul (.v 14) (.add (.v 5) (.v 18)))))) (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.v 4))) (.mul (.v 8) (.v 5))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))) (.mul (.v 11) (.v 5))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.v 3)) (.mul (.v 13) (.v 4))) (.mul (.v 14) (.v 5)))))) (.add (.mul (.v 18) (.add (.add (.add (.mul (.c (qi 2)) (.sub (.v 5) (.v 2))) (.mul (.v 15) (.v 8))) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14)))) (.mul (.v 18) (.v 18))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ h1 h2 => Nat.le_antisymm h1 h2)),
    (by
      as_aux_lemma =>
        exact (fun P0 P1 P2 B0 B1 B2 S0 S1 S2 T0 T1 T2 A0 A1 A2 lm ls la => (have h := (pqQ [P0, P1, P2, B0, B1, B2, S0, S1, S2, T0, T1, T2, A0, A1, A2, lm, ls, la] (.sub (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.v 4))) (.mul (.v 8) (.v 5))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))) (.mul (.v 11) (.v 5))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.v 3)) (.mul (.v 13) (.v 4))) (.mul (.v 14) (.v 5))))) (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12)))))) (.sub (.v 0) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12))))))) (.mul (.sub (.v 1) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13)))))) (.sub (.v 1) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13)))))))) (.mul (.sub (.v 2) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14)))))) (.sub (.v 2) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14)))))))) (.mul (.v 15) (.add (.add (.mul (.v 6) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12)))))) (.mul (.v 7) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13))))))) (.mul (.v 8) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14))))))))) (.mul (.v 16) (.add (.add (.mul (.v 9) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12)))))) (.mul (.v 10) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13))))))) (.mul (.v 11) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14))))))))) (.mul (.v 17) (.add (.add (.mul (.v 12) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12)))))) (.mul (.v 13) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13))))))) (.mul (.v 14) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14)))))))))) (.add (.add (.mul (.sub (.v 3) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12)))))) (.sub (.v 3) (.sub (.v 0) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 6)) (.mul (.v 16) (.v 9))) (.mul (.v 17) (.v 12))))))) (.mul (.sub (.v 4) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13)))))) (.sub (.v 4) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 7)) (.mul (.v 16) (.v 10))) (.mul (.v 17) (.v 13)))))))) (.mul (.sub (.v 5) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14)))))) (.sub (.v 5) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 15) (.v 8)) (.mul (.v 16) (.v 11))) (.mul (.v 17) (.v 14)))))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun P0 P1 P2 B0 B1 B2 => (have h := (pqQ [P0, P1, P2, B0, B1, B2] (.add (.add (.mul (.sub (.v 0) (.v 3)) (.sub (.v 0) (.v 3))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 5)) (.sub (.v 2) (.v 5)))) (.add (.sub (.add (.add (.mul (.v 3) (.v 3)) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.c (qi 2)) (.add (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 4))) (.mul (.v 2) (.v 5))))) (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun k z h => (have h := (pqQ [k, z, h] (.sub (.mul (.v 0) (.add (.v 1) (.v 2))) (.mul (.v 0) (.v 1))) (.mul (.v 0) (.v 2)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun B x1 x2 => (have h := (pqQ [B, x1, x2] (.add (.mul (.c (Q.inv 1)) (.mul (.sub (.mul (.v 0) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 2))))) (.sub (.mul (.v 0) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 2))))))) (.mul (.c (Q.inv 1)) (.mul (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 2))))) (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 2)))))))) (.mul (.mul (.v 0) (.v 0)) (.add (.mul (.c (Q.inv 1)) (.mul (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.v 1) (.v 2)))) (.sub (.v 1) (.mul (.c (Q.inv 1)) (.add (.v 1) (.v 2)))))) (.mul (.c (Q.inv 1)) (.mul (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.v 1) (.v 2)))) (.sub (.v 2) (.mul (.c (Q.inv 1)) (.add (.v 1) (.v 2)))))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vc14)),
    (by
      as_aux_lemma =>
        exact (⟨vd8, vc14⟩)),
    (by
      as_aux_lemma =>
        exact (vd12)),
    (by
      as_aux_lemma =>
        exact (⟨fun x0 x1 x2 x3 x4 x5 x6 L => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L] (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.add (.add (.add (.add (.add (.add (.mul (.v 7) (.mul (.v 0) (.v 0))) (.mul (.v 7) (.mul (.v 1) (.v 1)))) (.mul (.v 7) (.mul (.v 2) (.v 2)))) (.mul (.v 7) (.mul (.v 3) (.v 3)))) (.mul (.v 7) (.mul (.v 4) (.v 4)))) (.mul (.v 7) (.mul (.v 5) (.v 5)))) (.mul (.v 7) (.mul (.v 6) (.v 6)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.add (.v 0) (.v 8)) (.add (.v 0) (.v 8))) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 0) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.add (.v 1) (.v 8)) (.add (.v 1) (.v 8)))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 1) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.add (.v 2) (.v 8)) (.add (.v 2) (.v 8)))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 2) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.add (.v 3) (.v 8)) (.add (.v 3) (.v 8)))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 3) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.add (.v 4) (.v 8)) (.add (.v 4) (.v 8)))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 4) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.add (.v 5) (.v 8)) (.add (.v 5) (.v 8)))) (.mul (.v 6) (.v 6)))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 5) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h), fun x0 x1 x2 x3 x4 x5 x6 L h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, L, h] (.sub (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.add (.v 6) (.v 8)) (.add (.v 6) (.v 8))))) (.mul (.v 7) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))))) (.add (.mul (.mul (.c (qi 2)) (.v 7)) (.mul (.v 6) (.v 8))) (.mul (.v 7) (.mul (.v 8) (.v 8)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (vc22)),
    (by
      as_aux_lemma =>
        exact (vc16)),
    (by
      as_aux_lemma =>
        exact (vc17)),
    (by
      as_aux_lemma =>
        exact (⟨vc19, fun s E => (have h := (pqQ [s, E] (.mul (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 1))) (.mul (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨by
            intro α R r hR m k x hx
            induction k with
            | zero => exact hx
            | succ k ih => exact (hR (m + k) x).2 (Or.inl ih), fun i => Nat.lt_irrefl i, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2, fun i j => Nat.lt_trichotomy i j⟩)),
    (by
      as_aux_lemma =>
        exact (fun a g v => (have h := (pqQ [a, g, v] (.sub (.add (.v 0) (.mul (.v 1) (.mul (.v 2) (.v 2)))) (.c (Q.zero))) (.add (.v 0) (.mul (.v 1) (.mul (.v 2) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun m s => (have h := (pqQ [m, s] (.add (.mul (.c (Q.inv 1)) (.mul (.add (.v 0) (.v 1)) (.add (.v 0) (.v 1)))) (.mul (.c (Q.inv 1)) (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))))) (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (by decide +kernel)); h), fun m s g v => (have h := (pqQ [m, s, g, v] (.add (.mul (.c (Q.inv 1)) (.mul (.v 2) (.mul (.add (.v 3) (.v 1)) (.add (.v 3) (.v 1))))) (.mul (.c (Q.inv 1)) (.mul (.v 2) (.mul (.sub (.v 3) (.v 1)) (.sub (.v 3) (.v 1)))))) (.add (.mul (.v 2) (.mul (.v 3) (.v 3))) (.mul (.v 2) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun x0 x1 x2 x3 x4 x5 x6 => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6] (.add (.add (.add (.add (.add (.add (.mul (.c (Q.zero)) (.v 0)) (.mul (.c (Q.zero)) (.v 1))) (.mul (.c (Q.zero)) (.v 2))) (.mul (.c (Q.zero)) (.v 3))) (.mul (.c (Q.zero)) (.v 4))) (.mul (.c (Q.zero)) (.v 5))) (.mul (.c (Q.zero)) (.v 6))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun g0 g1 g2 f0 f1 f2 x0 x1 y0 y1 => (have h := (pqQ [g0, g1, g2, f0, f1, f2, x0, x1, y0, y1] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 6) (.v 6))) (.mul (.v 1) (.mul (.v 6) (.v 7)))) (.mul (.c (Q.zero)) (.mul (.v 6) (.v 8)))) (.mul (.c (Q.zero)) (.mul (.v 6) (.v 9)))) (.mul (.v 1) (.mul (.v 7) (.v 6)))) (.mul (.v 2) (.mul (.v 7) (.v 7)))) (.mul (.c (Q.zero)) (.mul (.v 7) (.v 8)))) (.mul (.c (Q.zero)) (.mul (.v 7) (.v 9)))) (.mul (.c (Q.zero)) (.mul (.v 8) (.v 6)))) (.mul (.c (Q.zero)) (.mul (.v 8) (.v 7)))) (.mul (.v 3) (.mul (.v 8) (.v 8)))) (.mul (.v 4) (.mul (.v 8) (.v 9)))) (.mul (.c (Q.zero)) (.mul (.v 9) (.v 6)))) (.mul (.c (Q.zero)) (.mul (.v 9) (.v 7)))) (.mul (.v 4) (.mul (.v 9) (.v 8)))) (.mul (.v 5) (.mul (.v 9) (.v 9)))) (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 6) (.v 6))) (.mul (.v 1) (.mul (.v 6) (.v 7)))) (.mul (.v 1) (.mul (.v 7) (.v 6)))) (.mul (.v 2) (.mul (.v 7) (.v 7)))) (.add (.add (.add (.mul (.v 3) (.mul (.v 8) (.v 8))) (.mul (.v 4) (.mul (.v 8) (.v 9)))) (.mul (.v 4) (.mul (.v 9) (.v 8)))) (.mul (.v 5) (.mul (.v 9) (.v 9))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun c0 c1 c2 c3 c4 c5 => (have h := (pqQ [c0, c1, c2, c3, c4, c5] (.mul (.c (Q.recip (qi 6))) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 2))) (.mul (.v 1) (.c (qi 2)))) (.mul (.v 2) (.c (qi 2)))) (.mul (.v 3) (.c (qi 2)))) (.mul (.v 4) (.c (qi 2)))) (.mul (.v 5) (.c (qi 2)))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 2))) (.mul (.v 1) (.c (qi 2)))) (.mul (.v 2) (.c (qi 0)))) (.mul (.v 3) (.c (qi -2)))) (.mul (.v 4) (.c (qi -2)))) (.mul (.v 5) (.c (qi 0))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 2))) (.mul (.v 1) (.c (qi 0)))) (.mul (.v 2) (.c (qi -2)))) (.mul (.v 3) (.c (qi 2)))) (.mul (.v 4) (.c (qi 0)))) (.mul (.v 5) (.c (qi -2))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 2))) (.mul (.v 1) (.c (qi -2)))) (.mul (.v 2) (.c (qi 2)))) (.mul (.v 3) (.c (qi -2)))) (.mul (.v 4) (.c (qi 2)))) (.mul (.v 5) (.c (qi -2))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 2))) (.mul (.v 1) (.c (qi -2)))) (.mul (.v 2) (.c (qi 0)))) (.mul (.v 3) (.c (qi 2)))) (.mul (.v 4) (.c (qi -2)))) (.mul (.v 5) (.c (qi 0))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 2))) (.mul (.v 1) (.c (qi 0)))) (.mul (.v 2) (.c (qi -2)))) (.mul (.v 3) (.c (qi -2)))) (.mul (.v 4) (.c (qi 0)))) (.mul (.v 5) (.c (qi 2)))))) (.mul (.v 0) (.c (qi 2))) (by decide +kernel)); h), fun c0 c1 c2 c3 c4 c5 => (have h := (pqQ [c0, c1, c2, c3, c4, c5] (.mul (.c (Q.recip (qi 6))) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 0))) (.mul (.v 1) (.c (qi 0)))) (.mul (.v 2) (.c (qi 0)))) (.mul (.v 3) (.c (qi 0)))) (.mul (.v 4) (.c (qi 0)))) (.mul (.v 5) (.c (qi 0)))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 0))) (.mul (.v 1) (.c (qi 2)))) (.mul (.v 2) (.c (qi 2)))) (.mul (.v 3) (.c (qi 0)))) (.mul (.v 4) (.c (qi -2)))) (.mul (.v 5) (.c (qi -2))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 0))) (.mul (.v 1) (.c (qi 2)))) (.mul (.v 2) (.c (qi -2)))) (.mul (.v 3) (.c (qi 0)))) (.mul (.v 4) (.c (qi 2)))) (.mul (.v 5) (.c (qi -2))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 0))) (.mul (.v 1) (.c (qi 0)))) (.mul (.v 2) (.c (qi 0)))) (.mul (.v 3) (.c (qi 0)))) (.mul (.v 4) (.c (qi 0)))) (.mul (.v 5) (.c (qi 0))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 0))) (.mul (.v 1) (.c (qi -2)))) (.mul (.v 2) (.c (qi 2)))) (.mul (.v 3) (.c (qi 0)))) (.mul (.v 4) (.c (qi -2)))) (.mul (.v 5) (.c (qi 2))))) (.add (.add (.add (.add (.add (.mul (.v 0) (.c (qi 0))) (.mul (.v 1) (.c (qi -2)))) (.mul (.v 2) (.c (qi -2)))) (.mul (.v 3) (.c (qi 0)))) (.mul (.v 4) (.c (qi 2)))) (.mul (.v 5) (.c (qi 2)))))) (.mul (.v 0) (.c (qi 0))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun P R1 R2 R3 R4 => (have h := (pqQ [P, R1, R2, R3, R4] (.mul (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 1)) (.mul (.mul (.c (qi 2)) (.v 0)) (.v 2))) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 3)) (.mul (.mul (.c (qi 2)) (.v 0)) (.v 4)))) (.mul (.mul (.c (qi 16)) (.mul (.mul (.v 0) (.v 0)) (.mul (.v 0) (.v 0)))) (.mul (.mul (.v 1) (.v 2)) (.mul (.v 3) (.v 4)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vc9)),
    (by
      as_aux_lemma =>
        exact (vc9)),
    (by
      as_aux_lemma =>
        exact (fun g => (have h := (pqQ [g] (.mul (.neg (.mul (.c (Q.inv 1)) (.v 0))) (.c (Q.zero))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vd46)),
    (by
      as_aux_lemma =>
        exact (vc9)),
    (by
      as_aux_lemma =>
        exact (vc10)),
    (by
      as_aux_lemma =>
        exact (⟨fun u0 u1 u2 u3 l => (have h := (pqQ [u0, u1, u2, u3, l] (.add (.sub (.mul (.v 0) (.sub (.mul (.v 3) (.v 4)) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.v 1) (.sub (.mul (.v 2) (.v 4)) (.mul (.c (Q.zero)) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.v 2) (.c (Q.zero))) (.mul (.v 3) (.c (Q.zero)))))) (.mul (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (.v 4)) (by decide +kernel)); h), by decide⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (vd42)),
    (by
      as_aux_lemma =>
        exact (⟨vc10, vc9⟩)),
    (by
      as_aux_lemma =>
        exact (vc11)),
    (by
      as_aux_lemma =>
        exact (fun k x y => (have h := (pqQ [k, x, y] (.mul (.v 0) (.add (.sub (.mul (.sub (.v 1) (.c (Q.zero))) (.sub (.v 1) (.c (Q.zero)))) (.mul (.c (Q.inv 1)) (.add (.mul (.sub (.v 1) (.c (Q.zero))) (.sub (.v 2) (.c (Q.zero)))) (.mul (.sub (.v 2) (.c (Q.zero))) (.sub (.v 1) (.c (Q.zero))))))) (.mul (.sub (.v 2) (.c (Q.zero))) (.sub (.v 2) (.c (Q.zero)))))) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun k x y => (have h := (pqQ [k, x, y] (.add (.add (.add (.add (.add (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2)))) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2))))) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2))))) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2))))) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2))))) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2))))) (.mul (.c (qi 6)) (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun k P Ps h => (have h := (pqQ [k, P, Ps, h] (.sub (.neg (.mul (.v 0) (.mul (.sub (.add (.v 1) (.v 3)) (.v 2)) (.sub (.add (.v 1) (.v 3)) (.v 2))))) (.neg (.mul (.v 0) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))))) (.sub (.mul (.v 3) (.neg (.mul (.mul (.c (qi 2)) (.v 0)) (.sub (.v 1) (.v 2))))) (.mul (.v 0) (.mul (.v 3) (.v 3)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun aS aF gx gy => (have h := (pqQ [aS, aF, gx, gy] (.add (.sub (.mul (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 2))) (.mul (.c (Q.inv 1)) (.add (.mul (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3))) (.mul (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2)))))) (.mul (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 3)))) (.mul (.mul (.v 0) (.v 1)) (.add (.sub (.mul (.v 2) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 2) (.v 3)) (.mul (.v 3) (.v 2))))) (.mul (.v 3) (.v 3)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun l k h hk => match l, h with | 0, h => absurd (Eq.mp (congrArg (fun z => 0 < z) h.symm) hk) (Nat.lt_irrefl 0) | _ + 1, _ => Nat.zero_lt_succ _)),
    (by
      as_aux_lemma =>
        exact (fun k c x l => (have h := (pqQ [k, c, x, l] (.add (.mul (.sub (.v 0) (.v 1)) (.v 2)) (.mul (.v 3) (.mul (.v 2) (.v 2)))) (.add (.mul (.neg (.sub (.v 1) (.v 0))) (.v 2)) (.mul (.v 3) (.mul (.v 2) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun a b r => (have h := (pqQ [a, b, r] (.add (.mul (.mul (.c (qi 2)) (.v 0)) (.v 2)) (.mul (.mul (.c (qi 4)) (.v 1)) (.mul (.mul (.v 2) (.v 2)) (.v 2)))) (.mul (.mul (.c (qi 2)) (.v 2)) (.add (.v 0) (.mul (.mul (.c (qi 2)) (.v 1)) (.mul (.v 2) (.v 2))))) (by decide +kernel)); h), fun b r => (have h := (pqQ [b, r] (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.v 2) (.v 2))) (.neg (.neg (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.v 2) (.v 2))))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun l v => (have h := (pqQ [l, v] (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.mul (.v 1) (.v 1)) (.c (Q.inv 1)))) (.mul (.v 0) (.mul (.v 1) (.v 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun v => (have h := (pqQ [v] (.mul (.mul (.add (.v 0) (.c (Q.zero))) (.add (.v 0) (.c (Q.zero)))) (.c (Q.inv 1))) (.mul (.mul (.v 0) (.v 0)) (.c (Q.inv 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ h1 h2 h3 => ⟨fun d => h2 (h1 d), fun v => h2 (h1 (h3 v))⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun g X v h t => (have h := (pqQ [g, X, v, h, t] (.neg (.mul (.mul (.v 0) (.v 1)) (.mul (.add (.v 2) (.v 3)) (.v 4)))) (.sub (.mul (.neg (.mul (.mul (.v 0) (.v 2)) (.v 4))) (.v 1)) (.mul (.mul (.mul (.v 0) (.v 3)) (.v 4)) (.v 1))) (by decide +kernel)); h), fun g v l => (have h := (pqQ [g, v, l] (.mul (.mul (.mul (.v 0) (.v 0)) (.mul (.mul (.v 2) (.v 2)) (.c (Q.inv 1)))) (.mul (.c (qi 2)) (.v 5))) (.mul (.mul (.v 0) (.v 0)) (.mul (.v 5) (.mul (.v 2) (.v 2)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun m l v h => (have h := (pqQ [m, l, v, h] (.add (.mul (.neg (.mul (.c (Q.inv 1)) (.v 0))) (.mul (.add (.v 2) (.v 3)) (.add (.v 2) (.v 3)))) (.mul (.mul (.c (qf 1 4)) (.v 1)) (.mul (.mul (.add (.v 2) (.v 3)) (.add (.v 2) (.v 3))) (.mul (.add (.v 2) (.v 3)) (.add (.v 2) (.v 3)))))) (.add (.add (.add (.add (.add (.mul (.neg (.mul (.c (Q.inv 1)) (.v 0))) (.mul (.v 2) (.v 2))) (.mul (.mul (.c (qf 1 4)) (.v 1)) (.mul (.mul (.v 2) (.v 2)) (.mul (.v 2) (.v 2))))) (.mul (.add (.mul (.neg (.v 0)) (.v 2)) (.mul (.v 1) (.mul (.mul (.v 2) (.v 2)) (.v 2)))) (.v 3))) (.mul (.add (.neg (.mul (.c (Q.inv 1)) (.v 0))) (.mul (.mul (.c (qf 3 2)) (.v 1)) (.mul (.v 2) (.v 2)))) (.mul (.v 3) (.v 3)))) (.mul (.mul (.v 1) (.v 2)) (.mul (.mul (.v 3) (.v 3)) (.v 3)))) (.mul (.mul (.c (qf 1 4)) (.v 1)) (.mul (.mul (.v 3) (.v 3)) (.mul (.v 3) (.v 3))))) (by decide +kernel)); h), fun m l v => (have h := (pqQ [m, l, v] (.mul (.c (qi 2)) (.add (.neg (.mul (.c (Q.inv 1)) (.v 0))) (.mul (.mul (.c (qf 3 2)) (.v 1)) (.mul (.v 2) (.v 2))))) (.add (.neg (.v 0)) (.mul (.c (qi 3)) (.mul (.v 1) (.mul (.v 2) (.v 2))))) (by decide +kernel)); h), fun M => (have h := (pqQ [M] (.add (.neg (.v 0)) (.mul (.c (qi 3)) (.v 0))) (.mul (.c (qi 2)) (.v 0)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun M => (have h := (pqQ [M] (.add (.neg (.mul (.c (qi 2)) (.v 0))) (.mul (.c (qi 12)) (.mul (.v 0) (.c (Q.inv 1))))) (.mul (.c (qi 4)) (.v 0)) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (fun r => (have h := (pqQ [r] (.mul (.sub (.c (Q.one)) (.v 0)) (.add (.add (.add (.add (.add (.add (.c (Q.one)) (.mul (.c (Q.one)) (.v 0))) (.mul (.mul (.c (Q.one)) (.v 0)) (.v 0))) (.mul (.mul (.mul (.c (Q.one)) (.v 0)) (.v 0)) (.v 0))) (.mul (.mul (.mul (.mul (.c (Q.one)) (.v 0)) (.v 0)) (.v 0)) (.v 0))) (.mul (.mul (.mul (.mul (.mul (.c (Q.one)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0))) (.mul (.mul (.mul (.mul (.mul (.mul (.c (Q.one)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0)))) (.sub (.c (Q.one)) (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.c (Q.one)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.v 0))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.add (.add (.sub (.v 12) (.v 5)) (.sub (.v 21) (.v 12))) (.sub (.v 5) (.v 21))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.add (.add (.sub (.v 13) (.v 6)) (.sub (.v 31) (.v 13))) (.sub (.v 6) (.v 31))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.add (.add (.sub (.v 23) (.v 8)) (.sub (.v 32) (.v 23))) (.sub (.v 8) (.v 32))) (.c (Q.zero)) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.add (.add (.sub (.v 26) (.v 18)) (.sub (.v 35) (.v 26))) (.sub (.v 18) (.v 35))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun d0 d1 d2 d3 => (have h := (pqQ [d0, d1, d2, d3] (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.add (.add (.add (.c (Q.zero)) (.c (Q.zero))) (.c (Q.zero))) (.c (Q.zero)))) (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 0)) (.mul (.c (Q.one)) (.v 4))) (.mul (.c (Q.one)) (.v 7))) (.mul (.c (Q.one)) (.v 9))) (.mul (.c (qi (-1))) (.add (.add (.add (.v 0) (.v 11)) (.v 22)) (.v 33)))) (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 0)) (.mul (.c (Q.one)) (.v 4))) (.mul (.c (Q.one)) (.v 7))) (.mul (.c (Q.one)) (.v 9))) (.mul (.c (qi (-1))) (.add (.add (.add (.v 0) (.v 11)) (.v 22)) (.v 33)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 10)) (.mul (.c (Q.one)) (.v 14))) (.mul (.c (Q.one)) (.v 17))) (.mul (.c (Q.one)) (.v 19))) (.mul (.c (Q.one)) (.add (.add (.add (.v 1) (.v 14)) (.v 25)) (.v 36)))) (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 10)) (.mul (.c (Q.one)) (.v 14))) (.mul (.c (Q.one)) (.v 17))) (.mul (.c (Q.one)) (.v 19))) (.mul (.c (Q.one)) (.add (.add (.add (.v 1) (.v 14)) (.v 25)) (.v 36)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 20)) (.mul (.c (Q.one)) (.v 24))) (.mul (.c (Q.one)) (.v 27))) (.mul (.c (Q.one)) (.v 29))) (.mul (.c (Q.one)) (.add (.add (.add (.v 2) (.v 15)) (.v 27)) (.v 38)))) (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 20)) (.mul (.c (Q.one)) (.v 24))) (.mul (.c (Q.one)) (.v 27))) (.mul (.c (Q.one)) (.v 29))) (.mul (.c (Q.one)) (.add (.add (.add (.v 2) (.v 15)) (.v 27)) (.v 38)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero] (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 30)) (.mul (.c (Q.one)) (.v 34))) (.mul (.c (Q.one)) (.v 37))) (.mul (.c (Q.one)) (.v 39))) (.mul (.c (Q.one)) (.add (.add (.add (.v 3) (.v 16)) (.v 28)) (.v 39)))) (.sub (.add (.add (.add (.mul (.c (qi (-1))) (.v 30)) (.mul (.c (Q.one)) (.v 34))) (.mul (.c (Q.one)) (.v 37))) (.mul (.c (Q.one)) (.v 39))) (.mul (.c (Q.one)) (.add (.add (.add (.v 3) (.v 16)) (.v 28)) (.v 39)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero] (.neg (.mul (.c (Q.inv 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.c (qi (-1))) (.c (qi (-1)))) (.mul (.v 0) (.v 0))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.v 1) (.v 1)))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.v 2) (.v 2)))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.v 3) (.v 3)))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.v 4) (.v 4)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 5) (.v 5)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 6) (.v 6)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 7) (.v 7)))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.v 8) (.v 8)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 9) (.v 9)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 10) (.v 10)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 11) (.v 11)))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.v 12) (.v 12)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 13) (.v 13)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 14) (.v 14)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 15) (.v 15)))))) (.sub (.neg (.mul (.c (qf 1 4)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.c (qi (-1))) (.c (qi (-1)))) (.mul (.sub (.v 0) (.v 0)) (.sub (.v 0) (.v 0)))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4))))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.sub (.v 2) (.v 8)) (.sub (.v 2) (.v 8))))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.sub (.v 3) (.v 12)) (.sub (.v 3) (.v 12))))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.sub (.v 4) (.v 1)) (.sub (.v 4) (.v 1))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 5) (.v 5)) (.sub (.v 5) (.v 5))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 6) (.v 9)) (.sub (.v 6) (.v 9))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 7) (.v 13)) (.sub (.v 7) (.v 13))))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.sub (.v 8) (.v 2)) (.sub (.v 8) (.v 2))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 9) (.v 6)) (.sub (.v 9) (.v 6))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 10) (.v 10)) (.sub (.v 10) (.v 10))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 11) (.v 14)) (.sub (.v 11) (.v 14))))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.sub (.v 12) (.v 3)) (.sub (.v 12) (.v 3))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 13) (.v 7)) (.sub (.v 13) (.v 7))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 14) (.v 11)) (.sub (.v 14) (.v 11))))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.sub (.v 15) (.v 15)) (.sub (.v 15) (.v 15))))))) (.mul (.c (Q.inv 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.c (qi (-1))) (.c (qi (-1)))) (.mul (.v 0) (.v 0))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.v 1) (.v 4)))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.v 2) (.v 8)))) (.mul (.mul (.c (qi (-1))) (.c (Q.one))) (.mul (.v 3) (.v 12)))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.v 4) (.v 1)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 5) (.v 5)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 6) (.v 9)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 7) (.v 13)))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.v 8) (.v 2)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 9) (.v 6)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 10) (.v 10)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 11) (.v 14)))) (.mul (.mul (.c (Q.one)) (.c (qi (-1)))) (.mul (.v 12) (.v 3)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 13) (.v 7)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 14) (.v 11)))) (.mul (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.v 15) (.v 15)))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero] (.sub (.neg (.mul (.c (qf 1 4)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.sub (.add (.v 0) (.c (Q.zero))) (.add (.v 0) (.c (Q.zero)))) (.sub (.add (.v 0) (.c (Q.zero))) (.add (.v 0) (.c (Q.zero))))) (.mul (.sub (.add (.v 1) (.v 16)) (.add (.v 4) (.c (Q.zero)))) (.sub (.add (.v 1) (.v 16)) (.add (.v 4) (.c (Q.zero)))))) (.mul (.sub (.add (.v 2) (.c (Q.zero))) (.add (.v 8) (.c (Q.zero)))) (.sub (.add (.v 2) (.c (Q.zero))) (.add (.v 8) (.c (Q.zero)))))) (.mul (.sub (.add (.v 3) (.c (Q.zero))) (.add (.v 12) (.c (Q.zero)))) (.sub (.add (.v 3) (.c (Q.zero))) (.add (.v 12) (.c (Q.zero)))))) (.mul (.sub (.add (.v 4) (.c (Q.zero))) (.add (.v 1) (.v 16))) (.sub (.add (.v 4) (.c (Q.zero))) (.add (.v 1) (.v 16))))) (.mul (.sub (.add (.v 5) (.c (Q.zero))) (.add (.v 5) (.c (Q.zero)))) (.sub (.add (.v 5) (.c (Q.zero))) (.add (.v 5) (.c (Q.zero)))))) (.mul (.sub (.add (.v 6) (.c (Q.zero))) (.add (.v 9) (.c (Q.zero)))) (.sub (.add (.v 6) (.c (Q.zero))) (.add (.v 9) (.c (Q.zero)))))) (.mul (.sub (.add (.v 7) (.c (Q.zero))) (.add (.v 13) (.c (Q.zero)))) (.sub (.add (.v 7) (.c (Q.zero))) (.add (.v 13) (.c (Q.zero)))))) (.mul (.sub (.add (.v 8) (.c (Q.zero))) (.add (.v 2) (.c (Q.zero)))) (.sub (.add (.v 8) (.c (Q.zero))) (.add (.v 2) (.c (Q.zero)))))) (.mul (.sub (.add (.v 9) (.c (Q.zero))) (.add (.v 6) (.c (Q.zero)))) (.sub (.add (.v 9) (.c (Q.zero))) (.add (.v 6) (.c (Q.zero)))))) (.mul (.sub (.add (.v 10) (.c (Q.zero))) (.add (.v 10) (.c (Q.zero)))) (.sub (.add (.v 10) (.c (Q.zero))) (.add (.v 10) (.c (Q.zero)))))) (.mul (.sub (.add (.v 11) (.c (Q.zero))) (.add (.v 14) (.c (Q.zero)))) (.sub (.add (.v 11) (.c (Q.zero))) (.add (.v 14) (.c (Q.zero)))))) (.mul (.sub (.add (.v 12) (.c (Q.zero))) (.add (.v 3) (.c (Q.zero)))) (.sub (.add (.v 12) (.c (Q.zero))) (.add (.v 3) (.c (Q.zero)))))) (.mul (.sub (.add (.v 13) (.c (Q.zero))) (.add (.v 7) (.c (Q.zero)))) (.sub (.add (.v 13) (.c (Q.zero))) (.add (.v 7) (.c (Q.zero)))))) (.mul (.sub (.add (.v 14) (.c (Q.zero))) (.add (.v 11) (.c (Q.zero)))) (.sub (.add (.v 14) (.c (Q.zero))) (.add (.v 11) (.c (Q.zero)))))) (.mul (.sub (.add (.v 15) (.c (Q.zero))) (.add (.v 15) (.c (Q.zero)))) (.sub (.add (.v 15) (.c (Q.zero))) (.add (.v 15) (.c (Q.zero)))))))) (.neg (.mul (.c (qf 1 4)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.sub (.v 0) (.v 0)) (.sub (.v 0) (.v 0))) (.mul (.sub (.v 1) (.v 4)) (.sub (.v 1) (.v 4)))) (.mul (.sub (.v 2) (.v 8)) (.sub (.v 2) (.v 8)))) (.mul (.sub (.v 3) (.v 12)) (.sub (.v 3) (.v 12)))) (.mul (.sub (.v 4) (.v 1)) (.sub (.v 4) (.v 1)))) (.mul (.sub (.v 5) (.v 5)) (.sub (.v 5) (.v 5)))) (.mul (.sub (.v 6) (.v 9)) (.sub (.v 6) (.v 9)))) (.mul (.sub (.v 7) (.v 13)) (.sub (.v 7) (.v 13)))) (.mul (.sub (.v 8) (.v 2)) (.sub (.v 8) (.v 2)))) (.mul (.sub (.v 9) (.v 6)) (.sub (.v 9) (.v 6)))) (.mul (.sub (.v 10) (.v 10)) (.sub (.v 10) (.v 10)))) (.mul (.sub (.v 11) (.v 14)) (.sub (.v 11) (.v 14)))) (.mul (.sub (.v 12) (.v 3)) (.sub (.v 12) (.v 3)))) (.mul (.sub (.v 13) (.v 7)) (.sub (.v 13) (.v 7)))) (.mul (.sub (.v 14) (.v 11)) (.sub (.v 14) (.v 11)))) (.mul (.sub (.v 15) (.v 15)) (.sub (.v 15) (.v 15))))))) (.sub (.mul (.v 16) (.neg (.sub (.v 1) (.v 4)))) (.mul (.c (Q.inv 1)) (.mul (.v 16) (.v 16)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero, z.getD 40 Q.zero, z.getD 41 Q.zero, z.getD 42 Q.zero, z.getD 43 Q.zero, z.getD 44 Q.zero, z.getD 45 Q.zero, z.getD 46 Q.zero, z.getD 47 Q.zero, z.getD 48 Q.zero, z.getD 49 Q.zero, z.getD 50 Q.zero, z.getD 51 Q.zero, z.getD 52 Q.zero, z.getD 53 Q.zero, z.getD 54 Q.zero, z.getD 55 Q.zero, z.getD 56 Q.zero, z.getD 57 Q.zero, z.getD 58 Q.zero, z.getD 59 Q.zero, z.getD 60 Q.zero, z.getD 61 Q.zero, z.getD 62 Q.zero, z.getD 63 Q.zero, z.getD 64 Q.zero, z.getD 65 Q.zero, z.getD 66 Q.zero, z.getD 67 Q.zero, z.getD 68 Q.zero, z.getD 69 Q.zero, z.getD 70 Q.zero, z.getD 71 Q.zero, z.getD 72 Q.zero, z.getD 73 Q.zero, z.getD 74 Q.zero, z.getD 75 Q.zero, z.getD 76 Q.zero, z.getD 77 Q.zero, z.getD 78 Q.zero, z.getD 79 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.v 0) (.v 0)) (.sub (.v 21) (.v 4))) (.sub (.v 42) (.v 7))) (.sub (.v 63) (.v 9))) (.sub (.v 4) (.v 21))) (.sub (.v 30) (.v 30))) (.sub (.v 51) (.v 33))) (.sub (.v 72) (.v 35))) (.sub (.v 7) (.v 42))) (.sub (.v 33) (.v 51))) (.sub (.v 56) (.v 56))) (.sub (.v 77) (.v 58))) (.sub (.v 9) (.v 63))) (.sub (.v 35) (.v 72))) (.sub (.v 58) (.v 77))) (.sub (.v 79) (.v 79))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun A d m => (have h := (pqQ [A, d, m] (.sub (.mul (.mul (.c (Q.inv 1)) (.mul (.v 2) (.v 2))) (.mul (.add (.v 0) (.v 1)) (.add (.v 0) (.v 1)))) (.mul (.mul (.c (Q.inv 1)) (.mul (.v 2) (.v 2))) (.mul (.v 0) (.v 0)))) (.add (.mul (.mul (.v 2) (.v 2)) (.mul (.v 0) (.v 1))) (.mul (.mul (.c (Q.inv 1)) (.mul (.v 2) (.v 2))) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h), fun F x => (have h := (pqQ [F, x] (.sub (.sub (.add (.v 0) (.v 1)) (.v 1)) (.v 0)) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun x0 x1 x2 x3 x4 x5 x6 => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6] (.add (.add (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.add (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.add (.add (.v 4) (.v 5)) (.v 6))) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ h1 h2 x hx => h1 x (h2 x hx))),
    (by
      as_aux_lemma =>
        exact (⟨fun s d E0 h => (have h := (pqQ [s, d, E0, h] (.sub (.add (.mul (.v 0) (.add (.v 1) (.v 3))) (.v 2)) (.add (.mul (.v 0) (.v 1)) (.v 2))) (.mul (.v 0) (.v 3)) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (⟨by
            intro c δ
            induction δ with
            | zero => rfl
            | succ n ih =>
              show c + (List.replicate n c).foldr (· + ·) 0 = c * (n + 1)
              rw [ih, Nat.mul_succ, Nat.add_comm], fun c B hc => Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (Eq.mp (congrArg (fun z => z ≤ c * (B + 1)) (Nat.one_mul (B + 1))) (Nat.mul_le_mul_right (B + 1) hc))⟩)),
    (by
      as_aux_lemma =>
        exact (vd22)),
    (by
      as_aux_lemma =>
        exact (vd22)),
    (by
      as_aux_lemma =>
        exact (fun s g u => (have h := (pqQ [s, g, u] (.mul (.mul (.v 0) (.mul (.v 1) (.v 1))) (.mul (.c (qf 1 8)) (.v 2))) (.mul (.mul (.v 0) (.c (qf 1 8))) (.mul (.mul (.v 1) (.v 1)) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k => (have h := (pqQ [k] (.mul (.c (Q.zero)) (.v 0)) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun α P B hP => ⟨by
              intro T
              induction T with
              | zero => exact fun _ h => h
              | succ T ih => exact fun x h => ih x ((hP T x).1 h).1, fun T h => ((hP T (B T)).1 h).2 rfl⟩, fun x => (have h := (pqQ [x] (.mul (.c (Q.one)) (.mul (.sub (.v 0) (.v 0)) (.sub (.v 0) (.v 0)))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero] (.add (.add (.mul (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11))) (.add (.add (.mul (.v 0) (.v 12)) (.mul (.v 1) (.v 13))) (.mul (.v 2) (.v 14)))) (.mul (.add (.add (.mul (.v 3) (.v 9)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 11))) (.add (.add (.mul (.v 3) (.v 12)) (.mul (.v 4) (.v 13))) (.mul (.v 5) (.v 14))))) (.mul (.add (.add (.mul (.v 6) (.v 9)) (.mul (.v 7) (.v 10))) (.mul (.v 8) (.v 11))) (.add (.add (.mul (.v 6) (.v 12)) (.mul (.v 7) (.v 13))) (.mul (.v 8) (.v 14))))) (.add (.add (.mul (.v 9) (.add (.add (.mul (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 3) (.v 3))) (.mul (.v 6) (.v 6))) (.v 12)) (.mul (.add (.add (.mul (.v 0) (.v 1)) (.mul (.v 3) (.v 4))) (.mul (.v 6) (.v 7))) (.v 13))) (.mul (.add (.add (.mul (.v 0) (.v 2)) (.mul (.v 3) (.v 5))) (.mul (.v 6) (.v 8))) (.v 14)))) (.mul (.v 10) (.add (.add (.mul (.add (.add (.mul (.v 1) (.v 0)) (.mul (.v 4) (.v 3))) (.mul (.v 7) (.v 6))) (.v 12)) (.mul (.add (.add (.mul (.v 1) (.v 1)) (.mul (.v 4) (.v 4))) (.mul (.v 7) (.v 7))) (.v 13))) (.mul (.add (.add (.mul (.v 1) (.v 2)) (.mul (.v 4) (.v 5))) (.mul (.v 7) (.v 8))) (.v 14))))) (.mul (.v 11) (.add (.add (.mul (.add (.add (.mul (.v 2) (.v 0)) (.mul (.v 5) (.v 3))) (.mul (.v 8) (.v 6))) (.v 12)) (.mul (.add (.add (.mul (.v 2) (.v 1)) (.mul (.v 5) (.v 4))) (.mul (.v 8) (.v 7))) (.v 13))) (.mul (.add (.add (.mul (.v 2) (.v 2)) (.mul (.v 5) (.v 5))) (.mul (.v 8) (.v 8))) (.v 14))))) (by decide +kernel)); h), va5.1⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, by decide +kernel, by decide +kernel, fun g b u => (have h := (pqQ [g, b, u] (.mul (.mul (.v 0) (.mul (.v 0) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 1) (.mul (.mul (.v 0) (.v 2)) (.mul (.v 0) (.v 2)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun B W c s => (have h := (pqQ [B, W, c, s] (.add (.mul (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3))) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 3)))) (.mul (.add (.neg (.mul (.v 0) (.v 3))) (.mul (.v 1) (.v 2))) (.add (.neg (.mul (.v 0) (.v 3))) (.mul (.v 1) (.v 2))))) (.mul (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.add (.mul (.v 2) (.v 2)) (.mul (.v 3) (.v 3)))) (by decide +kernel)); h), fun g t => (have h := (pqQ [g, t] (.mul (.mul (.v 4) (.v 4)) (.add (.c (Q.one)) (.mul (.v 5) (.v 5)))) (.add (.mul (.v 4) (.v 4)) (.mul (.mul (.v 5) (.v 4)) (.mul (.v 5) (.v 4)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n => (have h := (pqQ [n] (.add (.mul (.mul (.v 0) (.sub (.v 0) (.c (Q.one)))) (.c (Q.inv 1))) (.mul (.mul (.sub (.v 0) (.c (Q.one))) (.sub (.v 0) (.c (qi 2)))) (.c (Q.inv 1)))) (.sub (.mul (.v 0) (.v 0)) (.sub (.mul (.c (qi 2)) (.v 0)) (.c (Q.one)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun s12 s23 s13 c12 c23 c13 cd sd => (have h := (pqQ [s12, s23, s13, c12, c23, c13, cd, sd] (.add (.mul (.sub (.mul (.mul (.v 0) (.v 5)) (.mul (.v 1) (.v 5))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.add (.mul (.mul (.v 2) (.v 6)) (.mul (.mul (.v 0) (.v 1)) (.mul (.v 2) (.v 7)))) (.mul (.mul (.v 2) (.v 7)) (.sub (.mul (.v 3) (.v 4)) (.mul (.mul (.v 0) (.v 1)) (.mul (.v 2) (.v 6))))))) (.mul (.add (.mul (.mul (.v 0) (.v 5)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.mul (.v 1) (.v 5)))) (.sub (.mul (.mul (.v 2) (.v 6)) (.sub (.mul (.v 3) (.v 4)) (.mul (.mul (.v 0) (.v 1)) (.mul (.v 2) (.v 6))))) (.mul (.mul (.v 2) (.v 7)) (.mul (.mul (.v 0) (.v 1)) (.mul (.v 2) (.v 7))))))) (.mul (.mul (.mul (.mul (.mul (.v 3) (.v 4)) (.mul (.v 5) (.v 5))) (.v 0)) (.v 1)) (.mul (.v 2) (.v 7))) (by decide +kernel)); h), fun au ac bs bb => (have h := (pqQ [au, ac, bs, bb] (.sub (.sub (.add (.sub (.v 0) (.v 2)) (.sub (.v 1) (.v 3))) (.sub (.v 0) (.v 3))) (.sub (.v 1) (.v 2))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (ve8)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (vd2)),
    (by
      as_aux_lemma =>
        exact (⟨fun M m s => (have h := (pqQ [M, m, s] (.mul (.c (qi 4)) (.sub (.sub (.mul (.mul (.c (Q.inv 1)) (.add (.v 0) (.v 2))) (.mul (.c (Q.inv 1)) (.add (.v 0) (.v 2)))) (.mul (.v 0) (.mul (.c (Q.inv 1)) (.add (.v 0) (.v 2))))) (.mul (.v 1) (.v 1)))) (.sub (.mul (.v 2) (.v 2)) (.add (.mul (.v 0) (.v 0)) (.mul (.c (qi 4)) (.mul (.v 1) (.v 1))))) (by decide +kernel)); h), fun M m s => (have h := (pqQ [M, m, s] (.mul (.mul (.c (Q.inv 1)) (.sub (.v 0) (.v 2))) (.add (.v 0) (.v 2))) (.mul (.c (Q.inv 1)) (.sub (.mul (.v 0) (.v 0)) (.mul (.v 2) (.v 2)))) (by decide +kernel)); h), by decide +kernel, by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (⟨vd68, vd72, ve2, ve3, ve8, ve14, vd67⟩)),
    (by
      as_aux_lemma =>
        exact (vd63)),
    (by
      as_aux_lemma =>
        exact (vd64)),
    (by
      as_aux_lemma =>
        exact (vd67)),
    (by
      as_aux_lemma =>
        exact (vd68)),
    (by
      as_aux_lemma =>
        exact (vd69)),
    (by
      as_aux_lemma =>
        exact (vd61)),
    (by
      as_aux_lemma =>
        exact (vd72)),
    (by
      as_aux_lemma =>
        exact (ve4)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (ve8)),
    (by
      as_aux_lemma =>
        exact (vd51)),
    (by
      as_aux_lemma =>
        exact (ve8)),
    (by
      as_aux_lemma =>
        exact (ve10)),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ C x => ⟨match decEq (C x) x with | isTrue h => Or.inl h | isFalse h => Or.inr h, fun ⟨h1, h2⟩ => h2 h1⟩, by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (vd82)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (vd80)),
    (by
      as_aux_lemma =>
        exact (⟨fun r => (have h := (pqQ [r] (.mul (.c (Q.zero)) (.v 0)) (.c (Q.zero)) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun c a b => (have h := (pqQ [c, a, b] (.sub (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 2))) (.mul (.v 0) (.sub (.v 1) (.v 2))) (by decide +kernel)); h), fun c _ _ h => Nat.mul_le_mul_left c h⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun a => (have h := (pqQ [a] (.sub (.v 0) (.v 0)) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun P G X => (have h := (pqQ [P, G, X] (.add (.mul (.neg (.mul (.mul (.c (qf 4 3)) (.v 0)) (.v 1))) (.v 2)) (.mul (.c (qf 1 3)) (.mul (.mul (.mul (.c (qi 4)) (.v 0)) (.v 1)) (.v 2)))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, fun s => (have h := (pqQ [s] (.mul (.v 0) (.c (Q.zero))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (ve34)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun P G a b => (have h := (pqQ [P, G, a, b] (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.add (.v 2) (.v 3))) (.add (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 2)) (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun P G Gm T r => (have h := (pqQ [P, G, Gm, T, r] (.mul (.mul (.mul (.c (qi 16)) (.v 0)) (.v 1)) (.sub (.mul (.v 2) (.v 4)) (.mul (.c (Q.inv 1)) (.v 3)))) (.sub (.mul (.mul (.mul (.mul (.c (qi 16)) (.v 0)) (.v 1)) (.v 4)) (.v 2)) (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun c2 ci P G rho => (have h := (pqQ [c2, ci, P, G, rho] (.mul (.mul (.v 0) (.c (Q.inv 1))) (.mul (.mul (.mul (.mul (.c (qi 8)) (.v 2)) (.v 3)) (.v 1)) (.mul (.v 4) (.v 0)))) (.mul (.mul (.mul (.mul (.c (qi 4)) (.v 2)) (.v 3)) (.v 4)) (.mul (.mul (.v 0) (.v 0)) (.v 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun P G8 T vi => (have h := (pqQ [P, G8, T, vi] (.mul (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 2)) (.v 3)) (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.mul (.v 1) (.v 3))) (.v 2)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun s => (have h := (pqQ [s] (.add (.mul (.c (Q.inv 1)) (.mul (.sub (.v 0) (.c (Q.zero))) (.sub (.v 0) (.c (Q.zero))))) (.mul (.c (Q.inv 1)) (.mul (.sub (.neg (.v 0)) (.c (Q.zero))) (.sub (.neg (.v 0)) (.c (Q.zero)))))) (.mul (.v 0) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun r C u => (have h := (pqQ [r, C, u] (.mul (.v 0) (.sub (.c (Q.one)) (.sub (.c (Q.one)) (.mul (.v 1) (.v 2))))) (.mul (.v 1) (.mul (.v 0) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun P G M ci => (have h := (pqQ [P, G, M, ci] (.mul (.mul (.c (qi 4)) (.v 0)) (.mul (.mul (.mul (.c (qi 2)) (.v 1)) (.mul (.v 2) (.v 3))) (.mul (.mul (.c (qi 2)) (.v 1)) (.mul (.v 2) (.v 3))))) (.mul (.mul (.mul (.mul (.c (qi 16)) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (by decide +kernel)); h), fun M h => (have h := (pqQ [M, h] (.sub (.mul (.add (.v 2) (.v 4)) (.add (.v 2) (.v 4))) (.mul (.v 2) (.v 2))) (.add (.mul (.mul (.c (qi 2)) (.v 2)) (.v 4)) (.mul (.v 4) (.v 4))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun a b => (have h := (pqQ [a, b] (.neg (.v 0)) (.add (.neg (.add (.v 0) (.v 1))) (.v 1)) (by decide +kernel)); h), fun o i H => (have h := (pqQ [o, i, H] (.add (.sub (.v 2) (.v 3)) (.v 4)) (.sub (.add (.v 2) (.v 4)) (.v 3)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (ve0)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun P G rho p L => (have h := (pqQ [P, G, rho, p, L] (.mul (.neg (.c (Q.inv 1))) (.add (.mul (.c (qf 1 3)) (.add (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 2)) (.v 4))) (.sub (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 3)) (.v 4)))) (.add (.mul (.neg (.mul (.mul (.c (qf 4 3)) (.v 0)) (.v 1))) (.add (.v 2) (.mul (.c (qi 3)) (.v 3)))) (.mul (.c (qf 1 3)) (.v 4))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun k x y ci => (have h := (pqQ [k, x, y, ci] (.mul (.mul (.v 0) (.add (.sub (.mul (.sub (.v 1) (.c (Q.zero))) (.sub (.v 1) (.c (Q.zero)))) (.mul (.c (Q.inv 1)) (.add (.mul (.sub (.v 1) (.c (Q.zero))) (.sub (.v 2) (.c (Q.zero)))) (.mul (.sub (.v 2) (.c (Q.zero))) (.sub (.v 1) (.c (Q.zero))))))) (.mul (.sub (.v 2) (.c (Q.zero))) (.sub (.v 2) (.c (Q.zero)))))) (.v 3)) (.mul (.mul (.v 0) (.add (.sub (.mul (.v 1) (.v 1)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 1) (.v 2)) (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.v 2)))) (.v 3)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (ve59)),
    (by
      as_aux_lemma =>
        exact (by
            intro xs
            induction xs with
            | nil => exact ⟨Or.inl rfl, fun ⟨_, h⟩ => Bool.noConfusion h⟩
            | cons a t ih =>
              cases a with
              | zero => exact ih
              | succ k => exact ⟨Or.inr rfl, fun ⟨h, _⟩ => Bool.noConfusion h⟩)),
    (by
      as_aux_lemma =>
        exact (⟨by
            have h0 : ∀ a b : Nat, a + b = 0 → a = 0 ∧ b = 0 := fun a b h =>
              match a, b, h with
              | 0, 0, _ => ⟨rfl, rfl⟩
              | _, _ + 1, h => Nat.noConfusion h
              | _ + 1, 0, h => Nat.noConfusion h
            intro xs
            induction xs with
            | nil => exact ⟨fun _ x hx => nomatch hx, fun _ => rfl⟩
            | cons a t ih =>
              constructor
              · intro h x hx
                have hh : a + t.foldr (· + ·) 0 = 0 := h
                match hx with
                | List.Mem.head _ => exact (h0 _ _ hh).1
                | List.Mem.tail _ hx' => exact ih.1 (h0 _ _ hh).2 x hx'
              · intro h
                have ha : a = 0 := h a (List.Mem.head t)
                have ht : t.foldr (· + ·) 0 = 0 := ih.2 (fun x hx => h x (List.Mem.tail a hx))
                show a + t.foldr (· + ·) 0 = 0
                rw [ha, ht], by
            intro M xs
            induction xs with
            | nil => intro _; exact Nat.le_refl 0
            | cons a t ih =>
              intro h
              have h1 : a ≤ M := h a (List.Mem.head t)
              have h2 : t.foldr (· + ·) 0 ≤ t.length * M := ih (fun x hx => h x (List.Mem.tail a hx))
              show a + t.foldr (· + ·) 0 ≤ (t.length + 1) * M
              rw [Nat.succ_mul, Nat.add_comm (t.length * M) M]
              exact Nat.add_le_add h1 h2⟩)),
    (by
      as_aux_lemma =>
        exact (fun X => (have h := (pqQ [X] (.add (.sub (.c (Q.one)) (.v 0)) (.v 0)) (.c (Q.one)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun P x => (have h := (pqQ [P, x] (.v 0) (.add (.mul (.v 0) (.sub (.c (Q.one)) (.v 1))) (.mul (.v 0) (.v 1))) (by decide +kernel)); h), fun P x => (have h := (pqQ [P, x] (.mul (.mul (.v 0) (.sub (.c (Q.one)) (.v 1))) (.v 1)) (.mul (.mul (.v 0) (.v 1)) (.sub (.c (Q.one)) (.v 1))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun x0 x1 x2 x3 x4 x5 x6 d0 d1 d2 d3 d4 d5 d6 h => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, d0, d1, d2, d3, d4, d5, d6, h] (.sub (.add (.add (.add (.add (.add (.add (.mul (.add (.v 0) (.mul (.v 14) (.v 7))) (.add (.v 0) (.mul (.v 14) (.v 7)))) (.mul (.add (.v 1) (.mul (.v 14) (.v 8))) (.add (.v 1) (.mul (.v 14) (.v 8))))) (.mul (.add (.v 2) (.mul (.v 14) (.v 9))) (.add (.v 2) (.mul (.v 14) (.v 9))))) (.mul (.add (.v 3) (.mul (.v 14) (.v 10))) (.add (.v 3) (.mul (.v 14) (.v 10))))) (.mul (.add (.v 4) (.mul (.v 14) (.v 11))) (.add (.v 4) (.mul (.v 14) (.v 11))))) (.mul (.add (.v 5) (.mul (.v 14) (.v 12))) (.add (.v 5) (.mul (.v 14) (.v 12))))) (.mul (.add (.v 6) (.mul (.v 14) (.v 13))) (.add (.v 6) (.mul (.v 14) (.v 13))))) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6)))) (.add (.mul (.mul (.c (qi 2)) (.v 14)) (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 7)) (.mul (.v 1) (.v 8))) (.mul (.v 2) (.v 9))) (.mul (.v 3) (.v 10))) (.mul (.v 4) (.v 11))) (.mul (.v 5) (.v 12))) (.mul (.v 6) (.v 13)))) (.mul (.mul (.v 14) (.v 14)) (.add (.add (.add (.add (.add (.add (.mul (.v 7) (.v 7)) (.mul (.v 8) (.v 8))) (.mul (.v 9) (.v 9))) (.mul (.v 10) (.v 10))) (.mul (.v 11) (.v 11))) (.mul (.v 12) (.v 12))) (.mul (.v 13) (.v 13))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun x y => (have h := (pqQ [x, y] (.sub (.add (.mul (.v 0) (.mul (.sub (.c (Q.one)) (.v 0)) (.v 1))) (.v 0)) (.c (Q.one))) (.mul (.sub (.c (Q.one)) (.v 0)) (.sub (.mul (.v 0) (.v 1)) (.c (Q.one)))) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (va0)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (ve80)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun H => (have h := (pqQ [H] (.sub (.mul (.mul (.c (qi 3)) (.v 0)) (.mul (.c (qi 3)) (.v 0))) (.mul (.c (qi 3)) (.mul (.v 0) (.v 0)))) (.mul (.c (qi 6)) (.mul (.v 0) (.v 0))) (by decide +kernel)); h), fun H m P G => (have h := (pqQ [H, m, P, G] (.mul (.mul (.mul (.c (qi 3)) (.mul (.v 0) (.v 0))) (.v 1)) (.mul (.mul (.c (qi 16)) (.v 2)) (.v 3))) (.mul (.mul (.c (qi 6)) (.mul (.v 0) (.v 0))) (.mul (.v 1) (.mul (.mul (.c (qi 8)) (.v 2)) (.v 3)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun u X => (have h := (pqQ [u, X] (.add (.mul (.mul (.c (qi 3)) (.v 0)) (.v 1)) (.mul (.mul (.c (qi 3)) (.sub (.c (Q.one)) (.v 0))) (.v 1))) (.mul (.c (qi 3)) (.v 1)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun h c r e => (have h := (pqQ [h, c, r, e] (.mul (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.mul (.mul (.mul (.v 1) (.v 1)) (.mul (.v 1) (.v 1))) (.v 4))) (.mul (.mul (.v 0) (.mul (.mul (.mul (.v 1) (.v 1)) (.mul (.v 1) (.v 1))) (.v 1))) (.mul (.v 2) (.v 4))) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, fun h H e K => (have h := (pqQ [h, H, e, K] (.mul (.mul (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.mul (.mul (.v 0) (.v 1)) (.v 2))) (.mul (.v 0) (.v 3))) (.mul (.mul (.mul (.v 0) (.v 0)) (.v 0)) (.mul (.mul (.v 1) (.v 1)) (.mul (.mul (.v 2) (.v 2)) (.v 3)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨ve87, va0⟩)),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero, z.getD 40 Q.zero] (.mul (.v 40) (.sub (.mul (.v 0) (.v 5)) (.mul (.v 1) (.v 4)))) (.neg (.mul (.v 40) (.sub (.mul (.v 1) (.v 4)) (.mul (.v 0) (.v 5))))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero, z.getD 30 Q.zero, z.getD 31 Q.zero, z.getD 32 Q.zero, z.getD 33 Q.zero, z.getD 34 Q.zero, z.getD 35 Q.zero, z.getD 36 Q.zero, z.getD 37 Q.zero, z.getD 38 Q.zero, z.getD 39 Q.zero, z.getD 40 Q.zero] (.mul (.v 40) (.add (.add (.sub (.sub (.add (.mul (.v 12) (.v 6)) (.mul (.v 1) (.v 32))) (.mul (.v 16) (.v 5))) (.mul (.v 2) (.v 28))) (.sub (.sub (.add (.mul (.v 17) (.v 4)) (.mul (.v 2) (.v 25))) (.mul (.v 9) (.v 6))) (.mul (.v 0) (.v 33)))) (.sub (.sub (.add (.mul (.v 10) (.v 5)) (.mul (.v 0) (.v 30))) (.mul (.v 14) (.v 4))) (.mul (.v 1) (.v 26))))) (.mul (.v 40) (.sub (.add (.add (.mul (.sub (.v 12) (.v 9)) (.v 6)) (.mul (.sub (.v 17) (.v 14)) (.v 4))) (.mul (.sub (.v 10) (.v 16)) (.v 5))) (.add (.add (.mul (.v 0) (.sub (.v 33) (.v 30))) (.mul (.v 1) (.sub (.v 26) (.v 32)))) (.mul (.v 2) (.sub (.v 28) (.v 25)))))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun P G c4 EF u w => (have h := (pqQ [P, G, c4, EF, u, w] (.mul (.mul (.mul (.mul (.c (qi 16)) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.mul (.v 2) (.v 3)) (.v 4))) (.v 5)) (.mul (.mul (.mul (.c (qi 4)) (.v 1)) (.v 3)) (.mul (.mul (.mul (.mul (.c (qi 4)) (.v 0)) (.v 1)) (.v 4)) (.mul (.v 2) (.v 5)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun G => (have h := (pqQ [G] (.mul (.mul (.c (qi 4)) (.v 0)) (.c (Q.zero))) (.c (Q.zero)) (by decide +kernel)); h), vc22⟩)),
    (by
      as_aux_lemma =>
        exact (fun G EF r => (have h := (pqQ [G, EF, r] (.mul (.mul (.mul (.c (qi 4)) (.v 0)) (.v 1)) (.v 2)) (.mul (.v 1) (.mul (.mul (.c (qi 4)) (.v 0)) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vb47)),
    (by
      as_aux_lemma =>
        exact (⟨fun rho uk kk => (have h := (pqQ [rho, uk, kk] (.add (.mul (.add (.v 0) (.c (Q.zero))) (.mul (.v 1) (.v 1))) (.mul (.c (Q.zero)) (.v 2))) (.mul (.v 0) (.mul (.v 1) (.v 1))) (by decide +kernel)); h), fun _ _ => Nat.zero_le _⟩)),
    (by
      as_aux_lemma =>
        exact (⟨vd43, vc11⟩)),
    (by
      as_aux_lemma =>
        exact (fun x0 x1 x2 x3 x4 x5 x6 => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6] (.add (.add (.add (.add (.add (.add (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun a b c d h1 h2 v1 v2 => (have h := (pqQ [a, b, c, d, h1, h2, v1, v2] (.sub (.add (.mul (.v 0) (.add (.v 4) (.v 6))) (.mul (.v 1) (.add (.v 5) (.v 7)))) (.add (.mul (.v 0) (.v 4)) (.mul (.v 1) (.v 5)))) (.add (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (by decide +kernel)); h), fun h y => (have h := (pqQ [h, y] (.add (.mul (.c (Q.one)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.v 1))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun g11 g12 g22 hx hy vx vy => (have h := (pqQ [g11, g12, g22, hx, hy, vx, vy] (.add (.add (.mul (.v 0) (.mul (.add (.v 3) (.v 5)) (.add (.v 3) (.v 5)))) (.mul (.v 1) (.add (.mul (.add (.v 3) (.v 5)) (.add (.v 4) (.v 6))) (.mul (.add (.v 4) (.v 6)) (.add (.v 3) (.v 5)))))) (.mul (.v 2) (.mul (.add (.v 4) (.v 6)) (.add (.v 4) (.v 6))))) (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 3) (.v 3))) (.mul (.v 1) (.add (.mul (.v 3) (.v 4)) (.mul (.v 4) (.v 3))))) (.mul (.v 2) (.mul (.v 4) (.v 4)))) (.mul (.c (qi 2)) (.add (.add (.mul (.v 0) (.mul (.v 3) (.v 5))) (.mul (.v 1) (.add (.mul (.v 3) (.v 6)) (.mul (.v 4) (.v 5))))) (.mul (.v 2) (.mul (.v 4) (.v 6)))))) (.add (.add (.mul (.v 0) (.mul (.v 5) (.v 5))) (.mul (.v 1) (.add (.mul (.v 5) (.v 6)) (.mul (.v 6) (.v 5))))) (.mul (.v 2) (.mul (.v 6) (.v 6))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by
            intro steps
            induction steps with
            | nil => intro _; rfl
            | cons a t ih =>
              intro h
              show a + t.foldr (· + ·) 0 = 0
              rw [h a (List.Mem.head t), ih (fun s hs => h s (List.Mem.tail a hs))])),
    (by
      as_aux_lemma =>
        exact (fun h => (have h := (pqQ [h] (.add (.mul (.v 0) (.v 0)) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.v 0) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun ax ay bx by => (have h := (pqQ [ax, ay, bx, by] (.sub (.mul (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 1) (.v 0))))) (.mul (.v 1) (.v 1))) (.add (.sub (.mul (.v 2) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 2) (.v 3)) (.mul (.v 3) (.v 2))))) (.mul (.v 3) (.v 3)))) (.mul (.add (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))))) (.mul (.v 1) (.v 3))) (.add (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))))) (.mul (.v 1) (.v 3))))) (.mul (.c (qf 3 4)) (.mul (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))))) (by decide +kernel)); h), fun a0 a1 a2 b0 b1 b2 => (have h := (pqQ [a0, a1, a2, b0, b1, b2] (.sub (.mul (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.add (.add (.mul (.v 3) (.v 3)) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5)))) (.mul (.add (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 4))) (.mul (.v 2) (.v 5))) (.add (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 4))) (.mul (.v 2) (.v 5))))) (.add (.add (.mul (.sub (.mul (.v 0) (.v 4)) (.mul (.v 1) (.v 3))) (.sub (.mul (.v 0) (.v 4)) (.mul (.v 1) (.v 3)))) (.mul (.sub (.mul (.v 0) (.v 5)) (.mul (.v 2) (.v 3))) (.sub (.mul (.v 0) (.v 5)) (.mul (.v 2) (.v 3))))) (.mul (.sub (.mul (.v 1) (.v 5)) (.mul (.v 2) (.v 4))) (.sub (.mul (.v 1) (.v 5)) (.mul (.v 2) (.v 4))))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun A D0 J0 J1 J2 J3 => (have h := (pqQ [A, D0, J0, J1, J2, J3] (.add (.mul (.v 0) (.add (.mul (.v 0) (.add (.mul (.v 0) (.add (.mul (.v 0) (.v 1)) (.v 2))) (.v 3))) (.v 4))) (.v 5)) (.add (.add (.add (.add (.mul (.mul (.mul (.v 0) (.v 0)) (.mul (.v 0) (.v 0))) (.v 1)) (.mul (.mul (.mul (.v 0) (.v 0)) (.v 0)) (.v 2))) (.mul (.mul (.v 0) (.v 0)) (.v 3))) (.mul (.v 0) (.v 4))) (.v 5)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun D Dp h => (have h := (pqQ [D, Dp, h] (.sub (.mul (.add (.v 0) (.mul (.v 2) (.v 1))) (.add (.v 0) (.mul (.v 2) (.v 1)))) (.mul (.v 0) (.v 0))) (.add (.mul (.mul (.c (qi 2)) (.v 2)) (.mul (.v 0) (.v 1))) (.mul (.mul (.v 2) (.v 2)) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by
            intro y j h n
            induction n with
            | zero => exact Nat.le_refl _
            | succ n ih =>
              show y (n + 1) ≤ y 0 + (Nat.rec (motive := fun _ => Nat) 0 (fun k s => s + j k) n + j n)
              rw [← Nat.add_assoc]
              exact Nat.le_trans (h n) (Nat.add_le_add_right ih (j n)))),
    (by
      as_aux_lemma =>
        exact (by
            intro y h h0 n
            induction n with
            | zero => exact h0
            | succ n ih => exact Nat.eq_zero_of_le_zero (Eq.mp (congrArg (fun z => y (n + 1) ≤ z + 0) ih) (h n)))),
    (by
      as_aux_lemma =>
        exact (vf6)),
    (by
      as_aux_lemma =>
        exact (fun d0 d1 d2 d3 d4 d5 => (have h := (pqQ [d0, d1, d2, d3, d4, d5] (.add (.add (.add (.add (.add (.mul (.v 0) (.add (.sub (.v 1) (.mul (.c (qi 2)) (.v 0))) (.v 5))) (.mul (.v 1) (.add (.sub (.v 2) (.mul (.c (qi 2)) (.v 1))) (.v 0)))) (.mul (.v 2) (.add (.sub (.v 3) (.mul (.c (qi 2)) (.v 2))) (.v 1)))) (.mul (.v 3) (.add (.sub (.v 4) (.mul (.c (qi 2)) (.v 3))) (.v 2)))) (.mul (.v 4) (.add (.sub (.v 5) (.mul (.c (qi 2)) (.v 4))) (.v 3)))) (.mul (.v 5) (.add (.sub (.v 0) (.mul (.c (qi 2)) (.v 5))) (.v 4)))) (.neg (.add (.add (.add (.add (.add (.mul (.sub (.v 1) (.v 0)) (.sub (.v 1) (.v 0))) (.mul (.sub (.v 2) (.v 1)) (.sub (.v 2) (.v 1)))) (.mul (.sub (.v 3) (.v 2)) (.sub (.v 3) (.v 2)))) (.mul (.sub (.v 4) (.v 3)) (.sub (.v 4) (.v 3)))) (.mul (.sub (.v 5) (.v 4)) (.sub (.v 5) (.v 4)))) (.mul (.sub (.v 0) (.v 5)) (.sub (.v 0) (.v 5))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun l a b => (have h := (pqQ [l, a, b] (.sub (.add (.mul (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.v 1) (.v 2)))) (.mul (.sub (.mul (.v 0) (.v 1)) (.v 2)) (.sub (.mul (.v 0) (.v 1)) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vc11)),
    (by
      as_aux_lemma =>
        exact (vc19)),
    (by
      as_aux_lemma =>
        exact (fun l _ q h => Nat.mul_le_mul_right l (Nat.le_trans h (Nat.le_add_right q q)))),
    (by
      as_aux_lemma =>
        exact (⟨fun k => Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k)), vc11⟩)),
    (by
      as_aux_lemma =>
        exact (fun a0 l E => (have h := (pqQ [a0, l, E] (.mul (.v 0) (.neg (.mul (.v 1) (.v 2)))) (.mul (.neg (.v 1)) (.mul (.v 0) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun lk l1 t => (have h := (pqQ [lk, l1, t] (.sub (.neg (.mul (.mul (.c (qi 2)) (.v 0)) (.v 2))) (.neg (.mul (.mul (.c (qi 2)) (.v 1)) (.v 2)))) (.neg (.mul (.mul (.c (qi 2)) (.sub (.v 0) (.v 1))) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun a0 P l E => (have h := (pqQ [a0, P, l, E] (.mul (.v 0) (.neg (.mul (.mul (.v 1) (.v 2)) (.v 3)))) (.mul (.neg (.mul (.v 1) (.v 2))) (.mul (.v 0) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun l E J r => (have h := (pqQ [l, E, J, r] (.add (.add (.mul (.neg (.v 0)) (.mul (.c (qi 2)) (.v 1))) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.c (qi 2)) (.v 1)))) (.mul (.mul (.v 2) (.v 2)) (.v 3))) (.add (.mul (.neg (.v 0)) (.v 1)) (.mul (.mul (.v 2) (.v 2)) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun l E0 c E => (have h := (pqQ [l, E0, c, E] (.add (.mul (.v 1) (.neg (.mul (.v 0) (.v 3)))) (.mul (.v 2) (.mul (.v 0) (.v 3)))) (.add (.mul (.neg (.v 0)) (.add (.mul (.v 1) (.v 3)) (.mul (.v 2) (.sub (.c (Q.one)) (.v 3))))) (.mul (.v 0) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun J0 b l Eb El u => (have h := (pqQ [J0, b, l, Eb, El, u] (.mul (.v 0) (.mul (.add (.mul (.neg (.v 1)) (.v 3)) (.mul (.v 2) (.v 4))) (.v 5))) (.add (.mul (.neg (.v 2)) (.mul (.v 0) (.mul (.sub (.v 3) (.v 4)) (.v 5)))) (.mul (.mul (.v 0) (.v 3)) (.mul (.sub (.v 2) (.v 1)) (.v 5)))) (by decide +kernel)); h), fun J0 u => (have h := (pqQ [J0, u] (.mul (.v 0) (.mul (.sub (.c (Q.one)) (.c (Q.one))) (.v 1))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (vc8)),
    (by
      as_aux_lemma =>
        exact (fun P u w1 w2 w3 w4 => (have h := (pqQ [P, u, w1, w2, w3, w4] (.add (.add (.add (.mul (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 2)) (.v 1)) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 2)) (.v 1))) (.mul (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 3)) (.v 1)) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 3)) (.v 1)))) (.mul (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 4)) (.v 1)) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 4)) (.v 1)))) (.mul (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 5)) (.v 1)) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 5)) (.v 1)))) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.c (qi 2)) (.v 0))) (.mul (.add (.add (.add (.mul (.v 2) (.v 2)) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun P Ri ki Rj kj => (have h := (pqQ [P, Ri, ki, Rj, kj] (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.v 1) (.v 2))) (.mul (.v 3) (.v 4))) (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.v 3) (.v 4))) (.mul (.v 1) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun e R1 R2 R3 R4 => (have h := (pqQ [e, R1, R2, R3, R4] (.add (.add (.add (.mul (.mul (.v 1) (.v 1)) (.mul (.v 0) (.v 0))) (.mul (.mul (.v 2) (.v 2)) (.mul (.v 0) (.v 0)))) (.mul (.mul (.v 3) (.v 3)) (.mul (.v 0) (.v 0)))) (.mul (.mul (.v 4) (.v 4)) (.mul (.v 0) (.v 0)))) (.mul (.mul (.v 0) (.v 0)) (.add (.add (.add (.mul (.v 1) (.v 1)) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun r5 ri5 b => (have h := (pqQ [r5, ri5, b] (.mul (.v 0) (.mul (.neg (.mul (.c (qi 4)) (.v 2))) (.v 1))) (.mul (.neg (.mul (.c (qi 4)) (.v 2))) (.mul (.v 0) (.v 1))) (by decide +kernel)); h), fun P3 r5 ri5 => (have h := (pqQ [P3, r5, ri5] (.mul (.mul (.v 0) (.v 1)) (.mul (.c (qi 4)) (.v 2))) (.mul (.mul (.c (qi 4)) (.v 0)) (.mul (.v 1) (.v 2))) (by decide +kernel)); h), fun r4 ri4 b => (have h := (pqQ [r4, ri4, b] (.mul (.v 0) (.mul (.neg (.mul (.c (qi 3)) (.v 2))) (.v 1))) (.mul (.neg (.mul (.c (qi 3)) (.v 2))) (.mul (.v 0) (.v 1))) (by decide +kernel)); h), rfl, rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun c2 ci J => (have h := (pqQ [c2, ci, J] (.neg (.mul (.v 0) (.neg (.mul (.v 2) (.v 1))))) (.mul (.v 2) (.mul (.v 0) (.v 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun Pw A Ai => (have h := (pqQ [Pw, A, Ai] (.mul (.mul (.v 0) (.v 2)) (.v 1)) (.mul (.v 0) (.mul (.v 1) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vf27)),
    (by
      as_aux_lemma =>
        exact (⟨fun ax ay bx by => (have h := (pqQ [ax, ay, bx, by] (.add (.sub (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2))) (.mul (.c (Q.inv 1)) (.add (.mul (.sub (.v 0) (.v 2)) (.sub (.v 1) (.v 3))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 0) (.v 2)))))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3)))) (.sub (.add (.add (.sub (.mul (.v 0) (.v 0)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 1)) (.mul (.v 1) (.v 0))))) (.mul (.v 1) (.v 1))) (.add (.sub (.mul (.v 2) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 2) (.v 3)) (.mul (.v 3) (.v 2))))) (.mul (.v 3) (.v 3)))) (.mul (.c (qi 2)) (.add (.sub (.mul (.v 0) (.v 2)) (.mul (.c (Q.inv 1)) (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))))) (.mul (.v 1) (.v 3))))) (by decide +kernel)); h), vf4⟩)),
    (by
      as_aux_lemma =>
        exact (fun a x e L => (have h := (pqQ [a, x, e, L] (.sub (.add (.mul (.v 0) (.v 1)) (.mul (.sub (.c (Q.one)) (.v 0)) (.v 2))) (.v 3)) (.add (.mul (.v 0) (.sub (.v 1) (.v 3))) (.mul (.sub (.c (Q.one)) (.v 0)) (.sub (.v 2) (.v 3)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun x r => Nat.le_add_right (x * x) r)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ h => h.1)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun g1 g2 m11 m12 m22 => (have h := (pqQ [g1, g2, m11, m12, m22] (.add (.mul (.v 0) (.neg (.add (.mul (.v 2) (.v 0)) (.mul (.v 3) (.v 1))))) (.mul (.v 1) (.neg (.add (.mul (.v 3) (.v 0)) (.mul (.v 4) (.v 1)))))) (.neg (.add (.mul (.v 0) (.add (.mul (.v 2) (.v 0)) (.mul (.v 3) (.v 1)))) (.mul (.v 1) (.add (.mul (.v 3) (.v 0)) (.mul (.v 4) (.v 1)))))) (by decide +kernel)); h), fun v1 v2 x2 x3 x4 a11 a12 a21 a22 => (have h := (pqQ [v1, v2, x2, x3, x4, a11, a12, a21, a22] (.add (.add (.mul (.add (.mul (.v 5) (.v 5)) (.mul (.v 7) (.v 7))) (.mul (.v 0) (.v 0))) (.mul (.c (qi 2)) (.mul (.add (.mul (.v 5) (.v 6)) (.mul (.v 7) (.v 8))) (.mul (.v 0) (.v 1))))) (.mul (.add (.mul (.v 6) (.v 6)) (.mul (.v 8) (.v 8))) (.mul (.v 1) (.v 1)))) (.add (.mul (.add (.mul (.v 5) (.v 0)) (.mul (.v 6) (.v 1))) (.add (.mul (.v 5) (.v 0)) (.mul (.v 6) (.v 1)))) (.mul (.add (.mul (.v 7) (.v 0)) (.mul (.v 8) (.v 1))) (.add (.mul (.v 7) (.v 0)) (.mul (.v 8) (.v 1))))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (ve35)),
    (by
      as_aux_lemma =>
        exact (fun B W => (have h := (pqQ [B, W] (.neg (.v 0)) (.add (.neg (.add (.v 0) (.v 1))) (.v 1)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vb47)),
    (by
      as_aux_lemma =>
        exact (fun r GM w u => (have h := (pqQ [r, GM, w, u] (.mul (.add (.mul (.sub (.v 0) (.mul (.c (qi 2)) (.v 1))) (.v 2)) (.mul (.mul (.c (qi 2)) (.v 1)) (.v 2))) (.mul (.sub (.v 0) (.mul (.c (qi 2)) (.v 1))) (.v 3))) (.mul (.mul (.v 0) (.v 3)) (.mul (.sub (.v 0) (.mul (.c (qi 2)) (.v 1))) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (ve41)),
    (by
      as_aux_lemma =>
        exact (fun w1 w2 w3 => (have h := (pqQ [w1, w2, w3] (.add (.add (.mul (.v 0) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.v 1) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.v 2) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vf37)),
    (by
      as_aux_lemma =>
        exact (⟨fun P G r rp h => (have h := (pqQ [P, G, r, rp, h] (.sub (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.add (.v 2) (.mul (.v 4) (.v 3)))) (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 2))) (.mul (.v 4) (.mul (.mul (.mul (.c (qi 8)) (.v 0)) (.v 1)) (.v 3))) (by decide +kernel)); h), fun c _ _ h => Nat.mul_le_mul_left c h⟩)),
    (by
      as_aux_lemma =>
        exact (fun P G X L => (have h := (pqQ [P, G, X, L] (.add (.mul (.neg (.mul (.mul (.c (qf 4 3)) (.v 0)) (.v 1))) (.v 2)) (.mul (.c (qf 1 3)) (.v 3))) (.mul (.c (qf 1 3)) (.sub (.v 3) (.mul (.mul (.mul (.c (qi 4)) (.v 0)) (.v 1)) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun X K Y => (have h := (pqQ [X, K, Y] (.sub (.add (.v 0) (.v 2)) (.v 1)) (.add (.sub (.v 0) (.v 1)) (.v 2)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun rp a rho ad ai => (have h := (pqQ [rp, a, rho, ad, ai] (.add (.mul (.v 0) (.mul (.mul (.v 1) (.v 1)) (.v 1))) (.mul (.mul (.c (qi 3)) (.v 2)) (.mul (.mul (.v 1) (.v 1)) (.v 3)))) (.add (.add (.mul (.mul (.mul (.v 1) (.v 1)) (.v 1)) (.v 0)) (.mul (.mul (.c (qi 3)) (.v 2)) (.mul (.mul (.mul (.v 1) (.v 1)) (.v 3)) (.mul (.v 1) (.v 4))))) (.mul (.mul (.mul (.c (qi 3)) (.v 2)) (.mul (.mul (.v 1) (.v 1)) (.v 3))) (.sub (.c (Q.one)) (.mul (.v 1) (.v 4))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun P G rho p L K => (have h := (pqQ [P, G, rho, p, L, K] (.sub (.add (.mul (.neg (.mul (.mul (.c (qf 4 3)) (.v 0)) (.v 1))) (.add (.v 2) (.mul (.c (qi 3)) (.v 3)))) (.mul (.c (qf 1 3)) (.v 4))) (.add (.sub (.mul (.mul (.mul (.c (qf 8 3)) (.v 0)) (.v 1)) (.v 2)) (.v 5)) (.mul (.c (qf 1 3)) (.v 4)))) (.add (.mul (.neg (.mul (.mul (.c (qi 4)) (.v 0)) (.v 1))) (.add (.v 2) (.v 3))) (.v 5)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun C => (have h := (pqQ [C] (.mul (.v 0) (.c (Q.zero))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vb47)),
    (by
      as_aux_lemma =>
        exact (va32)),
    (by
      as_aux_lemma =>
        exact (vc8)),
    (by
      as_aux_lemma =>
        exact (vf4)),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, fun u w x h => (have h := (pqQ [u, w, x, h] (.mul (.mul (.v 3) (.v 2)) (.sub (.add (.c (Q.one)) (.v 2)) (.add (.add (.c (Q.one)) (.v 2)) (.v 3)))) (.mul (.neg (.v 3)) (.mul (.v 3) (.v 2))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, fun E x Ei => (have h := (pqQ [E, x, Ei] (.mul (.v 0) (.add (.c (Q.one)) (.mul (.v 1) (.v 2)))) (.add (.v 0) (.mul (.v 1) (.mul (.v 0) (.v 2)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun c P => (have h := (pqQ [c, P] (.mul (.v 1) (.v 0)) (.mul (.v 0) (.v 1)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun w wi => (have h := (pqQ [w, wi] (.mul (.v 0) (.v 1)) (.mul (.v 1) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (ve69)),
    (by
      as_aux_lemma =>
        exact (fun D r => (have h := (pqQ [D, r] (.mul (.v 0) (.v 1)) (.mul (.v 1) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ h => Nat.le_of_sub_eq_zero h, vc22⟩)),
    (by
      as_aux_lemma =>
        exact (fun a b => (have h := (pqQ [a, b] (.sub (.sub (.v 0) (.v 1)) (.c (Q.zero))) (.sub (.v 0) (.v 1)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun a b c d => (have h := (pqQ [a, b, c, d] (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.neg (.v 2)))) (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (by decide +kernel)); h), fun a b c d => (have h := (pqQ [a, b, c, d] (.add (.mul (.v 0) (.neg (.v 1))) (.mul (.v 1) (.v 0))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ _ h1 h2 x => ⟨h2 x, h1 x⟩, fun _ _ h => Nat.le_of_sub_eq_zero h⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p => by rw [Nat.add_comm 1 p])),
    (by
      as_aux_lemma =>
        exact (fun _ _ q h => Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ q) h)),
    (by
      as_aux_lemma =>
        exact (⟨fun a b c d => Nat.le_add_left d (a + b + c), fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 => Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p => (vd82.1 1 p).trans (Nat.one_mul p))),
    (by
      as_aux_lemma =>
        exact (fun c a b d n => (have h := (pqQ [c, a, b, d, n] (.mul (.v 0) (.add (.add (.mul (.v 1) (.mul (.v 4) (.v 4))) (.mul (.v 2) (.v 4))) (.v 3))) (.add (.add (.mul (.mul (.v 0) (.v 1)) (.mul (.v 4) (.v 4))) (.mul (.mul (.v 0) (.v 2)) (.v 4))) (.mul (.v 0) (.v 3))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun k => Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.zero_le k)))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun p h => Nat.mul_le_mul_left p h)),
    (by
      as_aux_lemma =>
        exact (fun _ h => Nat.eq_zero_of_le_zero h)),
    (by
      as_aux_lemma =>
        exact (fun mu E Ei => (have h := (pqQ [mu, E, Ei] (.mul (.mul (.mul (.c (qi 2)) (.v 0)) (.v 1)) (.mul (.v 2) (.c (qf 1 4)))) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 1) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun g li L => (have h := (pqQ [g, li, L] (.add (.mul (.neg (.mul (.v 0) (.v 0))) (.v 1)) (.mul (.mul (.c (Q.inv 1)) (.v 2)) (.mul (.mul (.v 0) (.v 1)) (.mul (.v 0) (.v 1))))) (.add (.neg (.mul (.mul (.c (Q.inv 1)) (.mul (.v 0) (.v 0))) (.v 1))) (.mul (.mul (.mul (.c (Q.inv 1)) (.mul (.v 0) (.v 0))) (.v 1)) (.sub (.mul (.v 2) (.v 1)) (.c (Q.one))))) (by decide +kernel)); h), fun li mu e => (have h := (pqQ [li, mu, e] (.sub (.v 2) (.mul (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.mul (.c (qi 2)) (.v 1)) (.v 2)))) (.mul (.sub (.c (Q.one)) (.mul (.v 1) (.v 0))) (.v 2)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ h => Nat.mul_le_mul h h)),
    (by
      as_aux_lemma =>
        exact (fun mi L => (have h := (pqQ [mi, L] (.mul (.mul (.c (qi 2)) (.v 0)) (.mul (.c (Q.inv 1)) (.v 1))) (.mul (.v 1) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun a b _ d p h => ⟨Nat.mul_le_mul_left a (Eq.mp (congrArg (fun z => z ≤ p * p) (Nat.mul_one p)) (Nat.mul_le_mul_left p h)), Nat.mul_le_mul_left b (Eq.mp (congrArg (fun z => z ≤ p * p) (Nat.mul_one p)) (Nat.mul_le_mul_left p h)), Nat.mul_le_mul_left d (Eq.mp (congrArg (fun z => z ≤ p * p) (Nat.mul_one p)) (Nat.mul_le_mul_left p h))⟩)),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero] (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 3) (.v 6))) (.mul (.v 0) (.mul (.v 4) (.v 9)))) (.mul (.v 0) (.mul (.v 5) (.v 12)))) (.mul (.v 1) (.mul (.v 3) (.v 7)))) (.mul (.v 1) (.mul (.v 4) (.v 10)))) (.mul (.v 1) (.mul (.v 5) (.v 13)))) (.mul (.v 2) (.mul (.v 3) (.v 8)))) (.mul (.v 2) (.mul (.v 4) (.v 11)))) (.mul (.v 2) (.mul (.v 5) (.v 14)))) (.mul (.c (Q.inv 1)) (.add (.add (.mul (.v 3) (.mul (.c (qi 2)) (.add (.add (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.mul (.v 2) (.v 8))))) (.mul (.v 4) (.mul (.c (qi 2)) (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11)))))) (.mul (.v 5) (.mul (.c (qi 2)) (.add (.add (.mul (.v 0) (.v 12)) (.mul (.v 1) (.v 13))) (.mul (.v 2) (.v 14))))))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero] (.add (.add (.add (.mul (.v 16) (.v 3)) (.mul (.v 15) (.v 19))) (.add (.mul (.v 17) (.v 4)) (.mul (.v 15) (.v 23)))) (.add (.mul (.v 18) (.v 5)) (.mul (.v 15) (.v 27)))) (.add (.add (.add (.mul (.v 3) (.v 16)) (.mul (.v 4) (.v 17))) (.mul (.v 5) (.v 18))) (.mul (.v 15) (.add (.add (.v 19) (.v 23)) (.v 27)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (vf10)),
    (by
      as_aux_lemma =>
        exact (vf7)),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero] (.add (.add (.add (.mul (.v 3) (.v 6)) (.mul (.v 0) (.v 15))) (.add (.mul (.v 4) (.v 9)) (.mul (.v 1) (.v 18)))) (.add (.mul (.v 5) (.v 12)) (.mul (.v 2) (.v 21)))) (.add (.add (.add (.mul (.v 3) (.v 6)) (.mul (.v 4) (.v 9))) (.mul (.v 5) (.v 12))) (.add (.add (.mul (.v 0) (.v 15)) (.mul (.v 1) (.v 18))) (.mul (.v 2) (.v 21)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero] (.add (.add (.add (.mul (.v 3) (.v 7)) (.mul (.v 0) (.v 16))) (.add (.mul (.v 4) (.v 10)) (.mul (.v 1) (.v 19)))) (.add (.mul (.v 5) (.v 13)) (.mul (.v 2) (.v 22)))) (.add (.add (.add (.mul (.v 3) (.v 7)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 13))) (.add (.add (.mul (.v 0) (.v 16)) (.mul (.v 1) (.v 19))) (.mul (.v 2) (.v 22)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero] (.add (.add (.add (.mul (.v 3) (.v 8)) (.mul (.v 0) (.v 17))) (.add (.mul (.v 4) (.v 11)) (.mul (.v 1) (.v 20)))) (.add (.mul (.v 5) (.v 14)) (.mul (.v 2) (.v 23)))) (.add (.add (.add (.mul (.v 3) (.v 8)) (.mul (.v 4) (.v 11))) (.mul (.v 5) (.v 14))) (.add (.add (.mul (.v 0) (.v 17)) (.mul (.v 1) (.v 20))) (.mul (.v 2) (.v 23)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ C _ h1 h2 => Nat.le_trans h1 (Nat.mul_le_mul_left C h2))),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero] (.add (.add (.add (.add (.add (.add (.mul (.v 6) (.v 5)) (.mul (.v 0) (.v 17))) (.add (.mul (.v 7) (.v 8)) (.mul (.v 1) (.v 23)))) (.add (.mul (.v 8) (.v 11)) (.mul (.v 2) (.v 26)))) (.neg (.add (.mul (.v 9) (.v 4)) (.mul (.v 0) (.v 19))))) (.neg (.add (.mul (.v 10) (.v 7)) (.mul (.v 1) (.v 25))))) (.neg (.add (.mul (.v 11) (.v 10)) (.mul (.v 2) (.v 28))))) (.add (.sub (.add (.add (.mul (.v 0) (.add (.v 17) (.neg (.v 19)))) (.mul (.v 1) (.add (.v 23) (.neg (.v 25))))) (.mul (.v 2) (.add (.v 26) (.neg (.v 28))))) (.add (.add (.mul (.add (.v 8) (.neg (.v 10))) (.v 3)) (.mul (.add (.neg (.v 5)) (.v 9)) (.v 6))) (.mul (.add (.v 4) (.neg (.v 6))) (.v 9)))) (.mul (.add (.v 8) (.neg (.v 10))) (.add (.add (.v 3) (.v 7)) (.v 11)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero] (.add (.add (.add (.add (.add (.neg (.add (.mul (.v 3) (.v 5)) (.mul (.v 0) (.v 14)))) (.neg (.add (.mul (.v 4) (.v 8)) (.mul (.v 1) (.v 17))))) (.neg (.add (.mul (.v 5) (.v 11)) (.mul (.v 2) (.v 20))))) (.add (.mul (.v 9) (.v 3)) (.mul (.v 0) (.v 18)))) (.add (.mul (.v 10) (.v 6)) (.mul (.v 1) (.v 24)))) (.add (.mul (.v 11) (.v 9)) (.mul (.v 2) (.v 27)))) (.add (.sub (.add (.add (.mul (.v 0) (.add (.neg (.v 14)) (.v 18))) (.mul (.v 1) (.add (.neg (.v 17)) (.v 24)))) (.mul (.v 2) (.add (.neg (.v 20)) (.v 27)))) (.add (.add (.mul (.add (.v 8) (.neg (.v 10))) (.v 4)) (.mul (.add (.neg (.v 5)) (.v 9)) (.v 7))) (.mul (.add (.v 4) (.neg (.v 6))) (.v 10)))) (.mul (.add (.neg (.v 5)) (.v 9)) (.add (.add (.v 3) (.v 7)) (.v 11)))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero] (.add (.add (.add (.add (.add (.add (.mul (.v 3) (.v 4)) (.mul (.v 0) (.v 13))) (.add (.mul (.v 4) (.v 7)) (.mul (.v 1) (.v 16)))) (.add (.mul (.v 5) (.v 10)) (.mul (.v 2) (.v 19)))) (.neg (.add (.mul (.v 6) (.v 3)) (.mul (.v 0) (.v 15))))) (.neg (.add (.mul (.v 7) (.v 6)) (.mul (.v 1) (.v 21))))) (.neg (.add (.mul (.v 8) (.v 9)) (.mul (.v 2) (.v 24))))) (.add (.sub (.add (.add (.mul (.v 0) (.add (.v 13) (.neg (.v 15)))) (.mul (.v 1) (.add (.v 16) (.neg (.v 21))))) (.mul (.v 2) (.add (.v 19) (.neg (.v 24))))) (.add (.add (.mul (.add (.v 8) (.neg (.v 10))) (.v 5)) (.mul (.add (.neg (.v 5)) (.v 9)) (.v 8))) (.mul (.add (.v 4) (.neg (.v 6))) (.v 11)))) (.mul (.add (.v 4) (.neg (.v 6))) (.add (.add (.v 3) (.v 7)) (.v 11)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun z => ⟨(have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero] (.add (.add (.add (.add (.mul (.v 6) (.v 5)) (.mul (.v 0) (.v 17))) (.add (.mul (.v 7) (.v 8)) (.mul (.v 1) (.v 23)))) (.add (.mul (.v 8) (.v 11)) (.mul (.v 2) (.v 26)))) (.neg (.add (.add (.add (.mul (.v 9) (.v 4)) (.mul (.v 0) (.v 19))) (.add (.mul (.v 10) (.v 7)) (.mul (.v 1) (.v 25)))) (.add (.mul (.v 11) (.v 10)) (.mul (.v 2) (.v 28)))))) (.add (.add (.add (.add (.mul (.v 6) (.v 5)) (.mul (.v 7) (.v 8))) (.mul (.v 8) (.v 11))) (.neg (.add (.add (.mul (.v 9) (.v 4)) (.mul (.v 10) (.v 7))) (.mul (.v 11) (.v 10))))) (.add (.add (.add (.mul (.v 0) (.v 17)) (.mul (.v 1) (.v 23))) (.mul (.v 2) (.v 26))) (.neg (.add (.add (.mul (.v 0) (.v 19)) (.mul (.v 1) (.v 25))) (.mul (.v 2) (.v 28)))))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero] (.add (.neg (.add (.add (.add (.mul (.v 3) (.v 5)) (.mul (.v 0) (.v 14))) (.add (.mul (.v 4) (.v 8)) (.mul (.v 1) (.v 17)))) (.add (.mul (.v 5) (.v 11)) (.mul (.v 2) (.v 20))))) (.add (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 0) (.v 18))) (.add (.mul (.v 10) (.v 6)) (.mul (.v 1) (.v 24)))) (.add (.mul (.v 11) (.v 9)) (.mul (.v 2) (.v 27))))) (.add (.add (.neg (.add (.add (.mul (.v 3) (.v 5)) (.mul (.v 4) (.v 8))) (.mul (.v 5) (.v 11)))) (.add (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 6))) (.mul (.v 11) (.v 9)))) (.add (.neg (.add (.add (.mul (.v 0) (.v 14)) (.mul (.v 1) (.v 17))) (.mul (.v 2) (.v 20)))) (.add (.add (.mul (.v 0) (.v 18)) (.mul (.v 1) (.v 24))) (.mul (.v 2) (.v 27))))) (by decide +kernel)); h), (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero, z.getD 18 Q.zero, z.getD 19 Q.zero, z.getD 20 Q.zero, z.getD 21 Q.zero, z.getD 22 Q.zero, z.getD 23 Q.zero, z.getD 24 Q.zero, z.getD 25 Q.zero, z.getD 26 Q.zero, z.getD 27 Q.zero, z.getD 28 Q.zero, z.getD 29 Q.zero] (.add (.add (.add (.add (.mul (.v 3) (.v 4)) (.mul (.v 0) (.v 13))) (.add (.mul (.v 4) (.v 7)) (.mul (.v 1) (.v 16)))) (.add (.mul (.v 5) (.v 10)) (.mul (.v 2) (.v 19)))) (.neg (.add (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 0) (.v 15))) (.add (.mul (.v 7) (.v 6)) (.mul (.v 1) (.v 21)))) (.add (.mul (.v 8) (.v 9)) (.mul (.v 2) (.v 24)))))) (.add (.add (.add (.add (.mul (.v 3) (.v 4)) (.mul (.v 4) (.v 7))) (.mul (.v 5) (.v 10))) (.neg (.add (.add (.mul (.v 6) (.v 3)) (.mul (.v 7) (.v 6))) (.mul (.v 8) (.v 9))))) (.add (.add (.add (.mul (.v 0) (.v 13)) (.mul (.v 1) (.v 16))) (.mul (.v 2) (.v 19))) (.neg (.add (.add (.mul (.v 0) (.v 15)) (.mul (.v 1) (.v 21))) (.mul (.v 2) (.v 24)))))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (vf87)),
    (by
      as_aux_lemma =>
        exact (fun Cu y C s nu g => (have h := (pqQ [Cu, y, C, s, nu, g] (.mul (.c (qi 2)) (.sub (.add (.mul (.v 0) (.v 1)) (.mul (.v 2) (.v 3))) (.mul (.v 4) (.v 5)))) (.sub (.add (.mul (.mul (.c (qi 2)) (.v 0)) (.v 1)) (.mul (.mul (.c (qi 2)) (.v 2)) (.v 3))) (.mul (.mul (.c (qi 2)) (.v 4)) (.v 5))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun s => (have h := (pqQ [s] (.sub (.add (.c (Q.one)) (.mul (.v 0) (.v 0))) (.mul (.c (qi 2)) (.v 0))) (.mul (.sub (.c (Q.one)) (.v 0)) (.sub (.c (Q.one)) (.v 0))) (by decide +kernel)); h), fun s y0 b ai a E => (have h := (pqQ [s, y0, b, ai, a, E] (.mul (.add (.v 1) (.mul (.v 2) (.v 3))) (.mul (.v 4) (.v 5))) (.add (.mul (.v 4) (.sub (.mul (.add (.v 1) (.mul (.v 2) (.v 3))) (.v 5)) (.mul (.v 2) (.v 3)))) (.mul (.v 2) (.mul (.v 4) (.v 3)))) (by decide +kernel)); h), fun K1 K2 => (have h := (pqQ [K1, K2] (.mul (.mul (.c (Q.inv 1)) (.v 1)) (.add (.mul (.c (qi 2)) (.v 0)) (.v 1))) (.mul (.v 1) (.add (.v 0) (.mul (.c (Q.inv 1)) (.v 1)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun g0 g1 g2 g3 g4 g5 g6 g7 g8 => (have h := (pqQ [g0, g1, g2, g3, g4, g5, g6, g7, g8] (.sub (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))) (.mul (.v 7) (.v 7))) (.mul (.v 8) (.v 8))) (.add (.add (.mul (.sub (.v 5) (.v 7)) (.sub (.v 5) (.v 7))) (.mul (.sub (.v 6) (.v 2)) (.sub (.v 6) (.v 2)))) (.mul (.sub (.v 1) (.v 3)) (.sub (.v 1) (.v 3))))) (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 3))) (.mul (.v 2) (.v 6))) (.mul (.v 3) (.v 1))) (.mul (.v 4) (.v 4))) (.mul (.v 5) (.v 7))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 5))) (.mul (.v 8) (.v 8))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun X => (have h := (pqQ [X] (.add (.mul (.c (qi 5)) (.c (Q.zero))) (.v 0)) (.v 0) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vf62)),
    (by
      as_aux_lemma =>
        exact (vc17)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun d1 d2 d3 q qi => (have h := (pqQ [d1, d2, d3, q, qi] (.mul (.c (Q.one)) (.v 0)) (.v 0) (by decide +kernel)); h), fun d1 d2 d3 q qi => (have h := (pqQ [d1, d2, d3, q, qi] (.mul (.v 3) (.mul (.v 1) (.v 4))) (.mul (.v 1) (.mul (.v 3) (.v 4))) (by decide +kernel)); h), rfl, by decide, by decide⟩)),
    (by
      as_aux_lemma =>
        exact (fun p => (have h := (pqQ [p] (.add (.sub (.mul (.v 0) (.sub (.mul (.c (Q.one)) (.c (Q.one))) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.c (Q.one))) (.mul (.c (Q.zero)) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.one)) (.c (Q.zero)))))) (.v 0) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun a t E Sn Cs u => (have h := (pqQ [a, t, E, Sn, Cs, u] (.mul (.add (.mul (.neg (.mul (.v 0) (.v 2))) (.sub (.mul (.v 1) (.v 3)) (.mul (.v 0) (.v 4)))) (.mul (.v 2) (.add (.mul (.mul (.v 1) (.v 1)) (.v 4)) (.mul (.mul (.v 0) (.v 1)) (.v 3))))) (.v 5)) (.mul (.mul (.v 2) (.v 4)) (.mul (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.v 5))) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 => (have h := (pqQ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] (.sub (.mul (.add (.add (.sub (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.sub (.mul (.v 2) (.v 8)) (.mul (.v 3) (.v 9)))) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 5) (.v 11)))) (.add (.add (.sub (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.sub (.mul (.v 2) (.v 8)) (.mul (.v 3) (.v 9)))) (.sub (.mul (.v 4) (.v 10)) (.mul (.v 5) (.v 11))))) (.mul (.add (.add (.add (.mul (.v 0) (.v 7)) (.mul (.v 1) (.v 6))) (.add (.mul (.v 2) (.v 9)) (.mul (.v 3) (.v 8)))) (.add (.mul (.v 4) (.v 11)) (.mul (.v 5) (.v 10)))) (.neg (.add (.add (.add (.mul (.v 0) (.v 7)) (.mul (.v 1) (.v 6))) (.add (.mul (.v 2) (.v 9)) (.mul (.v 3) (.v 8)))) (.add (.mul (.v 4) (.v 11)) (.mul (.v 5) (.v 10))))))) (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.mul (.sub (.mul (.v 0) (.v 0)) (.mul (.v 1) (.neg (.v 1)))) (.sub (.mul (.v 6) (.v 6)) (.mul (.v 7) (.neg (.v 7))))) (.mul (.add (.mul (.v 0) (.neg (.v 1))) (.mul (.v 1) (.v 0))) (.add (.mul (.v 6) (.neg (.v 7))) (.mul (.v 7) (.v 6))))) (.sub (.mul (.sub (.mul (.v 0) (.v 2)) (.mul (.v 1) (.neg (.v 3)))) (.sub (.mul (.v 6) (.v 8)) (.mul (.v 7) (.neg (.v 9))))) (.mul (.add (.mul (.v 0) (.neg (.v 3))) (.mul (.v 1) (.v 2))) (.add (.mul (.v 6) (.neg (.v 9))) (.mul (.v 7) (.v 8)))))) (.sub (.mul (.sub (.mul (.v 0) (.v 4)) (.mul (.v 1) (.neg (.v 5)))) (.sub (.mul (.v 6) (.v 10)) (.mul (.v 7) (.neg (.v 11))))) (.mul (.add (.mul (.v 0) (.neg (.v 5))) (.mul (.v 1) (.v 4))) (.add (.mul (.v 6) (.neg (.v 11))) (.mul (.v 7) (.v 10)))))) (.sub (.mul (.sub (.mul (.v 2) (.v 0)) (.mul (.v 3) (.neg (.v 1)))) (.sub (.mul (.v 8) (.v 6)) (.mul (.v 9) (.neg (.v 7))))) (.mul (.add (.mul (.v 2) (.neg (.v 1))) (.mul (.v 3) (.v 0))) (.add (.mul (.v 8) (.neg (.v 7))) (.mul (.v 9) (.v 6)))))) (.sub (.mul (.sub (.mul (.v 2) (.v 2)) (.mul (.v 3) (.neg (.v 3)))) (.sub (.mul (.v 8) (.v 8)) (.mul (.v 9) (.neg (.v 9))))) (.mul (.add (.mul (.v 2) (.neg (.v 3))) (.mul (.v 3) (.v 2))) (.add (.mul (.v 8) (.neg (.v 9))) (.mul (.v 9) (.v 8)))))) (.sub (.mul (.sub (.mul (.v 2) (.v 4)) (.mul (.v 3) (.neg (.v 5)))) (.sub (.mul (.v 8) (.v 10)) (.mul (.v 9) (.neg (.v 11))))) (.mul (.add (.mul (.v 2) (.neg (.v 5))) (.mul (.v 3) (.v 4))) (.add (.mul (.v 8) (.neg (.v 11))) (.mul (.v 9) (.v 10)))))) (.sub (.mul (.sub (.mul (.v 4) (.v 0)) (.mul (.v 5) (.neg (.v 1)))) (.sub (.mul (.v 10) (.v 6)) (.mul (.v 11) (.neg (.v 7))))) (.mul (.add (.mul (.v 4) (.neg (.v 1))) (.mul (.v 5) (.v 0))) (.add (.mul (.v 10) (.neg (.v 7))) (.mul (.v 11) (.v 6)))))) (.sub (.mul (.sub (.mul (.v 4) (.v 2)) (.mul (.v 5) (.neg (.v 3)))) (.sub (.mul (.v 10) (.v 8)) (.mul (.v 11) (.neg (.v 9))))) (.mul (.add (.mul (.v 4) (.neg (.v 3))) (.mul (.v 5) (.v 2))) (.add (.mul (.v 10) (.neg (.v 9))) (.mul (.v 11) (.v 8)))))) (.sub (.mul (.sub (.mul (.v 4) (.v 4)) (.mul (.v 5) (.neg (.v 5)))) (.sub (.mul (.v 10) (.v 10)) (.mul (.v 11) (.neg (.v 11))))) (.mul (.add (.mul (.v 4) (.neg (.v 5))) (.mul (.v 5) (.v 4))) (.add (.mul (.v 10) (.neg (.v 11))) (.mul (.v 11) (.v 10)))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, vf4⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun a b s => (have h := (pqQ [a, b, s] (.sub (.sub (.v 0) (.v 2)) (.sub (.v 1) (.v 2))) (.sub (.v 0) (.v 1)) (by decide +kernel)); h), fun y s t => (have h := (pqQ [y, s, t] (.sub (.sub (.v 0) (.v 1)) (.v 2)) (.sub (.v 0) (.add (.v 1) (.v 2))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun K => (have h := (pqQ [K] (.add (.sub (.c (Q.one)) (.mul (.c (qi 2)) (.v 0))) (.c (Q.one))) (.mul (.c (qi 2)) (.sub (.c (Q.one)) (.v 0))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun x y z w e h hy hw => Nat.lt_of_le_of_lt h (Eq.mp (congrArg (fun t => y + z + w < t) (Nat.add_right_comm e z e)) (Nat.add_lt_add (Nat.add_lt_add_right hy z) hw)))),
    (by
      as_aux_lemma =>
        exact (fun e ei => (have h := (pqQ [e, ei] (.mul (.v 1) (.v 0)) (.mul (.v 0) (.v 1)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun f fp g gp fi gi => (have h := (pqQ [f, fp, g, gp, fi, gi] (.mul (.add (.mul (.v 1) (.v 2)) (.mul (.v 0) (.v 3))) (.mul (.v 4) (.v 5))) (.add (.mul (.mul (.v 1) (.v 4)) (.mul (.v 2) (.v 5))) (.mul (.mul (.v 3) (.v 5)) (.mul (.v 0) (.v 4)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun r => (have h := (pqQ [r] (.sub (.mul (.c (Q.zero)) (.add (.c (Q.inv 1)) (.neg (.c (Q.inv 1))))) (.mul (.neg (.c (Q.one))) (.v 0))) (.v 0) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun u => (have h := (pqQ [u] (.add (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.neg (.c (Q.one))) (.sub (.sub (.c (Q.one)) (.v 0)) (.c (Q.inv 1))))) (.add (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.one)) (.sub (.v 0) (.c (Q.inv 1))))) (by decide +kernel)); h), by decide⟩)),
    (by
      as_aux_lemma =>
        exact (fun s k => (have h := (pqQ [s, k] (.neg (.mul (.c (Q.inv 1)) (.mul (.v 1) (.v 0)))) (.mul (.neg (.mul (.c (Q.inv 1)) (.v 1))) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun r => (have h := (pqQ [r] (.sub (.mul (.c (Q.inv 1)) (.neg (.c (Q.inv 1)))) (.mul (.v 0) (.v 0))) (.sub (.neg (.mul (.v 0) (.v 0))) (.c (qf 1 4))) (by decide +kernel)); h), fun r => (have h := (pqQ [r] (.add (.mul (.c (Q.inv 1)) (.v 0)) (.mul (.v 0) (.neg (.c (Q.inv 1))))) (.c (Q.zero)) (by decide +kernel)); h), fun r => (have h := (pqQ [r] (.add (.v 0) (.v 0)) (.mul (.c (qi 2)) (.v 0)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun Lp g0 => (have h := (pqQ [Lp, g0] (.mul (.mul (.c (qi 2)) (.neg (.mul (.c (Q.inv 1)) (.v 0)))) (.v 1)) (.neg (.mul (.v 1) (.v 0))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun s => (have h := (pqQ [s] (.sub (.mul (.sub (.v 0) (.c (Q.one))) (.c (Q.inv 1))) (.c (Q.inv 1))) (.sub (.mul (.c (Q.inv 1)) (.v 0)) (.c (Q.one))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨by decide +kernel, fun s => Int.natAbs_neg s⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun b t => (have h := (pqQ [b, t] (.sub (.mul (.c (Q.zero)) (.sub (.v 0) (.c (Q.inv 1)))) (.mul (.neg (.c (Q.one))) (.v 1))) (.v 1) (by decide +kernel)); h), fun b t => (have h := (pqQ [b, t] (.add (.mul (.c (Q.zero)) (.v 1)) (.mul (.neg (.c (Q.one))) (.sub (.v 0) (.c (Q.inv 1))))) (.neg (.sub (.v 0) (.c (Q.inv 1)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun Lp b => (have h := (pqQ [Lp, b] (.neg (.mul (.v 0) (.neg (.sub (.v 1) (.c (Q.inv 1)))))) (.mul (.sub (.v 1) (.c (Q.inv 1))) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun e0 n _ he h => Nat.le_trans (Eq.mp (congrArg (fun z => z ≤ e0 * (n - 1)) (Nat.one_mul (n - 1))) (Nat.mul_le_mul_right (n - 1) he)) h)),
    (by
      as_aux_lemma =>
        exact (fun r t => (have h := (pqQ [r, t] (.sub (.add (.add (.v 0) (.v 1)) (.c (Q.zero))) (.v 1)) (.v 0) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun a => (have h := (pqQ [a] (.add (.v 0) (.c (Q.zero))) (.v 0) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun l1 l2 l3 => (have h := (pqQ [l1, l2, l3] (.sub (.mul (.c (qi 3)) (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2)))) (.mul (.add (.add (.v 0) (.v 1)) (.v 2)) (.add (.add (.v 0) (.v 1)) (.v 2)))) (.add (.add (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1))) (.mul (.sub (.v 1) (.v 2)) (.sub (.v 1) (.v 2)))) (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun g0 g1 g2 g3 x0 x1 x2 x3 h => (have h := (pqQ [g0, g1, g2, g3, x0, x1, x2, x3, h] (.sub (.mul (.add (.v 0) (.mul (.v 8) (.v 4))) (.add (.v 3) (.mul (.v 8) (.v 7)))) (.mul (.add (.v 1) (.mul (.v 8) (.v 5))) (.add (.v 2) (.mul (.v 8) (.v 6))))) (.add (.add (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (.mul (.v 8) (.add (.sub (.sub (.mul (.v 3) (.v 4)) (.mul (.v 1) (.v 6))) (.mul (.v 2) (.v 5))) (.mul (.v 0) (.v 7))))) (.mul (.mul (.v 8) (.v 8)) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun mm mn u => (have h := (pqQ [mm, mn, u] (.mul (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.v 2)) (.mul (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun c S r => (have h := (pqQ [c, S, r] (.sub (.mul (.v 0) (.add (.v 1) (.v 2))) (.mul (.v 0) (.v 1))) (.mul (.v 0) (.v 2)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun a j d => (have h := (pqQ [a, j, d] (.neg (.add (.v 0) (.mul (.v 1) (.v 2)))) (.add (.neg (.v 0)) (.mul (.v 1) (.neg (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun F hF L K B h1 h2 => match Nat.lt_or_ge L K with
            | Or.inl h => h
            | Or.inr hge => match Nat.eq_or_lt_of_le hge with
              | Or.inl he => absurd (Eq.mp (congrArg (fun z => F z ≤ B) he.symm) h1) (Nat.not_le_of_gt h2)
              | Or.inr hl => absurd (Nat.le_trans (Nat.le_of_lt (hF K L hl)) h1) (Nat.not_le_of_gt h2))),
    (by
      as_aux_lemma =>
        exact (fun c N Ni t ti => (have h := (pqQ [c, N, Ni, t, ti] (.mul (.v 3) (.mul (.v 0) (.mul (.v 2) (.v 4)))) (.add (.mul (.v 0) (.v 2)) (.mul (.sub (.mul (.v 3) (.v 4)) (.c (Q.one))) (.mul (.v 0) (.v 2)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun L b => (have h := (pqQ [L, b] (.mul (.neg (.mul (.c (qi 2)) (.v 0))) (.mul (.c (Q.zero)) (.v 1))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (fun b ri ri4 => (have h := (pqQ [b, ri, ri4] (.mul (.neg (.mul (.c (qi 4)) (.mul (.v 0) (.v 2)))) (.v 1)) (.mul (.neg (.c (qi 4))) (.mul (.mul (.v 0) (.v 2)) (.v 1))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vd69)),
    (by
      as_aux_lemma =>
        exact (ve4)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (ve35)),
    (by
      as_aux_lemma =>
        exact (⟨vd51, ve10⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (vd69)),
    (by
      as_aux_lemma =>
        exact (⟨ve4, vf139⟩)),
    (by
      as_aux_lemma =>
        exact (ve49)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (va28)),
    (by
      as_aux_lemma =>
        exact (ve7)),
    (by
      as_aux_lemma =>
        exact (vf143)),
    (by
      as_aux_lemma =>
        exact (vf144)),
    (by
      as_aux_lemma =>
        exact (fun _ _ h1 h2 i hi => (h1 i).1 (h2 i hi))),
    (by
      as_aux_lemma =>
        exact (fun X => (have h := (pqQ [X] (.add (.add (.add (.add (.v 0) (.v 0)) (.v 0)) (.v 0)) (.v 0)) (.mul (.c (qi 5)) (.v 0)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vb38)),
    (by
      as_aux_lemma =>
        exact (⟨vf148, ve49⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun _ _ _ _ _ _ _ _ h => h, rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨vb1, va22⟩)),
    (by
      as_aux_lemma =>
        exact (vb4)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (va22)),
    (by
      as_aux_lemma =>
        exact (⟨fun p0 p1 p2 k00 k01 k02 k10 k11 k12 k20 k21 k22 => (have h := (pqQ [p0, p1, p2, k00, k01, k02, k10, k11, k12, k20, k21, k22] (.add (.add (.add (.add (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 6))) (.mul (.v 2) (.v 9))) (.add (.add (.mul (.v 0) (.v 4)) (.mul (.v 1) (.v 7))) (.mul (.v 2) (.v 10)))) (.add (.add (.mul (.v 0) (.v 5)) (.mul (.v 1) (.v 8))) (.mul (.v 2) (.v 11)))) (.add (.add (.mul (.v 0) (.add (.add (.v 3) (.v 4)) (.v 5))) (.mul (.v 1) (.add (.add (.v 6) (.v 7)) (.v 8)))) (.mul (.v 2) (.add (.add (.v 9) (.v 10)) (.v 11)))) (by decide +kernel)); h), by decide +kernel⟩)),
    (by
      as_aux_lemma =>
        exact (vf75)),
    (by
      as_aux_lemma =>
        exact (⟨va20, va21, vb6⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun _ ⟨h, hn⟩ => hn h, rfl⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (va20)),
    (by
      as_aux_lemma =>
        exact (fun F R P Q h1 h2 φ => vb6 F R (fun x => x = P) (fun x => x = Q) (fun u hu => hu ▸ h1) (fun e he => he ▸ h2) φ)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun t s => (have h := (pqQ [t, s] (.sub (.mul (.add (.c (Q.one)) (.mul (.v 0) (.v 0))) (.add (.c (Q.one)) (.mul (.v 1) (.v 1)))) (.add (.mul (.sub (.c (Q.one)) (.mul (.v 0) (.v 0))) (.sub (.c (Q.one)) (.mul (.v 1) (.v 1)))) (.mul (.c (qi 4)) (.mul (.v 0) (.v 1))))) (.mul (.c (qi 2)) (.mul (.sub (.v 0) (.v 1)) (.sub (.v 0) (.v 1)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (vc9)),
    (by
      as_aux_lemma =>
        exact (⟨ve48, ve41⟩)),
    (by
      as_aux_lemma =>
        exact (fun z => (have h := (pqQ [z.getD 0 Q.zero, z.getD 1 Q.zero, z.getD 2 Q.zero, z.getD 3 Q.zero, z.getD 4 Q.zero, z.getD 5 Q.zero, z.getD 6 Q.zero, z.getD 7 Q.zero, z.getD 8 Q.zero, z.getD 9 Q.zero, z.getD 10 Q.zero, z.getD 11 Q.zero, z.getD 12 Q.zero, z.getD 13 Q.zero, z.getD 14 Q.zero, z.getD 15 Q.zero, z.getD 16 Q.zero, z.getD 17 Q.zero] (.add (.sub (.mul (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 12))) (.mul (.v 2) (.v 15))) (.sub (.mul (.add (.add (.mul (.v 3) (.v 10)) (.mul (.v 4) (.v 13))) (.mul (.v 5) (.v 16))) (.add (.add (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 14))) (.mul (.v 8) (.v 17)))) (.mul (.add (.add (.mul (.v 3) (.v 11)) (.mul (.v 4) (.v 14))) (.mul (.v 5) (.v 17))) (.add (.add (.mul (.v 6) (.v 10)) (.mul (.v 7) (.v 13))) (.mul (.v 8) (.v 16)))))) (.mul (.add (.add (.mul (.v 0) (.v 10)) (.mul (.v 1) (.v 13))) (.mul (.v 2) (.v 16))) (.sub (.mul (.add (.add (.mul (.v 3) (.v 9)) (.mul (.v 4) (.v 12))) (.mul (.v 5) (.v 15))) (.add (.add (.mul (.v 6) (.v 11)) (.mul (.v 7) (.v 14))) (.mul (.v 8) (.v 17)))) (.mul (.add (.add (.mul (.v 3) (.v 11)) (.mul (.v 4) (.v 14))) (.mul (.v 5) (.v 17))) (.add (.add (.mul (.v 6) (.v 9)) (.mul (.v 7) (.v 12))) (.mul (.v 8) (.v 15))))))) (.mul (.add (.add (.mul (.v 0) (.v 11)) (.mul (.v 1) (.v 14))) (.mul (.v 2) (.v 17))) (.sub (.mul (.add (.add (.mul (.v 3) (.v 9)) (.mul (.v 4) (.v 12))) (.mul (.v 5) (.v 15))) (.add (.add (.mul (.v 6) (.v 10)) (.mul (.v 7) (.v 13))) (.mul (.v 8) (.v 16)))) (.mul (.add (.add (.mul (.v 3) (.v 10)) (.mul (.v 4) (.v 13))) (.mul (.v 5) (.v 16))) (.add (.add (.mul (.v 6) (.v 9)) (.mul (.v 7) (.v 12))) (.mul (.v 8) (.v 15))))))) (.mul (.add (.sub (.mul (.v 0) (.sub (.mul (.v 4) (.v 8)) (.mul (.v 5) (.v 7)))) (.mul (.v 1) (.sub (.mul (.v 3) (.v 8)) (.mul (.v 5) (.v 6))))) (.mul (.v 2) (.sub (.mul (.v 3) (.v 7)) (.mul (.v 4) (.v 6))))) (.add (.sub (.mul (.v 9) (.sub (.mul (.v 13) (.v 17)) (.mul (.v 14) (.v 16)))) (.mul (.v 10) (.sub (.mul (.v 12) (.v 17)) (.mul (.v 14) (.v 15))))) (.mul (.v 11) (.sub (.mul (.v 12) (.v 16)) (.mul (.v 13) (.v 15)))))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨rfl, vd41⟩)),
    (by
      as_aux_lemma =>
        exact (fun g0 g1 g2 f0 f1 f2 u0 u1 w0 w1 => (have h := (pqQ [g0, g1, g2, f0, f1, f2, u0, u1, w0, w1] (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.v 0) (.mul (.v 6) (.c (Q.zero)))) (.mul (.v 1) (.mul (.v 6) (.c (Q.zero))))) (.mul (.c (Q.zero)) (.mul (.v 6) (.v 8)))) (.mul (.c (Q.zero)) (.mul (.v 6) (.v 9)))) (.mul (.v 1) (.mul (.v 7) (.c (Q.zero))))) (.mul (.v 2) (.mul (.v 7) (.c (Q.zero))))) (.mul (.c (Q.zero)) (.mul (.v 7) (.v 8)))) (.mul (.c (Q.zero)) (.mul (.v 7) (.v 9)))) (.mul (.c (Q.zero)) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.c (Q.zero)) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.v 3) (.mul (.c (Q.zero)) (.v 8)))) (.mul (.v 4) (.mul (.c (Q.zero)) (.v 9)))) (.mul (.c (Q.zero)) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.c (Q.zero)) (.mul (.c (Q.zero)) (.c (Q.zero))))) (.mul (.v 4) (.mul (.c (Q.zero)) (.v 8)))) (.mul (.v 5) (.mul (.c (Q.zero)) (.v 9)))) (.c (Q.zero)) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (⟨fun a0 a1 a2 a3 a4 a5 a6 a7 => (have h := (pqQ [a0, a1, a2, a3, a4, a5, a6, a7] (.mul (.c (qf 1 4)) (.add (.add (.add (.mul (.c (Q.one)) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.c (Q.one)) (.v 4)) (.mul (.c (Q.zero)) (.v 5)))) (.add (.v 0) (.sub (.mul (.c (Q.one)) (.v 4)) (.mul (.c (Q.zero)) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.c (Q.one)) (.v 5)) (.mul (.c (Q.zero)) (.v 4))))) (.add (.v 1) (.add (.mul (.c (Q.one)) (.v 5)) (.mul (.c (Q.zero)) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.c (Q.one)) (.v 6)) (.mul (.c (Q.zero)) (.v 7)))) (.add (.v 2) (.sub (.mul (.c (Q.one)) (.v 6)) (.mul (.c (Q.zero)) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.c (Q.one)) (.v 7)) (.mul (.c (Q.zero)) (.v 6))))) (.add (.v 3) (.add (.mul (.c (Q.one)) (.v 7)) (.mul (.c (Q.zero)) (.v 6)))))))) (.mul (.c (Q.zero)) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.c (Q.one)) (.v 5)))) (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.c (Q.one)) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.c (Q.one)) (.v 4))))) (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.c (Q.one)) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.c (Q.one)) (.v 7)))) (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.c (Q.one)) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.c (Q.one)) (.v 6))))) (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.c (Q.one)) (.v 6))))))))) (.mul (.neg (.c (Q.one))) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.neg (.c (Q.one))) (.v 4)) (.mul (.c (Q.zero)) (.v 5)))) (.add (.v 0) (.sub (.mul (.neg (.c (Q.one))) (.v 4)) (.mul (.c (Q.zero)) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.neg (.c (Q.one))) (.v 5)) (.mul (.c (Q.zero)) (.v 4))))) (.add (.v 1) (.add (.mul (.neg (.c (Q.one))) (.v 5)) (.mul (.c (Q.zero)) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.neg (.c (Q.one))) (.v 6)) (.mul (.c (Q.zero)) (.v 7)))) (.add (.v 2) (.sub (.mul (.neg (.c (Q.one))) (.v 6)) (.mul (.c (Q.zero)) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.neg (.c (Q.one))) (.v 7)) (.mul (.c (Q.zero)) (.v 6))))) (.add (.v 3) (.add (.mul (.neg (.c (Q.one))) (.v 7)) (.mul (.c (Q.zero)) (.v 6))))))))) (.mul (.c (Q.zero)) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.neg (.c (Q.one))) (.v 5)))) (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.neg (.c (Q.one))) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.neg (.c (Q.one))) (.v 4))))) (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.neg (.c (Q.one))) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.neg (.c (Q.one))) (.v 7)))) (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.neg (.c (Q.one))) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.neg (.c (Q.one))) (.v 6))))) (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.neg (.c (Q.one))) (.v 6)))))))))) (.add (.sub (.mul (.v 0) (.v 4)) (.mul (.neg (.v 1)) (.v 5))) (.sub (.mul (.v 2) (.v 6)) (.mul (.neg (.v 3)) (.v 7)))) (by decide +kernel)); h), fun a0 a1 a2 a3 a4 a5 a6 a7 => (have h := (pqQ [a0, a1, a2, a3, a4, a5, a6, a7] (.mul (.c (qf 1 4)) (.add (.add (.add (.mul (.neg (.c (Q.zero))) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.c (Q.one)) (.v 4)) (.mul (.c (Q.zero)) (.v 5)))) (.add (.v 0) (.sub (.mul (.c (Q.one)) (.v 4)) (.mul (.c (Q.zero)) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.c (Q.one)) (.v 5)) (.mul (.c (Q.zero)) (.v 4))))) (.add (.v 1) (.add (.mul (.c (Q.one)) (.v 5)) (.mul (.c (Q.zero)) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.c (Q.one)) (.v 6)) (.mul (.c (Q.zero)) (.v 7)))) (.add (.v 2) (.sub (.mul (.c (Q.one)) (.v 6)) (.mul (.c (Q.zero)) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.c (Q.one)) (.v 7)) (.mul (.c (Q.zero)) (.v 6))))) (.add (.v 3) (.add (.mul (.c (Q.one)) (.v 7)) (.mul (.c (Q.zero)) (.v 6)))))))) (.mul (.neg (.c (Q.one))) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.c (Q.one)) (.v 5)))) (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.c (Q.one)) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.c (Q.one)) (.v 4))))) (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.c (Q.one)) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.c (Q.one)) (.v 7)))) (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.c (Q.one)) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.c (Q.one)) (.v 6))))) (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.c (Q.one)) (.v 6))))))))) (.mul (.neg (.c (Q.zero))) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.neg (.c (Q.one))) (.v 4)) (.mul (.c (Q.zero)) (.v 5)))) (.add (.v 0) (.sub (.mul (.neg (.c (Q.one))) (.v 4)) (.mul (.c (Q.zero)) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.neg (.c (Q.one))) (.v 5)) (.mul (.c (Q.zero)) (.v 4))))) (.add (.v 1) (.add (.mul (.neg (.c (Q.one))) (.v 5)) (.mul (.c (Q.zero)) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.neg (.c (Q.one))) (.v 6)) (.mul (.c (Q.zero)) (.v 7)))) (.add (.v 2) (.sub (.mul (.neg (.c (Q.one))) (.v 6)) (.mul (.c (Q.zero)) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.neg (.c (Q.one))) (.v 7)) (.mul (.c (Q.zero)) (.v 6))))) (.add (.v 3) (.add (.mul (.neg (.c (Q.one))) (.v 7)) (.mul (.c (Q.zero)) (.v 6))))))))) (.mul (.neg (.neg (.c (Q.one)))) (.add (.sub (.mul (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.neg (.c (Q.one))) (.v 5)))) (.add (.v 0) (.sub (.mul (.c (Q.zero)) (.v 4)) (.mul (.neg (.c (Q.one))) (.v 5))))) (.mul (.neg (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.neg (.c (Q.one))) (.v 4))))) (.add (.v 1) (.add (.mul (.c (Q.zero)) (.v 5)) (.mul (.neg (.c (Q.one))) (.v 4)))))) (.sub (.mul (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.neg (.c (Q.one))) (.v 7)))) (.add (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.neg (.c (Q.one))) (.v 7))))) (.mul (.neg (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.neg (.c (Q.one))) (.v 6))))) (.add (.v 3) (.add (.mul (.c (Q.zero)) (.v 7)) (.mul (.neg (.c (Q.one))) (.v 6)))))))))) (.add (.add (.mul (.v 0) (.v 5)) (.mul (.neg (.v 1)) (.v 4))) (.add (.mul (.v 2) (.v 7)) (.mul (.neg (.v 3)) (.v 6)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun d00 d01 d02 d11 d12 d22 b0 b1 b2 g0 g1 g2 l c => (have h := (pqQ [d00, d01, d02, d11, d12, d22, b0, b1, b2, g0, g1, g2, l, c] (.add (.mul (.v 13) (.add (.add (.sub (.mul (.v 6) (.add (.add (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.mul (.v 2) (.v 8)))) (.mul (.neg (.mul (.v 12) (.v 9))) (.add (.add (.mul (.v 0) (.neg (.mul (.v 12) (.v 9)))) (.mul (.v 1) (.neg (.mul (.v 12) (.v 10))))) (.mul (.v 2) (.neg (.mul (.v 12) (.v 11))))))) (.sub (.mul (.v 7) (.add (.add (.mul (.v 1) (.v 6)) (.mul (.v 3) (.v 7))) (.mul (.v 4) (.v 8)))) (.mul (.neg (.mul (.v 12) (.v 10))) (.add (.add (.mul (.v 1) (.neg (.mul (.v 12) (.v 9)))) (.mul (.v 3) (.neg (.mul (.v 12) (.v 10))))) (.mul (.v 4) (.neg (.mul (.v 12) (.v 11)))))))) (.sub (.mul (.v 8) (.add (.add (.mul (.v 2) (.v 6)) (.mul (.v 4) (.v 7))) (.mul (.v 5) (.v 8)))) (.mul (.neg (.mul (.v 12) (.v 11))) (.add (.add (.mul (.v 2) (.neg (.mul (.v 12) (.v 9)))) (.mul (.v 4) (.neg (.mul (.v 12) (.v 10))))) (.mul (.v 5) (.neg (.mul (.v 12) (.v 11))))))))) (.sub (.mul (.c (Q.zero)) (.add (.add (.sub (.mul (.v 6) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11))))) (.mul (.neg (.mul (.v 12) (.v 9))) (.c (Q.zero)))) (.sub (.mul (.v 7) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 1) (.v 9)) (.mul (.v 3) (.v 10))) (.mul (.v 4) (.v 11))))) (.mul (.neg (.mul (.v 12) (.v 10))) (.c (Q.zero))))) (.sub (.mul (.v 8) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 2) (.v 9)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 11))))) (.mul (.neg (.mul (.v 12) (.v 11))) (.c (Q.zero)))))) (.mul (.v 12) (.add (.add (.add (.mul (.v 6) (.c (Q.zero))) (.mul (.neg (.mul (.v 12) (.v 9))) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11)))))) (.add (.mul (.v 7) (.c (Q.zero))) (.mul (.neg (.mul (.v 12) (.v 10))) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 1) (.v 9)) (.mul (.v 3) (.v 10))) (.mul (.v 4) (.v 11))))))) (.add (.mul (.v 8) (.c (Q.zero))) (.mul (.neg (.mul (.v 12) (.v 11))) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 2) (.v 9)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 11)))))))))) (.add (.mul (.v 13) (.add (.add (.mul (.v 6) (.add (.add (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.mul (.v 2) (.v 8)))) (.mul (.v 7) (.add (.add (.mul (.v 1) (.v 6)) (.mul (.v 3) (.v 7))) (.mul (.v 4) (.v 8))))) (.mul (.v 8) (.add (.add (.mul (.v 2) (.v 6)) (.mul (.v 4) (.v 7))) (.mul (.v 5) (.v 8)))))) (.mul (.mul (.v 13) (.mul (.v 12) (.v 12))) (.add (.add (.mul (.v 9) (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11)))) (.mul (.v 10) (.add (.add (.mul (.v 1) (.v 9)) (.mul (.v 3) (.v 10))) (.mul (.v 4) (.v 11))))) (.mul (.v 11) (.add (.add (.mul (.v 2) (.v 9)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 11))))))) (by decide +kernel)); h), fun d00 d01 d02 d11 d12 d22 b0 b1 b2 g0 g1 g2 l c => (have h := (pqQ [d00, d01, d02, d11, d12, d22, b0, b1, b2, g0, g1, g2, l, c] (.add (.mul (.v 13) (.add (.add (.add (.mul (.v 6) (.add (.add (.mul (.v 0) (.neg (.mul (.v 12) (.v 9)))) (.mul (.v 1) (.neg (.mul (.v 12) (.v 10))))) (.mul (.v 2) (.neg (.mul (.v 12) (.v 11)))))) (.mul (.neg (.mul (.v 12) (.v 9))) (.add (.add (.mul (.v 0) (.v 6)) (.mul (.v 1) (.v 7))) (.mul (.v 2) (.v 8))))) (.add (.mul (.v 7) (.add (.add (.mul (.v 1) (.neg (.mul (.v 12) (.v 9)))) (.mul (.v 3) (.neg (.mul (.v 12) (.v 10))))) (.mul (.v 4) (.neg (.mul (.v 12) (.v 11)))))) (.mul (.neg (.mul (.v 12) (.v 10))) (.add (.add (.mul (.v 1) (.v 6)) (.mul (.v 3) (.v 7))) (.mul (.v 4) (.v 8)))))) (.add (.mul (.v 8) (.add (.add (.mul (.v 2) (.neg (.mul (.v 12) (.v 9)))) (.mul (.v 4) (.neg (.mul (.v 12) (.v 10))))) (.mul (.v 5) (.neg (.mul (.v 12) (.v 11)))))) (.mul (.neg (.mul (.v 12) (.v 11))) (.add (.add (.mul (.v 2) (.v 6)) (.mul (.v 4) (.v 7))) (.mul (.v 5) (.v 8))))))) (.add (.mul (.c (Q.zero)) (.add (.add (.add (.mul (.v 6) (.c (Q.zero))) (.mul (.neg (.mul (.v 12) (.v 9))) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11)))))) (.add (.mul (.v 7) (.c (Q.zero))) (.mul (.neg (.mul (.v 12) (.v 10))) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 1) (.v 9)) (.mul (.v 3) (.v 10))) (.mul (.v 4) (.v 11))))))) (.add (.mul (.v 8) (.c (Q.zero))) (.mul (.neg (.mul (.v 12) (.v 11))) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 2) (.v 9)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 11)))))))) (.mul (.v 12) (.add (.add (.sub (.mul (.v 6) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 0) (.v 9)) (.mul (.v 1) (.v 10))) (.mul (.v 2) (.v 11))))) (.mul (.neg (.mul (.v 12) (.v 9))) (.c (Q.zero)))) (.sub (.mul (.v 7) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 1) (.v 9)) (.mul (.v 3) (.v 10))) (.mul (.v 4) (.v 11))))) (.mul (.neg (.mul (.v 12) (.v 10))) (.c (Q.zero))))) (.sub (.mul (.v 8) (.mul (.mul (.c (qi 2)) (.v 13)) (.add (.add (.mul (.v 2) (.v 9)) (.mul (.v 4) (.v 10))) (.mul (.v 5) (.v 11))))) (.mul (.neg (.mul (.v 12) (.v 11))) (.c (Q.zero)))))))) (.c (Q.zero)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun a0 a1 a2 a3 p0 p1 p2 p3 q => (have h := (pqQ [a0, a1, a2, a3, p0, p1, p2, p3, q] (.add (.add (.add (.mul (.sub (.v 0) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 4)) (.v 8))) (.sub (.v 0) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 4)) (.v 8)))) (.mul (.sub (.v 1) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 5)) (.v 8))) (.sub (.v 1) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 5)) (.v 8))))) (.mul (.sub (.v 2) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 6)) (.v 8))) (.sub (.v 2) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 6)) (.v 8))))) (.mul (.sub (.v 3) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 7)) (.v 8))) (.sub (.v 3) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.v 7)) (.v 8))))) (.add (.sub (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.mul (.c (qi 2)) (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))))) (.v 8))) (.mul (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3)))) (.mul (.add (.add (.add (.mul (.v 4) (.v 4)) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))) (.mul (.v 7) (.v 7))) (.v 8))) (.v 8))) (by decide +kernel)); h), fun a0 a1 a2 a3 p0 p1 p2 p3 q => (have h := (pqQ [a0, a1, a2, a3, p0, p1, p2, p3, q] (.mul (.sub (.mul (.add (.add (.add (.mul (.v 4) (.v 4)) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))) (.mul (.v 7) (.v 7))) (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3)))) (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))))) (.v 8)) (.sub (.mul (.add (.add (.add (.mul (.v 0) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.v 2) (.v 2))) (.mul (.v 3) (.v 3))) (.mul (.add (.add (.add (.mul (.v 4) (.v 4)) (.mul (.v 5) (.v 5))) (.mul (.v 6) (.v 6))) (.mul (.v 7) (.v 7))) (.v 8))) (.mul (.mul (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3))) (.add (.add (.add (.mul (.v 4) (.v 0)) (.mul (.v 5) (.v 1))) (.mul (.v 6) (.v 2))) (.mul (.v 7) (.v 3)))) (.v 8))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun p a2 a3 gi m2 => (have h := (pqQ [p, a2, a3, gi, m2] (.mul (.v 3) (.add (.sub (.mul (.mul (.v 0) (.v 0)) (.v 1)) (.mul (.c (Q.zero)) (.add (.add (.mul (.v 0) (.c (Q.zero))) (.mul (.c (Q.zero)) (.v 1))) (.mul (.c (Q.zero)) (.v 2))))) (.mul (.v 4) (.v 1)))) (.mul (.v 3) (.mul (.add (.mul (.v 0) (.v 0)) (.v 4)) (.v 1))) (by decide +kernel)); h), fun p a2 a3 gi m2 => (have h := (pqQ [p, a2, a3, gi, m2] (.mul (.v 3) (.add (.sub (.mul (.mul (.v 0) (.v 0)) (.v 2)) (.mul (.c (Q.zero)) (.add (.add (.mul (.v 0) (.c (Q.zero))) (.mul (.c (Q.zero)) (.v 1))) (.mul (.c (Q.zero)) (.v 2))))) (.mul (.v 4) (.v 2)))) (.mul (.v 3) (.mul (.add (.mul (.v 0) (.v 0)) (.v 4)) (.v 2))) (by decide +kernel)); h), fun g l k gi2 => (have h := (pqQ [g, l, k, gi2] (.mul (.mul (.c (Q.inv 1)) (.v 3)) (.mul (.mul (.v 0) (.v 0)) (.mul (.mul (.v 1) (.v 1)) (.mul (.v 2) (.v 2))))) (.mul (.mul (.c (Q.inv 1)) (.mul (.mul (.v 1) (.v 1)) (.mul (.v 2) (.v 2)))) (.mul (.v 3) (.mul (.v 0) (.v 0)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun g gi2 X => (have h := (pqQ [g, gi2, X] (.mul (.mul (.c (Q.inv 1)) (.v 1)) (.mul (.mul (.v 0) (.v 0)) (.v 2))) (.mul (.c (Q.inv 1)) (.mul (.mul (.v 1) (.mul (.v 0) (.v 0))) (.v 2))) (by decide +kernel)); h), fun g l k Y => (have h := (pqQ [g, l, k, Y] (.mul (.mul (.c (Q.inv 1)) (.mul (.mul (.v 1) (.v 1)) (.mul (.v 2) (.v 2)))) (.mul (.mul (.v 0) (.v 0)) (.v 3))) (.mul (.mul (.c (Q.inv 1)) (.mul (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.mul (.mul (.v 0) (.v 1)) (.v 2)))) (.v 3)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.one))) (.mul (.v 0) (.v 0))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.v 0) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.v 0) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.v 0) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.v 0))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.one))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.v 0) (.v 0)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.v 0))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.one))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.v 0) (.v 0)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.v 0))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.c (Q.zero)) (by decide +kernel)); h), fun p => (have h := (pqQ [p] (.sub (.mul (.mul (.v 0) (.v 0)) (.c (Q.one))) (.mul (.c (Q.zero)) (.c (Q.zero)))) (.mul (.v 0) (.v 0)) (by decide +kernel)); h), fun p m2 w => (have h := (pqQ [p, m2, w] (.mul (.add (.mul (.v 0) (.v 0)) (.v 1)) (.v 2)) (.mul (.add (.mul (.v 0) (.v 0)) (.v 1)) (.v 2)) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun x m s => (have h := (pqQ [x, m, s] (.sub (.v 0) (.mul (.v 2) (.v 1))) (.add (.mul (.v 2) (.sub (.mul (.v 2) (.v 0)) (.v 1))) (.mul (.v 0) (.sub (.c (Q.one)) (.mul (.v 2) (.v 2))))) (by decide +kernel)); h), fun x m s => (have h := (pqQ [x, m, s] (.mul (.c (qi 2)) (.sub (.mul (.v 2) (.v 0)) (.v 1))) (.add (.sub (.sub (.mul (.v 0) (.v 0)) (.mul (.sub (.v 0) (.v 2)) (.sub (.v 0) (.v 2)))) (.sub (.mul (.v 1) (.v 1)) (.mul (.sub (.v 1) (.c (Q.one))) (.sub (.v 1) (.c (Q.one)))))) (.sub (.mul (.v 2) (.v 2)) (.c (Q.one)))) (by decide +kernel)); h)⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun x z => ∃ y1 y2 y3 y4 y5, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun x z => ∃ y1 y2 y3 y4 y5, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun x z => ∃ y1 y2 y3 y4 y5 y6 y7, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 y6 ∧ R6 y6 y7 ∧ R7 y7 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ => ⟨fun x z => ∃ y1 y2 y3, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ => ⟨fun x z => ∃ y1, R0 x y1 ∧ R1 y1 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ => ⟨fun x z => ∃ y1, R0 x y1 ∧ R1 y1 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ => ⟨fun x z => ∃ y1 y2 y3, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ h k h1 h2 => ⟨fun a a' he => (h1 a).symm.trans ((congrArg k he).trans (h1 a')), fun b => ⟨k b, h2 b⟩⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun x z => ∃ y1 y2 y3 y4 y5 y6 y7, R0 x y1 ∧ R1 y1 y2 ∧ R2 y2 y3 ∧ R3 y3 y4 ∧ R4 y4 y5 ∧ R5 y5 y6 ∧ R6 y6 y7 ∧ R7 y7 z, fun _ _ => Iff.rfl⟩)),
    (by
      as_aux_lemma =>
        exact (fun _ _ ρ F G h x => (h (F (F x))).trans (congrArg G ((h (F x)).trans (congrArg G (h x)))))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (⟨fun a0 a1 a2 a3 b0 b1 b2 b3 => (have h := (pqQ [a0, a1, a2, a3, b0, b1, b2, b3] (.add (.add (.add (.mul (.v 0) (.add (.sub (.mul (.v 3) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero))))))) (.mul (.neg (.v 1)) (.add (.sub (.mul (.v 2) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero)))))))) (.mul (.c (Q.zero)) (.add (.sub (.mul (.v 2) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero))))) (.mul (.v 3) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))))))) (.mul (.neg (.c (Q.zero))) (.add (.sub (.mul (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero))))) (.mul (.v 3) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))))))) (.mul (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (by decide +kernel)); h), rfl⟩)),
    (by
      as_aux_lemma =>
        exact (⟨fun a0 a1 a2 a3 b0 b1 b2 b3 => (have h := (pqQ [a0, a1, a2, a3, b0, b1, b2, b3] (.add (.add (.add (.mul (.v 0) (.add (.sub (.mul (.v 3) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero))))))) (.mul (.neg (.v 1)) (.add (.sub (.mul (.v 2) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero)))))))) (.mul (.c (Q.zero)) (.add (.sub (.mul (.v 2) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero))))) (.mul (.v 3) (.sub (.mul (.c (Q.zero)) (.v 7)) (.mul (.v 5) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))))))) (.mul (.neg (.c (Q.zero))) (.add (.sub (.mul (.v 2) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero))))) (.mul (.v 3) (.sub (.mul (.c (Q.zero)) (.v 6)) (.mul (.v 4) (.c (Q.zero)))))) (.mul (.c (Q.zero)) (.sub (.mul (.c (Q.zero)) (.c (Q.zero))) (.mul (.c (Q.zero)) (.c (Q.zero)))))))) (.mul (.sub (.mul (.v 0) (.v 3)) (.mul (.v 1) (.v 2))) (.sub (.mul (.v 4) (.v 7)) (.mul (.v 5) (.v 6)))) (by decide +kernel)); h), rfl⟩)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun a b bi => (have h := (pqQ [a, b, bi] (.mul (.add (.v 0) (.v 1)) (.v 2)) (.add (.mul (.v 0) (.v 2)) (.mul (.v 1) (.v 2))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (by decide +kernel)),
    (by
      as_aux_lemma =>
        exact (fun k4 s L => (have h := (pqQ [k4, s, L] (.mul (.c (qi 6)) (.add (.mul (.mul (.c (qf 1 36)) (.v 0)) (.mul (.v 1) (.v 1))) (.mul (.c (qf 1 6)) (.v 2)))) (.add (.v 2) (.mul (.mul (.c (qf 1 6)) (.v 0)) (.mul (.v 1) (.v 1)))) (by decide +kernel)); h))),
    (by
      as_aux_lemma =>
        exact (by decide +kernel))⟩

end UEF

#print axioms UEF.conscious_existence
