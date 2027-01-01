module

public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsStringPassages

/-!
# Section 15.11, group D9 (10g)–(10j): the statements for the lifts of the single fine wires

The lift of a single wire `D = F_L` (`b = false`) or `F_R` (`b = true`) at a place `c` is the lift of the
string `[(b, false)]` of one letter (`LiftedString`). A place is the place projection `place F sort 𝔩 𝔯 a b`
of the distinguished classes at a number of each kind (`IsPlace`).

* `rule_L3_string`, `stringLifts_statement` (Lemma 15.50, (10f)).
* `everyPlace_statement` (Lemma 15.51, (10g)).
* `uncutCap`, `uncutCapAt`, `capsUncut_statement` (Lemma 15.52, (10h)).
* `rangeRule_statement` (Lemma 15.53, (10i)): (15.rangerule).
* `liftMate`, `wireCross_statement` (Lemma 15.54, (10j)): the passage `c_{P,Q}` (15.wirecross), with (PR1)–(PR4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The cap of the leg on the two letters in the middle, uncut**: from `𝒩 ⊗ S (b, !b) S'` to `𝒩 ⊗ S S'`,
`∑ₓ ēₓ ⊗ eₓ ↦ 1` on the two middle letters, with no cut between them. -/
def uncutCap (S S' : List Bool) (b : Bool) : Matrix (G × strType q (S ++ S')) (G × strType q (S ++ ([b, !b] ++ S'))) ℂ :=
  Matrix.of fun a x =>
    (if a.1 = x.1 then 1 else 0) *
      (if strAppendEquiv S S' a.2 = ((strAppendEquiv S ([b, !b] ++ S') x.2).1,
          (strAppendEquiv [b, !b] S' (strAppendEquiv S ([b, !b] ++ S') x.2).2).2) then 1 else 0) *
      (if (strAppendEquiv [b, !b] S' (strAppendEquiv S ([b, !b] ++ S') x.2).2).1.1 =
          (strAppendEquiv [b, !b] S' (strAppendEquiv S ([b, !b] ++ S') x.2).2).1.2.1 then 1 else 0)

/-- **The cap of the leg in the middle, uncut, cut by the place at the ends**: `(S (b, !b) S')^c → (S S')^c`. -/
def uncutCapAt (pc : G → ℂ) (S S' : List Bool) (b : Bool) :
    Matrix (G × strType q (S ++ S')) (G × strType q (S ++ ([b, !b] ++ S'))) ℂ :=
  returning (shoreKindCharts M) sort pc (S ++ S') * uncutCap M sort S S' b *
    returning (shoreKindCharts M) sort pc (S ++ ([b, !b] ++ S'))

variable {M sort} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-! ### (10g) Every place survives -/

/-- **Lemma 15.51 ((10g) Every place survives).** Let `D` be `F_L` or `F_R` and `c`, `c₁` any two places. The
action of `p_{c₁}` at the inner junction of the host at `c` commutes with the passage of `D` through the host;
hence `l(p_{c₁}) = r(p_{c₁})` on the lift `D^♮_c`, and `R^c_{D,T}` commutes with the action of `p_{c₁}` at every
junction of every string `T` of legs. -/
def everyPlace_statement (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)]) : Prop :=
  ∀ y : G → ℂ, IsPlace M sort y →
    paddedFinePass M d sort pc FP [] b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
          junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y) =
      (junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y ⊗ₖ
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * paddedFinePass M d sort pc FP [] b ∧
    Pw.Λ.bim.l y = Pw.Λ.bim.r y ∧
    ∀ S S' : List Bool, relRule Pw (S ++ S') (junctionAction (shoreKindCharts M) sort S S' y)

/-! ### (10h) The caps of a leg, uncut -/

/-- **Lemma 15.52 ((10h) The caps of a leg, uncut).** For nonempty strings `S`, `S'` of legs and the place `c`,
the maps from `(S Vᵛ V S')^c` and from `(S V Vᵛ S')^c` to `(S S')^c` that apply the cap of the leg to the two
letters in the middle, with no cut between them, commute with the passages `FPc` of `F_L` and of `F_R`
(Lemma 15.39, with their seeds and host). So the lift of a single wire, at the place, passes the two cups of a leg and their caps; and with
(10g) it passes the realised units `𝗎_{c'}` of all places unchanged. -/
def capsUncut_statement [Nonempty pair.rightSupport] (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    Prop :=
  Corner.FinePassesSeedHost M d sort pc FPc →
  (∀ (S S' : List Bool), S ≠ [] → S' ≠ [] → ∀ b : Bool,
    (FPc (S ++ S')).cL * ((1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ) ⊗ₖ uncutCapAt M sort pc S S' b) =
        (uncutCapAt M sort pc S S' b ⊗ₖ (1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ)) *
          (FPc (S ++ ([b, !b] ++ S'))).cL ∧
      (FPc (S ++ S')).cR * ((1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ) ⊗ₖ uncutCapAt M sort pc S S' b) =
        (uncutCapAt M sort pc S S' b ⊗ₖ (1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ)) *
          (FPc (S ++ ([b, !b] ++ S'))).cR) ∧
  ∀ (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)]),
    LiftPassesUnchanged Pw [false, true] (cupMap (shoreFamily M) sort) ∧
    LiftPassesUnchanged Pw [true, false] (cupMap' (shoreFamily M) sort) ∧
    anchorRule Pw [false, true] [] (cap M sort) ∧ anchorRule Pw [true, false] [] (cap' M sort) ∧
    ∀ y : G → ℂ, IsPlace M sort y → LiftPassesUnchanged Pw realString (realUnit (shoreKindCharts M) sort y)

/-! ### (10i) The range rule for a single wire -/

/-- **Lemma 15.53 ((10i) The range rule for a single wire).** Let `D` be `F_L` or `F_R`, `T` a string of legs,
`J` a realisable orthogonal projection of `𝒩 ⊗ T` that commutes with the two actions, and `g : 𝒩 → 𝒩 ⊗ T` a
nonzero map that commutes with the two actions, with `J g = g` and `R^c_{D,T} (1 ⊗ g) = g ⊗ 1`. Then
`R^c_{D,T} (1 ⊗ J) = (J ⊗ 1) R^c_{D,T}` (15.rangerule). -/
def rangeRule_statement (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)]) : Prop :=
  ∀ (T : List Bool) (J : Matrix (G × strType q T) (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ),
    (shoreKindCharts M).Realisable sort T T J → Jᴴ = J → J * J = J → ActsCommute M sort T T J →
    g ≠ 0 → (∀ η, g * listLeft Fo sort η = adjLeft Fo sort η * g) →
    (∀ η, g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g) →
    J * g = g → LiftPassesUnchanged Pw T g → relRule Pw T J

/-! ### (10j) One single-wire lift passes another -/

/-- **The mate of the passage through the leg** (Lemma 15.54, (PR4)): the passage of a lift through the dual leg
`Vᵛ` made of its passage through `V` and the cups of the leg,
`(1 ⊗ 1 ⊗ ev) (1 ⊗ R_{X,V}^{-1} ⊗ 1) (coev ⊗ 1 ⊗ 1)`, with `coev` the cup of `Vᵛ V`, `ev` the cap of `V Vᵛ`, and the
units of `𝒩` inserted and absorbed by the two actions. -/
def liftMate {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) :
    Matrix ((G × strType q [false]) × Y.Λ.L) (Y.Λ.L × (G × strType q [false])) ℂ :=
  let s : Matrix ((G × strType q [false]) × (G × strType q [true])) G ℂ :=
    (strConcatTo (shoreKindCharts M) sort [false] [true] [false, true] rfl)ᴴ * cupMap (shoreFamily M) sort
  let insL : Matrix (G × Y.Λ.L) Y.Λ.L ℂ := Matrix.of fun p x => if p.2 = x then 1 else 0
  let M1 : Matrix ((((G × strType q [false]) × (G × strType q [true])) × Y.Λ.L) × (G × strType q [false]))
      (Y.Λ.L × (G × strType q [false])) ℂ :=
    ((s ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * insL) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
  let M2 : Matrix ((G × strType q [false]) × ((Y.Λ.L × (G × strType q [true])) × (G × strType q [false])))
      ((G × strType q [false]) × (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))) ℂ :=
    (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((Y.R [true])ᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))
  let ev : Matrix (G × strType q []) ((G × strType q [true]) × (G × strType q [false])) ℂ :=
    cap' M sort * strConcatTo (shoreKindCharts M) sort [true] [false] [true, false] rfl
  let M3 : Matrix ((G × strType q [false]) × (Y.Λ.L × (G × strType q [])))
      ((G × strType q [false]) × (Y.Λ.L × ((G × strType q [true]) × (G × strType q [false])))) ℂ :=
    (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ev)
  let absorbR : Matrix Y.Λ.L (Y.Λ.L × (G × strType q [])) ℂ :=
    Matrix.of fun x' p => Y.Λ.bim.r (Pi.single p.2.1 1) x' p.1
  ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ absorbR) *
    (M3 * ((M2 * M1.submatrix
        (fun x : (G × strType q [false]) × (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false])) =>
          (((x.1, x.2.1.1), x.2.1.2), x.2.2)) id).submatrix
      (fun x : (G × strType q [false]) × (Y.Λ.L × ((G × strType q [true]) × (G × strType q [false]))) =>
        (x.1, ((x.2.1, x.2.2.1), x.2.2.2))) id))

/-- **Lemma 15.54 ((10j) One single-wire lift passes another).** Let `P` and `Q` be the lifts of two single
wires, of either side, at any two places `c`, `c'`, and `ρ_Q` a realisation of `Q` that carries its lifted unit
to a positive multiple of `𝗎_{c'}`. The compression `c_{P,Q}` (15.wirecross) of the passage of `P` through
`T_Q` by `ρ_Q`, from `P ⊗_𝒩 Q` to `Q ⊗_𝒩 P`, is a unitary that commutes with the two actions, with
`R^c_{D,T_Q} (1 ⊗ ρ_Q) = (ρ_Q ⊗ 1) c_{P,Q}`;
(PR1) it carries both lifted units across;
(PR2) it is natural for the lifted maps of the wire that passes: for strings `X`, `X'` of single wires lifted at
`c` and a map `f : X → X'` of `𝔉₁` with lift `f^♮`, `c_{X',Q} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Q}`;
(PR3) for an object `Y` of grade zero at `c` that is the range of an anchored projection on a string `X` of
single wires, the passage of its lift through `Q` is the restriction of `c_{X,Q}` by the lift of the inclusion;
(PR4) the lift `P` passes the dual leg by the mate of its passage through the leg (`liftMate`), as it passes
the two cups of the leg unchanged and its passage through a string of legs is made letter by letter. -/
def wireCross_statement {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    (b b' : Bool) (Pw : LiftedString (FP := FP) [(b, false)]) (Qw : LiftedString (FP := FP') [(b', false)])
    (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ) : Prop :=
  IsUnitRealisation Qw (fun _ => 1) 1 ρ ν →
  (∃ u, IsLiftedVector Qw (fun _ => 1) u ∧ ∃ c : ℝ, 0 < c ∧ ρ * u = (c : ℂ) • realUnitPow M sort pc' 1) →
  let c := liftCross Pw Qw 1 ρ ν
  cᴴ * c = balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l ∧ c * cᴴ = balanceWith sort Qw.Λ.bim.r Pw.Λ.bim.l ∧
  (∀ η, c * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) = (Qw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
    c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Qw.Λ.bim.r η) = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) * c) ∧
  Pw.R (realPow 1) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l =
    (ρ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
  -- (PR1)
  (∀ uP uQ, IsLiftedVector Pw (fun _ => 1) uP → IsLiftedVector Qw (fun _ => 1) uQ →
    c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uQ) *
        (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      (uQ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Pw.Λ.bim.l *
        (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) ∧
    c * (uP ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Qw.Λ.L) (x : Qw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ uP) * balanceWith sort Qw.Λ.bim.r (listLeft Fo sort) *
        (Matrix.of fun (p : Qw.Λ.L × G) (x : Qw.Λ.L) => if p.1 = x then (1 : ℂ) else 0)) ∧
  -- (PR2)
  (∀ (L L' : List FineLetter) (Y : LiftedString (FP := FP) L) (Y' : LiftedString (FP := FP) L')
      (f : Matrix (stringWire d L') (stringWire d L) ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ),
    FineMap M d sort pc FP L L' f → IsLiftOf Y Y' f fl →
      liftCross Y' Qw 1 ρ ν * (fl ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) =
        ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Qw 1 ρ ν) ∧
  -- (PR3)
  (∀ (X : GradeZeroRange M d sort pc FP) (Y : Lifted X) (Yx : LiftedString (FP := FP) X.word)
      (il : Matrix Yx.Λ.L Y.Λ.L ℂ), IsLiftOf Y Yx X.incl il →
    liftCross Y Qw 1 ρ ν = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCross Yx Qw 1 ρ ν *
      (il ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ))) ∧
  -- (PR4)
  (Pw.R [false] = liftMate Pw * balanceWith sort Pw.Λ.bim.r (adjLeft (Y := strType q [false]) Fo sort) ∧
    LiftPassesUnchanged Pw [false, true] (cupMap (shoreFamily M) sort) ∧
    LiftPassesUnchanged Pw [true, false] (cupMap' (shoreFamily M) sort) ∧ rule_L1 Pw)

/-! ### (10f) Strings of single wires and their maps -/

/-- **(L3) for a string of single wires**: as `rule_L3`, with the object the string `L` and its passages those
of its letters (`cutStringThrough`, and through `T^c` by the passages `FPc` of Lemma 15.39). In particular
`p_c X^♮ = p_c 𝒩 ⊗ X` by `W`. -/
def rule_L3_string {L : List FineLetter} (Y : LiftedString (FP := FP) L)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  hostHat_centres M sort pc ∧
  (∀ y : G → ℂ, ListCentral M sort y →
    (Y.Λ.bim.l y = Y.Λ.bim.r y ↔
      Transparent (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] L) (hostHat M sort pc y))) ∧
  Y.Λ.bim.l pc = Y.Λ.bim.r pc ∧
  ∃ W : Matrix Y.Λ.L (G × stringWire d L) ℂ, Wᴴ * W = listLeft Fo sort pc ⊗ₖ (1 : Matrix (stringWire d L) _ ℂ) ∧
    W * Wᴴ = Y.Λ.bim.l pc ∧ (∀ η, W * (listLeft Fo sort η ⊗ₖ (1 : Matrix (stringWire d L) _ ℂ)) = Y.Λ.bim.l η * W) ∧
    ∀ T : List Bool,
      Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) *
          ((W * Matrix.of fun (p : G × stringWire d L) (x : stringWire d L) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
            (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) =
      balanceWith sort (adjRight Fo sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            (W * Matrix.of fun (p : G × stringWire d L) (x : stringWire d L) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
        stringPass d (finePassOf (FPc T)) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T)

/-- **Lemma 15.50 ((10f) Strings of single wires and their maps).** At the place `c`, every string `X` of copies
of `F_L`, `F_R` and their duals has a lift `X^♮_c` with passages `R^c_{X,T}` through the strings of legs, for
which (L1), (L2) and (L3) hold, the maps being those of `𝔉₁`: every map of `𝔉₁` has exactly one lift, lifting
respects composition and adjoints, the lifted maps commute with the passages through the strings of legs, the
lift of a juxtaposition is the product of the lifts over `𝒩` (with the lifts of the maps), and `p_c X^♮ = p_c 𝒩 ⊗ X`.
In particular the lift `P` of a single wire `D` carries the lifts `μ^♮` of the product of `D` (with
`μ^♮ (μ^♮)^* = 1`), of its adjoint, of its unit `u_P` and of its cup; the lifted product is associative with the
unit, and the lifted cup and its adjoint satisfy the two snake equations (the lifts of the identities of `𝔉₁`
that say so): `P` is dual to itself. -/
def stringLifts_statement (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    Prop :=
  ∃ Ys : ∀ L : List FineLetter, LiftedString (FP := FP) L,
    (∀ L, rule_L1 (Ys L)) ∧ (∀ L, rule_L3_string (Ys L) FPc) ∧
    (∀ L L' f, FineMap M d sort pc FP L L' f → ∃! fl, IsLiftOf (Ys L) (Ys L') f fl) ∧
    (∀ L L' f fl, FineMap M d sort pc FP L L' f → IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L) fᴴ flᴴ) ∧
    (∀ L L' L'' f g fl gl, FineMap M d sort pc FP L L' f → FineMap M d sort pc FP L' L'' g →
      IsLiftOf (Ys L) (Ys L') f fl → IsLiftOf (Ys L') (Ys L'') g gl → IsLiftOf (Ys L) (Ys L'') (g * f) (gl * fl)) ∧
    (∀ L L' f fl, FineMap M d sort pc FP L L' f → IsLiftOf (Ys L) (Ys L') f fl →
      ∀ T, (Ys L').R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * (Ys L).R T) ∧
    (∀ L L', ∃ U, IsProductLift (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U) ∧
    (∀ L₁ L₁' L₂ L₂' f₁ f₂ fl₁ fl₂ Fl U U',
      FineMap M d sort pc FP L₁ L₁' f₁ → FineMap M d sort pc FP L₂ L₂' f₂ →
      IsLiftOf (Ys L₁) (Ys L₁') f₁ fl₁ → IsLiftOf (Ys L₂) (Ys L₂') f₂ fl₂ →
      IsLiftOf (Ys (L₁ ++ L₂)) (Ys (L₁' ++ L₂'))
        ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂)) Fl →
      IsProductLift (Ys L₁) (Ys L₂) (Ys (L₁ ++ L₂)) (stringJuxt d L₁ L₂) U →
        IsProductLift (Ys L₁') (Ys L₂') (Ys (L₁' ++ L₂')) (stringJuxt d L₁' L₂') U' →
      U' * Fl = (fl₁ ⊗ₖ fl₂) * U) ∧
    ∀ b : Bool,
      (∀ μl, IsLiftOf (Ys [(b, false), (b, false)]) (Ys [(b, false)]) (strMul d b) μl → μl * μlᴴ = 1) ∧
      ∃ u, IsLiftedVector (Ys [(b, false)]) (fun _ => 1) u

end SymPlGH.Paper.Section15Steps
