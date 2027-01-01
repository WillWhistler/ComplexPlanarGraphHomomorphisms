module

public import SymPlGH.Paper.Section15StepsSingleLiftsStatements
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen

/-!
# Lemmas 15.50–15.54 over a variable `K`: the statements for the lifts of the single fine wires

The statements of `Section15StepsSingleLiftsStatements`, restated for any charts `K` over the coarse label wires of
the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), with the passages `FP T` of
the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`. The cap `uncutCap` of the
two letters in the middle does not depend on the charts. In `capsUncut_statementGen` the passages with their seeds
and host are a hypothesis `SH` of the statement.

* `uncutCapAtGen`; `everyPlace_statementGen` (Lemma 15.51); `capsUncut_statementGen` (Lemma 15.52);
  `rangeRule_statementGen` (Lemma 15.53); `liftMateGen`, `wireCross_statementGen` (Lemma 15.54);
  `rule_L3_stringGen`, `stringLifts_statementGen` (Lemma 15.50).

Paper: Lemmas 15.50–15.54; Lemma 15.17(a).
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
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
  {d : FineCodeData M.X charts.right charts.left} {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The cap of the leg in the middle, uncut, cut by the place at the ends**: `(S (b, !b) S')^c → (S S')^c`. -/
def uncutCapAtGen (pc : G → ℂ) (S S' : List Bool) (b : Bool) :
    Matrix (G × strType q (S ++ S')) (G × strType q (S ++ ([b, !b] ++ S'))) ℂ :=
  returning K sort pc (S ++ S') * uncutCap M sort S S' b * returning K sort pc (S ++ ([b, !b] ++ S'))

variable {M K sort} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

/-- **Lemma 15.51 ((10g) Every place survives)**, over `K`. -/
def everyPlace_statementGen (b : Bool) (Pw : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc)
    (FP := FP) [(b, false)]) : Prop :=
  ∀ y : G → ℂ, IsPlace M sort y →
    paddedFinePassGen M K d sort pc FP [] b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
          junctionAt K sort [true] [false] (T := padded []) rfl y) =
      (junctionAt K sort [true] [false] (T := padded []) rfl y ⊗ₖ
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * paddedFinePassGen M K d sort pc FP [] b ∧
    Pw.Λ.bim.l y = Pw.Λ.bim.r y ∧
    ∀ S S' : List Bool, relRuleGen Pw (S ++ S') (junctionAction K sort S S' y)

/-- **Lemma 15.52 ((10h) The caps of a leg, uncut)**, over `K`, under the hypothesis `SH` that the passages `FPc`
carry their seeds and the host (Lemma 15.39). -/
def capsUncut_statementGen (FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T) (SH : Prop) :
    Prop :=
  SH →
  (∀ (S S' : List Bool), S ≠ [] → S' ≠ [] → ∀ b : Bool,
    (FPc (S ++ S')).cL * ((1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ) ⊗ₖ
        uncutCapAtGen M K sort pc S S' b) =
        (uncutCapAtGen M K sort pc S S' b ⊗ₖ (1 : Matrix (shoreFineWires M d).SL (shoreFineWires M d).SL ℂ)) *
          (FPc (S ++ ([b, !b] ++ S'))).cL ∧
      (FPc (S ++ S')).cR * ((1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ) ⊗ₖ
        uncutCapAtGen M K sort pc S S' b) =
        (uncutCapAtGen M K sort pc S S' b ⊗ₖ (1 : Matrix (shoreFineWires M d).SR (shoreFineWires M d).SR ℂ)) *
          (FPc (S ++ ([b, !b] ++ S'))).cR) ∧
  ∀ (b : Bool) (Pw : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)]),
    LiftPassesUnchangedGen Pw [false, true] (cupMap (shoreFamily M) sort) ∧
    LiftPassesUnchangedGen Pw [true, false] (cupMap' (shoreFamily M) sort) ∧
    anchorRuleGen Pw [false, true] [] (cap M sort) ∧ anchorRuleGen Pw [true, false] [] (cap' M sort) ∧
    ∀ y : G → ℂ, IsPlace M sort y → LiftPassesUnchangedGen Pw realString (realUnit K sort y)

/-- **Lemma 15.53 ((10i) The range rule for a single wire)**, over `K`. -/
def rangeRule_statementGen (b : Bool) (Pw : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc)
    (FP := FP) [(b, false)]) : Prop :=
  ∀ (T : List Bool) (J : Matrix (G × strType q T) (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ),
    K.Realisable sort T T J → Jᴴ = J → J * J = J → ActsCommuteGen M K sort T T J →
    g ≠ 0 → (∀ η, g * listLeft Fo sort η = adjLeft Fo sort η * g) →
    (∀ η, g * listRight Fo sort η = adjRight Fo sort (K.strCarrier T) η * g) →
    J * g = g → LiftPassesUnchangedGen Pw T g → relRuleGen Pw T J

/-- **The mate of the passage through the leg** (Lemma 15.54, (PR4)), over `K`. -/
def liftMateGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) :
    Matrix ((G × strType q [false]) × Y.Λ.L) (Y.Λ.L × (G × strType q [false])) ℂ :=
  let s : Matrix ((G × strType q [false]) × (G × strType q [true])) G ℂ :=
    (strConcatTo K sort [false] [true] [false, true] rfl)ᴴ * cupMap (shoreFamily M) sort
  let insL : Matrix (G × Y.Λ.L) Y.Λ.L ℂ := Matrix.of fun p x => if p.2 = x then 1 else 0
  let M1 : Matrix ((((G × strType q [false]) × (G × strType q [true])) × Y.Λ.L) × (G × strType q [false]))
      (Y.Λ.L × (G × strType q [false])) ℂ :=
    ((s ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * insL) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
  let M2 : Matrix ((G × strType q [false]) × ((Y.Λ.L × (G × strType q [true])) × (G × strType q [false])))
      ((G × strType q [false]) × (((G × strType q [true]) × Y.Λ.L) × (G × strType q [false]))) ℂ :=
    (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      ((Y.R [true])ᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))
  let ev : Matrix (G × strType q []) ((G × strType q [true]) × (G × strType q [false])) ℂ :=
    cap' M sort * strConcatTo K sort [true] [false] [true, false] rfl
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

/-- **Lemma 15.54 ((10j) One single-wire lift passes another)**, over `K`. -/
def wireCross_statementGen {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    (b b' : Bool) (Pw : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) [(b, false)])
    (Qw : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc') (FP := FP') [(b', false)])
    (ρ : Matrix (G × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ) : Prop :=
  IsUnitRealisationGen Qw (fun _ => 1) 1 ρ ν →
  (∃ u, IsLiftedVectorGen Qw (fun _ => 1) u ∧ ∃ c : ℝ, 0 < c ∧ ρ * u = (c : ℂ) • realUnitPowGen M K sort pc' 1) →
  let c := liftCrossGen Pw Qw 1 ρ ν
  cᴴ * c = balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l ∧ c * cᴴ = balanceWith sort Qw.Λ.bim.r Pw.Λ.bim.l ∧
  (∀ η, c * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) = (Qw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
    c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Qw.Λ.bim.r η) = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) * c) ∧
  Pw.R (realPow 1) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Pw.Λ.bim.r Qw.Λ.bim.l =
    (ρ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * c ∧
  -- (PR1)
  (∀ uP uQ, IsLiftedVectorGen Pw (fun _ => 1) uP → IsLiftedVectorGen Qw (fun _ => 1) uQ →
    c * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uQ) *
        (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      (uQ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Pw.Λ.bim.l *
        (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) ∧
    c * (uP ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Qw.Λ.L) (x : Qw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ uP) * balanceWith sort Qw.Λ.bim.r (listLeft Fo sort) *
        (Matrix.of fun (p : Qw.Λ.L × G) (x : Qw.Λ.L) => if p.1 = x then (1 : ℂ) else 0)) ∧
  -- (PR2)
  (∀ (L L' : List FineLetter)
      (Y : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L)
      (Y' : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L')
      (f : Matrix (stringWire d L') (stringWire d L) ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ),
    FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L L' f → IsLiftOfGen Y Y' f fl →
      liftCrossGen Y' Qw 1 ρ ν * (fl ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) =
        ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ fl) * liftCrossGen Y Qw 1 ρ ν) ∧
  -- (PR3)
  (∀ (X : GradeZeroRangeGen M K d sort pc FP) (Y : LiftedGen X)
      (Yx : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) X.word)
      (il : Matrix Yx.Λ.L Y.Λ.L ℂ), IsLiftOfGen Y Yx X.incl il →
    liftCrossGen Y Qw 1 ρ ν = ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ ilᴴ) * liftCrossGen Yx Qw 1 ρ ν *
      (il ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ))) ∧
  -- (PR4)
  (Pw.R [false] = liftMateGen Pw * balanceWith sort Pw.Λ.bim.r (adjLeft (Y := strType q [false]) Fo sort) ∧
    LiftPassesUnchangedGen Pw [false, true] (cupMap (shoreFamily M) sort) ∧
    LiftPassesUnchangedGen Pw [true, false] (cupMap' (shoreFamily M) sort) ∧ rule_L1Gen Pw)

/-- **(L3) for a string of single wires**, over `K`. -/
def rule_L3_stringGen {L : List FineLetter}
    (Y : LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L)
    (FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T) : Prop :=
  hostHat_centresGen M K sort pc ∧
  (∀ y : G → ℂ, ListCentral M sort y →
    (Y.Λ.bim.l y = Y.Λ.bim.r y ↔
      Transparent (cutStringThroughGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) [] L)
        (hostHatGen M K sort pc y))) ∧
  Y.Λ.bim.l pc = Y.Λ.bim.r pc ∧
  ∃ W : Matrix Y.Λ.L (G × stringWire d L) ℂ, Wᴴ * W = listLeft Fo sort pc ⊗ₖ (1 : Matrix (stringWire d L) _ ℂ) ∧
    W * Wᴴ = Y.Λ.bim.l pc ∧ (∀ η, W * (listLeft Fo sort η ⊗ₖ (1 : Matrix (stringWire d L) _ ℂ)) = Y.Λ.bim.l η * W) ∧
    ∀ T : List Bool,
      Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) *
          ((W * Matrix.of fun (p : G × stringWire d L) (x : stringWire d L) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
            (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning K sort pc T) =
      balanceWith sort (adjRight Fo sort (K.strCarrier T)) Y.Λ.bim.l *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            (W * Matrix.of fun (p : G × stringWire d L) (x : stringWire d L) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
        stringPass d (finePassOfGen (FPc T)) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning K sort pc T)

/-- **Lemma 15.50 ((10f) Strings of single wires and their maps)**, over `K`. -/
def stringLifts_statementGen (FPc : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc T) : Prop :=
  ∃ Ys : ∀ L : List FineLetter, LiftedStringGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L,
    (∀ L, rule_L1Gen (Ys L)) ∧ (∀ L, rule_L3_stringGen (Ys L) FPc) ∧
    (∀ L L' f, FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L L' f →
      ∃! fl, IsLiftOfGen (Ys L) (Ys L') f fl) ∧
    (∀ L L' f fl, FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L L' f →
      IsLiftOfGen (Ys L) (Ys L') f fl → IsLiftOfGen (Ys L') (Ys L) fᴴ flᴴ) ∧
    (∀ L L' L'' f g fl gl, FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L L' f →
      FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L' L'' g →
      IsLiftOfGen (Ys L) (Ys L') f fl → IsLiftOfGen (Ys L') (Ys L'') g gl →
        IsLiftOfGen (Ys L) (Ys L'') (g * f) (gl * fl)) ∧
    (∀ L L' f fl, FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L L' f →
      IsLiftOfGen (Ys L) (Ys L') f fl →
      ∀ T, (Ys L').R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * (Ys L).R T) ∧
    (∀ L L', ∃ U, IsProductLiftGen (Ys L) (Ys L') (Ys (L ++ L')) (stringJuxt d L L') U) ∧
    (∀ L₁ L₁' L₂ L₂' f₁ f₂ fl₁ fl₂ Fl U U',
      FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L₁ L₁' f₁ →
      FineMapGen (M := M) (K := K) (d := d) (sort := sort) (pc := pc) (FP := FP) L₂ L₂' f₂ →
      IsLiftOfGen (Ys L₁) (Ys L₁') f₁ fl₁ → IsLiftOfGen (Ys L₂) (Ys L₂') f₂ fl₂ →
      IsLiftOfGen (Ys (L₁ ++ L₂)) (Ys (L₁' ++ L₂'))
        ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂)) Fl →
      IsProductLiftGen (Ys L₁) (Ys L₂) (Ys (L₁ ++ L₂)) (stringJuxt d L₁ L₂) U →
        IsProductLiftGen (Ys L₁') (Ys L₂') (Ys (L₁' ++ L₂')) (stringJuxt d L₁' L₂') U' →
      U' * Fl = (fl₁ ⊗ₖ fl₂) * U) ∧
    ∀ b : Bool,
      (∀ μl, IsLiftOfGen (Ys [(b, false), (b, false)]) (Ys [(b, false)]) (strMul d b) μl → μl * μlᴴ = 1) ∧
      ∃ u, IsLiftedVectorGen (Ys [(b, false)]) (fun _ => 1) u

end SymPlGH.Paper.Section15Steps
