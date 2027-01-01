module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenUnitsP
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenEdge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The even matrix units over the pairs at the cut for units with coordinates in points

Lemmas 17.8, 17.16, 17.19, 17.20 and 17.27 and Theorem 17.23. For matrix-unit states of the strand
with coordinates in orthonormal points passing the
crossings literally, the coordinates having a left inverse and the vacuum pin reading as the projection onto the
points, the implementers of the gates and the unit laws of the coupon maps of the even units over the pairs come from
their producers (`EvenUnitsFP.ofCoords`): the unit laws of the split, the cups, the caps, the blocks and the bends on
the regular fibre (`cutUnitsR_split`, …), the laws of the line gates on the fibre over the pairs with the implementers
of the lines at the representatives (`pairGateImpls`, `pairGate_evenField`, …), and the law of the edge with the
implementers of the edge on the pairs (`pairEdgeImplR`, `pairEdgeImplL`, `pairGate_edge`, `pairEdge_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits PointsOrth PointsPass
  cutReadProj gradeOf lmulA rmulA)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Dp : ℕ} (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] (B : ℕ)
  {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}

open scoped Notation.Tu
set_option hygiene false in
local notation "fc" => fun (i : Blk) (p r : Fin B) => coordPt u (cc (i, p, r))
open scoped Notation.CR
set_option hygiene false in
local notation "mLR" => cutUnitL pd R Pl (fc)
set_option hygiene false in
local notation "mRR" => cutUnitR pd R Pl (fc)

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

/-- **The even matrix units over the pairs for units with coordinates in points**
Lemmas 17.19 and 17.27 and Theorem 17.23;
Lemma 17.20 and Theorem 17.23: the implementers of the gates are those of the lines at the
representatives and of the edge on the
pairs, and the unit laws of the coupon maps are their producers. -/
def EvenUnitsFP.ofCoords {F : CutFieldsFP pd R Mv O} [NeZero B]
    (horth : PointsOrth R u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
    (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0) (hpass : PointsPass R u)
    (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (.letter (some CompiledLetter.even)),
      a ≫ R.G (Palette.stateVacPin (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) = a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u)
    {x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even))}
    {c₀ : ℂ} (hc : c₀ ≠ 0) (hx : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (.letter (some CompiledLetter.even)),
      a ≫ R.G x = c₀ • (a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u))
    (hMA : F.mT = B * B * F.μ) (hf : StateMatrixUnits _ _ R (fc))
    (hl : ∀ k, F.mulIdx F.t₀ k = k) (hr : ∀ k, F.mulIdx k F.t₀ = k) (hz : ∀ i p q', fc i p q' ≫ F.gt F.t₀ = fc i p q')
    (blkOf : cutGy F.nT (cutL .even) → Blk × Blk) (hιblk : ∀ g, blkOf (F.ιA _ g) = (blkOf g).swap)
    (hT4 : ∀ g, F.tA (cutGyA F.nT g) = gradeOf F.gt F.tagTr₀ (cutGrOfF F.gtag _ g) ≫
      lmulA _ _ R (∑ p, fc (blkOf g).1 p p) ≫ rmulA _ _ R (∑ q', fc (blkOf g).2 q' q'))
    (blkXv : Bool → Fin Dp → Blk × Blk)
    (hRQXblkR : ∀ (o : Bool) (v : Fin Dp) (b c : J₀ × Bool),
      codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v =
        (∑ p, mLR (cutL (.odd o)) (blkXv o v).1 p p b c) * (∑ q, mRR (cutL (.odd o)) (blkXv o v).2 q q b c) *
          codeCompOf CR ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b c v)
    (hallComm : ∀ (c : CompiledLetter Lf.period), ActsOn c →
      ∀ (hB : cutRQc _ _ pd.Z F.cA F.cX F.cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c)))) (t : Fin Dp) i p q (a b : J₀ × Bool),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * cutUnitL pd R Pl (fc) (some c) i p q a b =
          cutUnitL pd R Pl (fc) (some c) i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t ∧
        codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t * cutUnitR pd R Pl (fc) (some c) i p q a b =
          cutUnitR pd R Pl (fc) (some c) i p q a b * codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b t) :
    EvenUnitsFP pd R Mv O B (fc) F where
  hMA := hMA
  hf := hf
  hl := hl
  hr := hr
  hz := hz
  blkOf := blkOf
  hιblk := hιblk
  hT4 := hT4
  blkXv := blkXv
  hRQXblkR := hRQXblkR
  hallComm := hallComm
  impl := pairGateImpls R horth hMD hDM hf hc hx (Nat.pos_of_ne_zero (NeZero.ne B)) Pl
    (pairEdgeImplR horth hDM hpass hvp F.hRP Mv hf (Nat.pos_of_ne_zero (NeZero.ne B)) Tu)
    (pairEdgeImplL horth hDM hpass hvp F.hRP Mv hf (Nat.pos_of_ne_zero (NeZero.ne B)) Tu)
  hmSplit := cutUnitsR_split (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := fc) hf
  hmCup := cutUnitsR_cup (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := fc) hf
  hmCap := cutUnitsR_cap (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := fc) hf
  hmBlock := cutUnitsR_block (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := fc)
  hmBend := cutUnitsR_bend (pd := pd) (Rd := R) (Pl := Pl) (T := Tu) (f := fc) hf
  hmEdge Rf o h i p q a c := pairGate_edge pd R Mv horth hMD hDM hf hc hx (Nat.pos_of_ne_zero (NeZero.ne B)) Tu _ _
    (fun Rf o h i p q a c s => pairEdge_laws horth hDM hpass hvp F.hRP Mv hf (Nat.pos_of_ne_zero (NeZero.ne B)) Tu Rf
      o h i p q a c s) Rf o h i p q a c
  hmEvenField Rf r h i p q a c :=
    pairGate_evenField pd R Mv horth hMD hDM hf hc hx (Nat.pos_of_ne_zero (NeZero.ne B)) Tu _ _ Rf r h i p q a c
  hmOddField Rf r o h i p q a c :=
    pairGate_oddField pd R Mv horth hMD hDM hf hc hx (Nat.pos_of_ne_zero (NeZero.ne B)) Tu _ _ Rf r o h i p q a c
  hmOddLeaf Rf r o h i p q a c :=
    pairGate_oddLeaf pd R Mv horth hMD hDM hf hc hx (Nat.pos_of_ne_zero (NeZero.ne B)) Tu _ _ Rf r o h i p q a c
  hmExch Rf ℓ o h i p q a c :=
    pairGate_exch pd R Mv horth hMD hDM hf hc hx (Nat.pos_of_ne_zero (NeZero.ne B)) Tu _ _ Rf ℓ o h i p q a c

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
