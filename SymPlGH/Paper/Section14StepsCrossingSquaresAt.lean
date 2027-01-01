module

public import SymPlGH.Paper.Section14StepsCrossingSquares
public import SymPlGH.Paper.Section14StepsClassChannelDatum
public import SymPlGH.Paper.Section14StepsClassThroughSquaresAt
public import SymPlGH.Paper.Section14StepsRealisableLabels
public import SymPlGH.Paper.Section13PrintedBRigidityCurrents

/-!
# The range of the squares and the right colour at the datum (Lemma 14.42, `X = W^(a)`)

At the datum, with `𝔻` the wire of the square classes passing the right colour wire by `c' = (R^𝔻)^*`, `τ^{(a)}` its
passage through `W^{(a)}` and `R^{(a)}` that of the right colour: at the vectors `e^{(-1)}_{j(y)}` of `W^{(a)}`
(14.taumatched and the matched vectors of Lemma 14.15) and with `c'(e_{j(y)} ⊗ e_y) = e_y ⊗ e_{j(y)}` (14.gmatched),
the carried passage of `c'` through `W^{(a)}` is `c'` itself (`crossing_right_squares`), by rigidity at four legs of
`𝔻`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsCrossingSquaresAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCrossingSquares SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsSquareClassRight SymPlGH.Paper.StepsRuns
  SymPlGH.TwoSorted.LabelWireRigidity FieldReaderCycle
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **A passage between label wires** of a class passage. -/
theorem isLabelPassage_of_class {V : FramedWire D Cl} {W : FramedWire D (Fin q)} {c : Matrix (Fin q × Cl) (Cl × Fin q) ℂ}
    (hc : StepsSquareClassWire.IsClassPassage D V W c) : IsLabelPassage c :=
  ⟨hc.unitary.2, hc.unitary.1, (matrixPassNatural_copyProduct_iff _).mpr hc.copyLabels.rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr hc.copyColours.rowProduct,
    LabelWireRigidityCurrents.probeUnits_of_passage hc.copyLabels
      (fun k i => StepsClassChannelDatum.classPassage_ones D hc k i)⟩

/-- **The vector `𝟙` of a self-dual framed wire with a realisable copying tensor is realisable**: `𝟙 = δ^* ∪`. -/
theorem ones_of_copy {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X) (selfC : W.dualChart = W.chart)
    (selfW : W.dualWord = W.word) (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, emb (D.presentation.block x y ^ (mirror.period - 1)) = star (emb (D.presentation.block x y)))
    (left : ∀ m x, emb (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (emb (D.presentation.leftFields.get m x)))
    (right : ∀ m y, emb (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (emb (D.presentation.rightFields.get m y)))
    (copy : coordinateCopy (C := X) ∈ D.neutralCodeMapBank W.word (Fin.append W.word W.word) W.chart
      (orderedProductChart W.chart W.chart)) :
    onesColumn X ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) W.word emptyPacketChart W.chart := by
  have cup := W.cupS_holds
  unfold FramedWire.cupS at cup
  rw [selfC, selfW] at cup
  have iso2 := orderedProductChart_isometry _ _ W.iso W.iso
  have h := D.neutralCodeMapBank_series (by convert iso2) cup (D.neutralCodeMapBank_adjoint mirror edges left right copy)
  convert h using 1
  ext x u
  simp [onesColumn, Matrix.mul_apply, coordinateCopy, coordCup, Fintype.sum_prod_type, conjTranspose_apply,
    Prod.ext_iff]

/-- A passage fixing `e_J ⊗ e_J` has its blocks at the column `J` matched at `e_J`. -/
theorem block_matched_of_fixed {τ : Matrix (Cl × Cl) (Cl × Cl) ℂ} {J : Cl}
    (h : τ *ᵥ SymPlGH.Evaluation.Frames.tensorVec (Pi.single J 1) (Pi.single J 1) = SymPlGH.Evaluation.Frames.tensorVec (Pi.single J 1) (Pi.single J 1))
    (J' : Cl) : passageBlock τ J' J *ᵥ Pi.single J 1 = if J' = J then Pi.single J 1 else 0 := by
  funext x
  have e := congrFun h (x, J')
  simp only [Matrix.mulVec, dotProduct, SymPlGH.Evaluation.Frames.tensorVec, Fintype.sum_prod_type, Pi.single_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  simp only [Matrix.mulVec, dotProduct, passageBlock, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e]
  split_ifs <;> simp_all

/-- `(R^𝔻)^*(e_{j(y)} ⊗ e_y) = e_y ⊗ e_{j(y)}`, from (14.gmatched) and the orthogonality in the rows. -/
theorem adj_matched {M : Matrix (Cl × Fin q) (Fin q × Cl) ℂ} {L : Fin q → Fin q → Matrix Cl Cl ℂ}
    (hb : ∀ yh y, passageBlock M yh y = L yh y) (hL : PassageArray L) (cl : Fin q → Cl)
    (hm : ∀ yh y, L yh y *ᵥ Pi.single (cl y) 1 = if yh = y then Pi.single (cl y) 1 else 0) (y : Fin q) :
    Mᴴ *ᵥ Pi.single (cl y, y) 1 = Pi.single (y, cl y) 1 := by
  have hrow : ∀ y', L y y' *ᵥ Pi.single (cl y) 1 = if y' = y then Pi.single (cl y) 1 else 0 := by
    intro y'
    by_cases h : y' = y
    · subst h; rw [hm, if_pos rfl]
    · rw [if_neg h]
      have e := hm y y
      rw [if_pos rfl] at e
      rw [← e, Matrix.mulVec_mulVec, hL.row, if_neg h, Matrix.zero_mulVec]
  funext ⟨y', J'⟩
  have e := congrFun (hrow y') J'
  have herm := congrFun (congrFun (hL.herm y y') J') (cl y)
  rw [Matrix.mulVec_single_one, Matrix.col_apply, conjTranspose_apply]
  rw [conjTranspose_apply] at herm
  have hM : M (cl y, y) (y', J') = L y y' (cl y) J' := by rw [← hb]; rfl
  rw [hM, herm]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at e
  rw [e]
  by_cases h1 : y' = y <;> by_cases h2 : J' = cl y <;> simp [h1, h2, Pi.single_apply, Prod.ext_iff]

variable {period : ℕ} (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

include wide leftDivides rightDivides torsion had in
/-- **Lemma 14.42, the square classes and the right colour, `X = W^{(a)}`**: the passage `c' = (R^𝔻)^*` of
`𝔻` through the right colour wire is carried through the range of the squares into itself, by rigidity at four
legs of `𝔻`. -/
theorem crossing_right_squares
    (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (chordR : ChordRows (blockMatrix D) Q.clR) (chordC : ChordCols (blockMatrix D) Q.clL) (a : ℤ)
    (cop : a.natAbs.Coprime period) (cop' : (a - 2).natAbs.Coprime period)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour site[true] site[true])).Finite)
    (finiteW : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (squareWire D positive lctrl Q).matrices.word (squareWire D positive lctrl Q).matrices.word)).Finite)
    (finiteD : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (Fin.append (classWire D wide leftDivides rightDivides positive torsion had Q).word
        (classWire D wide leftDivides rightDivides positive torsion had Q).word)
        (Fin.append (classWire D wide leftDivides rightDivides positive torsion had Q).word
          (classWire D wide leftDivides rightDivides positive torsion had Q).word))).Finite)
    (periodPositive : 0 < period)
    (fin : CarriedFinite (squareTau D Q a) (passR D periodPositive Q a) (RDmat D Q)ᴴ) :
    carriedPassage (squareTau D Q a) (passR D periodPositive Q a) (RDmat D Q)ᴴ = (RDmat D Q)ᴴ := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  obtain ⟨-, -, -, hR, -, -, -, -, -, matched, -⟩ := Q.squareRange had periodPositive roots chordR chordC a cop cop'
  have spec := squareTau_spec D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordR chordC a
    cop cop' finite
  obtain ⟨hblk, hRDc, hPA, hmat, -, -, hclass⟩ :=
    labelWire_right D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
  have hS : RealisablePassageC (classWireC D wide leftDivides rightDivides positive torsion had Q)
      (controlWire D rctrl).toCharged (RDmat D Q)ᴴ :=
    D.residuePalette.currentCodeMapBank_adjoint lctrl.mirror lctrl.edge lctrl.left lctrl.right lctrl.conjugate
      lctrl.compatible hRDc
  have hg : RealisablePassageC (controlWire D rctrl).toCharged (squareWire D positive lctrl Q)
      (passR D periodPositive Q a) :=
    passR_realisable D positive periodPositive leftDivides rightDivides torsion had lctrl rctrl Q a
  have copyA := classWire_copy D wide leftDivides rightDivides positive torsion had Q rctrl
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period periodPositive torsion
  have onesA := ones_of_copy D _ (StepsClassChannelDatum.classWire_dualChart D wide leftDivides rightDivides
    positive torsion had Q) (StepsClassChannelDatum.classWire_dualWord D wide leftDivides rightDivides positive torsion
      had Q) mirror edges left right copyA
  have copyB := controlWire_copy D rctrl
  have onesB := controlWire_ones_neutral D rctrl
  have bf := squareTau_blocks D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordR chordC a cop
    cop' finite
  have bg := blocksOfArray (passR_block D positive periodPositive torsion Q a) hR
  have lS := isLabelPassage_of_class D hclass
  have hf := spec.2.2.2
  have key := crossing_of_matched (classWire D wide leftDivides rightDivides positive torsion had Q)
    (controlWire D rctrl) (squareWire D positive lctrl Q) mirror edges left right lctrl.conjugate lctrl.compatible
    copyA onesA copyB onesB finiteD hf hg hS bf bg lS
  refine key fin Q.clR (fun y => Pi.single (Q.clR y) 1) (fun y h => by
      have := congrFun h (Q.clR y); simp at this) (fun y a' => block_matched_of_fixed (spec.2.2.1 (Q.clR y)) a')
    (fun y y' => by rw [passR_block D positive periodPositive torsion Q a]; exact Rsq_matched_single D Q a matched y y')
    (fun y => adj_matched hblk hPA Q.clR hmat y)

end SymPlGH.Paper.StepsCrossingSquaresAt
