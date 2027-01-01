module

public import SymPlGH.Paper.Section15StepsColumnsEdge
public import SymPlGH.Paper.Section15StepsShoreChartsCable
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreMirrorMembers

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.39 (7h): the mirror legs as wires, and the edge as a realisable map

The mirror legs `V_(R,-1)` and `V_(R,1)` are the right letters of the grades `1` and `period - 1`, read by the pins of
the right colours; with the coarse label wires on legs of degree zero they form the wires of Part D of the mirror
shore (`mirrorKindCharts`). The edge `H : V_(R,-1) → V` and its conjugate `H̄ : V_(R,1) → Vᵛ` are realisable, hence so
is the edge on every string, and a realisable passage of the fine classes of columns through a mirror string with lists
adjoined is carried by the edge to a realisable passage through `𝒩 ⊗ T` (Lemma 15.39, the paragraph on the fine classes
of columns).

* `mirror_legMate`: the passage through `V_(R,1)` is the mate of the passage through `V_(R,-1)`;
* `mirrorKindCharts`: the wires of Part D on the mirror legs;
* `coreLeg`, `coreStr`, `edgeStr_eq_smul`: the edge without its scale, `F_T = q^(-|T|/2) H_T`;
* `coreLeg_realisable`, `coreStr_realisable`: the edge on a letter and on a string is realisable;
* `carryPass_realisable`: the edge carries a realisable passage of the fine classes of columns through a mirror string
  to a realisable passage through the string, the field `realR` of a wire that the fine classes pass.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The passage through `V_(R,1)` is the mate of the passage through `V_(R,-1)`**, read off the cup of the mirror
leg. -/
theorem mirror_legMate (s : Bool) : M.Rv.pass s = SymPlGH.Paper.StepsDualYB.mate (M.R1.pass s) := by
  refine mate_of_cup (M.R1.magic s) fun a b => ?_
  have h := M.cupR_hom s a b
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at h
  rw [show passageBlock ((CodeFamily.Carrier.unitC (outerCodeFamily _ _ M.hL M.hR)).pass s) a b =
    if a = b then 1 else 0 from coordinateCodeExchange_block a b] at h
  have hU : ∀ p : Fin q × Fin q,
      (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ : Matrix (Fin q × Fin q) Unit ℂ)
        p () = if p.1 = p.2 then 1 else 0 := by
    rintro ⟨u, w⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · by_cases huw : u = w
      · subst huw; simp [coordinateCopy, CodeFamily.Carrier.onesRow]
      · simp [coordinateCopy, CodeFamily.Carrier.onesRow, Prod.ext_iff, huw, Ne.symm huw]
    · intro c _ hc
      simp [coordinateCopy, Prod.ext_iff, Ne.symm hc]
    · simp
  ext x y
  have e := congrFun (congrFun h (x, y)) ()
  have lhs : ((∑ h, passageBlock (M.R1.pass s) h b ⊗ₖ passageBlock (M.Rv.pass s) a h) *
      (coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ) :
        Matrix (Fin q × Fin q) Unit ℂ) (x, y) () =
      ∑ h, ∑ z, passageBlock (M.R1.pass s) h b x z * passageBlock (M.Rv.pass s) a h y z := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hU, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [lhs] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [e]
  by_cases hab : a = b
  · simp [hab, hU, Matrix.one_apply]
  · simp [hab, hU]

/-- **The wires of Part D of the mirror shore**: the coarse label wires of rows and of columns on the legs of degree
zero, as at the shores, and the mirror leg `V_(R,-1)` (`true`) and its dual `V_(R,1)` (`false`), the right letters of
the grades `1` and `period - 1` read by the pins of the right colours. -/
def mirrorKindCharts : KindCharts (FramedCyclicPresentation.localPalette D period) (OF) q where
  kindSide := (shoreKindCharts M).kindSide
  kindCurrent := (shoreKindCharts M).kindCurrent
  kindChart := (shoreKindCharts M).kindChart
  kindIso := (shoreKindCharts M).kindIso
  legSide _ := true
  legCurrent b := Bool.rec
    (PlacedMaskedHadamardForm.rightCyclicCharge (FramedCyclicPresentation.localPalette D period) (period - 1))
    (PlacedMaskedHadamardForm.rightCyclicCharge (FramedCyclicPresentation.localPalette D period) 1) b
  legChart _ := physicalPinChart (controlEmbedding q q)
  legIso _ := physicalPinChart_isometry _
  legCarrier := mirrorLeg M
  legMate s := mirror_legMate M s

/-- The list wire of the mirror shore is the list wire of the shores. -/
theorem mirror_listChart {N : ℕ} (sort : Fin N → Bool) :
    (mirrorKindCharts M).listChart sort = (shoreKindCharts M).listChart sort := rfl

/-- The passage of the coarse label wires through a mirror string is `mirrorStr`. -/
theorem mirror_strCarrier : ∀ T : List Bool, (mirrorKindCharts M).strCarrier T = mirrorStr M T
  | [] => rfl
  | b :: T => by
      change (mirrorLeg M b).tensor ((mirrorKindCharts M).strCarrier T) = (mirrorLeg M b).tensor (mirrorStr M T)
      rw [mirror_strCarrier T]

/-- **The mirror leg is the right letter of its grade**, read by its pin chart. -/
theorem mirrorLegWord_eq_pin (b : Bool) :
    (mirrorKindCharts M).legWord b =
      ⟨len (rightWord D period (if b then 1 else period - 1)), shores (rightWord D period (if b then 1 else period - 1)),
        currents (rightWord D period (if b then 1 else period - 1)),
        wordPinChart (rightWord D period (if b then 1 else period - 1)), wordPinChart_iso _⟩ := by
  cases b <;> rfl

/-! ### The edge without its scale -/

/-- **The edge on a letter without its scale**: `H` on `V`, `H̄` on `Vᵛ`. -/
def coreLeg (D : FramedProductData P R₀) (b : Bool) : Matrix (Fin q) (Fin q) ℂ :=
  Bool.rec ((core D.presentation).map star) (core D.presentation) b

/-- **The edge on a string without its scale.** -/
def coreStr (D : FramedProductData P R₀) : (T : List Bool) → Matrix (strType q T) (strType q T) ℂ
  | [] => 1
  | b :: T => coreLeg D b ⊗ₖ coreStr D T

theorem edgeLeg_eq_smul (b : Bool) : edgeLeg (q := q) D b = hadamardClassScale (Fin q) • coreLeg D b := by
  cases b
  · change (hadamardClassScale (Fin q) • core D.presentation).map star = _
    rw [smul_map_star, hadamardClassScale_adjoint]
    rfl
  · rfl

/-- **The edge on a string is `q^(-|T|/2)` times the edge without its scale.** -/
theorem edgeStr_eq_smul : ∀ T : List Bool,
    edgeStr (q := q) D T = hadamardClassScale (Fin q) ^ T.length • coreStr D T
  | [] => by simp [edgeStr, coreStr]
  | b :: T => by
      change edgeLeg D b ⊗ₖ edgeStr D T = hadamardClassScale (Fin q) ^ (T.length + 1) •
        (coreLeg D b ⊗ₖ coreStr D T)
      rw [edgeLeg_eq_smul, edgeStr_eq_smul T, smul_kronecker, kronecker_smul, smul_smul, pow_succ, mul_comm]

/-! ### The edge is realisable -/

variable [NeZero period]

/-- **The edge on a letter is realisable**, from the mirror leg to the leg: the source `H` on `V_(R,-1)`, and on
`V_(R,1)` the adjoint of the transposed source `Hᵀ : Vᵛ → V_(R,1)`. -/
theorem coreLeg_realisable (Cy : FramedCyclicPresentation D period)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) : ((mirrorKindCharts M).legWord b).Realisable ((shoreKindCharts M).legWord b) (coreLeg D b) := by
  rw [mirrorLegWord_eq_pin, legWord_eq_pin]
  cases b
  · have h := WordChart.Realisable.adjoint (A := ⟨_, _, _, _, wordPinChart_iso (leftWord D period (period - 1))⟩)
      (B := ⟨_, _, _, _, wordPinChart_iso (rightWord D period (period - 1))⟩) Cy conj keep
      (mirrorSourceT_mem D period Cy conj keep)
    have e : ((core D.presentation)ᵀ)ᴴ = (core D.presentation).map star := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [e] at h
    exact h
  · exact mirrorSource_mem D period

/-- **The edge on a string without its scale is realisable**, from the mirror string to the string of legs. -/
theorem coreStr_realisable (Cy : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    ∀ T : List Bool, ((mirrorKindCharts M).legString T).Realisable ((shoreKindCharts M).legString T) (coreStr D T)
  | [] => legString_wire (M := M) Cy positive []
  | b :: T => (coreLeg_realisable M Cy conj keep b).tensor (coreStr_realisable Cy positive conj keep T)

/-- `q^(-|T|)` is the square of the scale of the edge on a string. -/
theorem scale_pow_sq (n : ℕ) :
    star (hadamardClassScale (Fin q) ^ n) * hadamardClassScale (Fin q) ^ n = ((q : ℂ)⁻¹) ^ n := by
  rw [star_pow, hadamardClassScale_adjoint, ← mul_pow, hadamardClassScale_mul_self, Fintype.card_fin]

/-- **The edge carries a realisable passage of the fine classes of columns through a mirror string** with lists
adjoined to a realisable passage through the string `𝒩 ⊗ T` (the field `realR` of a wire that the fine classes
pass). -/
theorem carryPass_realisable (Cy : FramedCyclicPresentation D period) (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
    (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X charts.right charts.left)
    {N : ℕ} (sort : Fin N → Bool) (T : List Bool)
    {c : Matrix (((OF).Tup sort × strType q T) × (shoreFineWires M d).SR)
      ((shoreFineWires M d).SR × ((OF).Tup sort × strType q T)) ℂ}
    (hc : (((mirrorKindCharts M).listChart sort).tensor ((mirrorKindCharts M).legString T)).tensor
      (shoreFineWires M d).wordR |>.Realisable
        ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart sort).tensor
          ((mirrorKindCharts M).legString T))) cᴴ) :
    (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString T)).tensor
      (shoreFineWires M d).wordR |>.Realisable
        ((shoreFineWires M d).wordR.tensor (((shoreKindCharts M).listChart sort).tensor
          ((shoreKindCharts M).legString T))) (carryPass (edgeList M sort T) c)ᴴ := by
  have hS := coreStr_realisable M Cy positive conj keep T
  have hSa := WordChart.Realisable.adjoint Cy conj keep hS
  have hlist := listChart_wire (M := M) xfer positive sort
  have hfine := fineWireR_wire xfer d
  have hin := (hlist.tensor hSa).tensor hfine
  have hout := hfine.tensor (hlist.tensor hS)
  have hcomp := (hin.comp hc).comp hout
  have hq : (q : D.presentation.field.K) ≠ 0 := by
    intro h
    have e := congrArg D.presentation.field.complexEmbedding h
    rw [map_natCast, map_zero] at e
    exact positive.ne' (by exact_mod_cast e)
  have hsm := hcomp.smul (t := ((q : D.presentation.field.K)⁻¹) ^ T.length) (pow_ne_zero _ (inv_ne_zero hq))
  convert hsm using 1
  rw [map_pow, map_inv₀, map_natCast, ← scale_pow_sq]
  simp only [carryPass, edgeList, edgeStr_eq_smul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, conjTranspose_smul, kronecker_smul, smul_kronecker, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  rw [star_mul', star_star, mul_comm]

end Corner

end SymPlGH.Paper.Section15Steps
