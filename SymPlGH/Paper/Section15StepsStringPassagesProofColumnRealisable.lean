module

public import SymPlGH.Paper.Section15StepsStringPassagesProofRealisable
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnCharts
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnInduction

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the passages through the mirror strings are realisable

At the charts of the mirror shore, the passage `c_T` of the fine classes of columns through every mirror string `T^p`
returning to `p = γ_𝔩(e_{rsup})` is realisable, and so is its adjoint: the passage through the empty string is the
exchange with the lists cut by `l(p) r(p)`, that through one letter is the passage of the corner wire of the mirror leg
carried by `Θ_b = L_p ⊗ U'_b`, and that through `b b' T` is `λ'^{-2} (Θ ⊗ 1) (c_b c_𝒥' c_{b' T}) (1 ⊗ Θ^*)`.

* `legPass_realisableColumn`, `emptyPass_realisableColumn`, `stringPassAux_realisableColumn`,
  `stringPass_realisableColumn`;
* `stringPass_adjoint_realisableColumn`: the adjoint, in the form of 7g (i) on the other side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder
open Corner (mirrorKindCharts)

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (N : ℕ) (r : Fin (N + 1))

open WordChart

include xfer positive in
theorem listString_wireColumn (T : List Bool) :
    (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString T)).Realisable (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString T)) 1 :=
  (listChart_wire (M := M) xfer positive (listL (N + 1))).tensor_one (legString_wireColumn (M := M) C positive T)

include xfer positive in
theorem listTransfer_wireColumn :
    (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((legAWordColumn D period).tensor (legAWordColumn D period))) 1 :=
  (listChart_wire (M := M) xfer positive (listL (N + 1))).tensor_one
    ((legAWord_wireColumn (D := D) C positive).tensor_one (legAWord_wireColumn (D := D) C positive))

include xfer roots conj keep positive in
/-- **`Θ_b = L_p ⊗ U_b` is realisable**, from `𝒩 ⊗ Y` (or `𝒩 ⊗ Ȳ`) to the string of one letter. -/
theorem legTheta_realisableColumn (b : Bool) :
    (((mirrorKindCharts M).listChart (listL (N + 1))).tensor (cornerWordColumn M b)).Realisable (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString [b]))
      (Corner.legThetaColumn M (N + 1) r b) := by
  have hU := (cornerSource_realisableColumn M xfer roots conj keep positive b).comp
    (toSingleString_realisableColumn M positive b)
  exact (listLeft_place_realisableColumn M xfer roots N r).tensor hU

include xfer roots conj keep positive in
/-- **The passage through the string of one letter is realisable.** -/
theorem legPass_realisableColumn (b : Bool) :
    ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString [b]))).Realisable
      ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString [b])).tensor (shoreFineWires M d).wordR) (Corner.legPassColumn M (N + 1) r b) := by
  have h := Realisable.sandwich (fineWireR_wire xfer d) (legTheta_realisableColumn M xfer roots conj keep positive N r b)
    ((legTheta_realisableColumn M xfer roots conj keep positive N r b).adjoint C conj keep)
    (listCornerPass_realisableColumn M xfer roots conj keep positive d N b)
  unfold Corner.legPassColumn thetaPass
  rw [inv_one, one_smul]
  exact h

include xfer conj keep in
/-- **The exchange of the fine classes of columns with the lists is realisable.** -/
theorem listExchange_realisableColumn :
    ((shoreFineWires M d).wordR.tensor ((mirrorKindCharts M).listChart (listL (N + 1)))).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor (shoreFineWires M d).wordR)
      (coordinateCodeExchange (D := pair.leftSupport) (X := (shoreFamily M).Tup (listL (N + 1)))) := by
  have h := list_exchange_memC M xfer conj keep N
  rw [rightHostAR_currents] at h
  rw [Corner.mirror_listChart, ← cableListChart_eq M (listL (N + 1)), fineWordR_eq M d]
  exact h

include xfer in
/-- **The exchange of the fine classes of columns with the empty string is realisable.** -/
theorem unitExchange_realisableColumn :
    ((shoreFineWires M d).wordR.tensor ((mirrorKindCharts M).legString [])).Realisable
      (((mirrorKindCharts M).legString []).tensor (shoreFineWires M d).wordR)
      (coordinateCodeExchange (D := pair.leftSupport) (X := Unit)) := by
  have hD := fineWireR_wire xfer d
  refine (hD.unitRight_symm.comp hD.unitLeft).of_eq ?_
  ext ⟨u, a⟩ ⟨b, u'⟩
  simp only [Matrix.mul_apply, coordRelabel_apply, coordinateCodeExchange]
  simp only [Equiv.punitProd, Equiv.prodPUnit]
  simp
  change _ = (1 : Matrix ((shoreFineWires M d).SR × Unit) ((shoreFineWires M d).SR × Unit) ℂ) (a, u) (b, u')
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

include xfer roots conj keep positive in
/-- **The passage through the empty string returning to `p` is realisable.** -/
theorem emptyPass_realisableColumn :
    ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
        ((mirrorKindCharts M).legString []))).Realisable
      ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString [])).tensor
        (shoreFineWires M d).wordR) (Corner.emptyPassColumn M (N + 1) r) := by
  have hc := Realisable.successive (listExchange_realisableColumn M xfer conj keep d N)
    (unitExchange_realisableColumn M xfer d) (listChart_wire (M := M) xfer positive (listL (N + 1)))
    (legString_wireColumn (M := M) C positive [])
  have hR := returning_realisableColumn M xfer roots conj keep C positive N r []
  have h := Realisable.sandwich (fineWireR_wire xfer d) hR (hR.adjoint C conj keep) hc
  unfold Corner.emptyPassColumn thetaPass
  rw [inv_one, one_smul]
  exact h

include xfer roots conj keep positive in
/-- **The gluing map `Θ_{b, b' T}` of the first letter to the rest and its adjoint are realisable.** -/
theorem gluingCons_realisableColumn (b b' : Bool) (T : List Bool) :
    (((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString [b])).tensor
          (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
            ((legAWordColumn D period).tensor (legAWordColumn D period)))).tensor
        (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString (b' :: T)))).Realisable
      (((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString (b :: b' :: T)))
      (Corner.gluingConsColumn M (N + 1) r b b' T) :=
  gluing_realisableColumn M xfer roots conj keep positive N r [] b b' T

theorem lamR_sq_invColumn :
    (Corner.lamRColumn pair ^ 2)⁻¹ = ((q ^ 2 : ℕ) : ℂ) / ((pair.leftSupport.card ^ 2 : ℕ) : ℂ) := by
  rw [Corner.lamRColumn]
  push_cast
  rw [mul_pow, mul_inv, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]

include xfer roots conj keep positive in
/-- **The passage through every nonempty string returning to `p` is realisable** (7g (i) on the other side). -/
theorem stringPassAux_realisableColumn : ∀ (T : List Bool) (b : Bool),
    ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
        ((mirrorKindCharts M).legString (b :: T)))).Realisable
      ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString (b :: T))).tensor
        (shoreFineWires M d).wordR) (Corner.stringPassAuxColumn M (N + 1) r b T)
  | [], b => legPass_realisableColumn M xfer roots conj keep positive d N r b
  | b' :: T, b => by
    have ih := stringPassAux_realisableColumn T b'
    have h1 := legPass_realisableColumn M xfer roots conj keep positive d N r b
    have hJ := transferPass_realisableColumn M xfer roots conj keep positive d N r
    have w1 := listString_wireColumn M xfer positive N [b]
    have wJ := listTransfer_wireColumn M xfer positive N
    have w3 := listString_wireColumn M xfer positive N (b' :: T)
    have hc := Realisable.successive (Realisable.successive h1 hJ w1 wJ) ih (w1.tensor_one wJ) w3
    have hΘ := gluingCons_realisableColumn M xfer roots conj keep positive N r b b' T
    have h := Realisable.sandwich (fineWireR_wire xfer d) hΘ (hΘ.adjoint C conj keep) hc
    have hS : pair.leftSupport.card ≠ 0 := (card_leftSupport_pos xfer).ne'
    have scaled := ratio_smul_mem_bank h (n := q ^ 2) (d := pair.leftSupport.card ^ 2)
      (pow_ne_zero 2 positive.ne') (pow_ne_zero 2 hS)
    unfold Corner.stringPassAuxColumn thetaPass
    rw [lamR_sq_invColumn]
    exact scaled

include xfer roots conj keep positive in
/-- **The passage through every string returning to `p` is realisable** (7g (i) on the other side). -/
theorem stringPass_realisableColumn (T : List Bool) :
    ((shoreFineWires M d).wordR.tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
        ((mirrorKindCharts M).legString T))).Realisable
      ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString T)).tensor
        (shoreFineWires M d).wordR) (Corner.stringPassColumn M (N + 1) r T) := by
  cases T with
  | nil => exact emptyPass_realisableColumn M xfer roots conj keep positive d N r
  | cons b T => exact stringPassAux_realisableColumn M xfer roots conj keep positive d N r T b

include xfer roots conj keep positive in
/-- **The adjoint of the passage through every string returning to `p` is realisable**, in the form of 7g (i). -/
theorem stringPass_adjoint_realisableColumn (T : List Bool) :
    ((((mirrorKindCharts M).listChart (listL (N + 1))).tensor ((mirrorKindCharts M).legString T)).tensor
        (Corner.fineColsWord M d)).Realisable
      ((Corner.fineColsWord M d).tensor (((mirrorKindCharts M).listChart (listL (N + 1))).tensor
        ((mirrorKindCharts M).legString T))) (Corner.stringPassColumn M (N + 1) r T)ᴴ :=
  (stringPass_realisableColumn M xfer roots conj keep positive d N r T).adjoint C conj keep

end Shores

end SymPlGH.Paper.Section15Steps
