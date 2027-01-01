module

public import SymPlGH.Paper.Section15StepsShoreChartsGluing
public import SymPlGH.Paper.Section15StepsShoreChartsMembers
public import SymPlGH.Paper.Section15StepsStringPassagesProofInduction

/-!
# Section 15.11, Lemma 15.38 (7g): the passages through the strings are realisable

At the charts of the shores, the passage `c_T` of the fine classes of rows through every string `T^p` returning
to the place is realisable, and so is its adjoint (7g (i)): the passage through the empty string is the exchange
with the lists cut by `l(p) r(p)`, that through one letter is the passage of the corner wire carried by
`Θ_b = L_p ⊗ U_b`, and that through `b b' T` is `λ^{-2} (Θ ⊗ 1) (c_b c_𝒥 c_{b' T}) (1 ⊗ Θ^*)`, each piece being
realisable.

* `Realisable.successive`: the passage through two wires, letter by letter, of two realisable passages;
* `Realisable.sandwich`: `(Θ ⊗ 1) c (1 ⊗ Θ^*)` for realisable `Θ`, `Θ^*` and `c`;
* `legPass_realisable`, `emptyPass_realisable`, `stringPassAux_realisable`, `stringPass_realisable`;
* `stringPass_adjoint_realisable`: the adjoint, in the form of 7g (i).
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

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {D X Y : Type} [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

namespace WordChart

variable {Dw : WordChart R D} {Xw : WordChart R X} {Yw : WordChart R Y}

/-- **The passage through two wires, letter by letter**, of two realisable passages is realisable. -/
theorem Realisable.successive {c1 : Matrix (X × D) (D × X) ℂ} {c2 : Matrix (Y × D) (D × Y) ℂ}
    (h1 : (Dw.tensor Xw).Realisable (Xw.tensor Dw) c1) (h2 : (Dw.tensor Yw).Realisable (Yw.tensor Dw) c2)
    (hX : Xw.Realisable Xw 1) (hY : Yw.Realisable Yw 1) :
    (Dw.tensor (Xw.tensor Yw)).Realisable ((Xw.tensor Yw).tensor Dw) (successiveCarrierPassage c1 c2) :=
  R.currentCodeMapBank_successiveCarrierPassage Dw.iso Xw.iso Yw.iso h1 h2 hX hY

/-- **A passage carried across a realisable map**: `(Θ ⊗ 1) c (1 ⊗ Θ^*)` is realisable when `Θ`, `Θ^*`
and `c` are. -/
theorem Realisable.sandwich {Θ : Matrix Y X ℂ} {c : Matrix (X × D) (D × X) ℂ} (hD : Dw.Realisable Dw 1)
    (hΘ : Xw.Realisable Yw Θ) (hΘa : Yw.Realisable Xw Θᴴ) (hc : (Dw.tensor Xw).Realisable (Xw.tensor Dw) c) :
    (Dw.tensor Yw).Realisable (Yw.tensor Dw)
      ((Θ ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ)) := by
  have h := ((hD.tensor hΘa).comp hc).comp (hΘ.tensor hD)
  rwa [← Matrix.mul_assoc] at h

end WordChart

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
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
theorem listString_wire (T : List Bool) :
    (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T)).Realisable (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T)) 1 :=
  (listChart_wire (M := M) xfer positive (listR (N + 1))).tensor_one (legString_wire (M := M) C positive T)

include xfer positive in
theorem listTransfer_wire :
    (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((legAWord D period).tensor (legAWord D period))).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((legAWord D period).tensor (legAWord D period))) 1 :=
  (listChart_wire (M := M) xfer positive (listR (N + 1))).tensor_one
    ((legAWord_wire (D := D) C positive).tensor_one (legAWord_wire (D := D) C positive))

include xfer roots conj keep positive in
/-- **`Θ_b = L_p ⊗ U_b` is realisable**, from `𝒩 ⊗ Y` (or `𝒩 ⊗ Ȳ`) to the string of one letter. -/
theorem legTheta_realisable (b : Bool) :
    (((shoreKindCharts M).listChart (listR (N + 1))).tensor (cornerWord M b)).Realisable (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString [b]))
      (Corner.legTheta M (N + 1) r b) := by
  have hU := (cornerSource_realisable M xfer roots conj keep positive b).comp
    (toSingleString_realisable M positive b)
  exact (listLeft_place_realisable M xfer roots N r).tensor hU

include xfer roots conj keep positive in
/-- **The passage through the string of one letter is realisable.** -/
theorem legPass_realisable (b : Bool) :
    ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString [b]))).Realisable
      ((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString [b])).tensor (shoreFineWires M d).wordL) (Corner.legPass M (N + 1) r b) := by
  have h := Realisable.sandwich (fineWireL_wire xfer d) (legTheta_realisable M xfer roots conj keep positive N r b)
    ((legTheta_realisable M xfer roots conj keep positive N r b).adjoint C conj keep)
    (listCornerPass_realisable M xfer roots conj keep positive d N b)
  unfold Corner.legPass thetaPass
  rw [inv_one, one_smul]
  exact h

include xfer conj keep in
/-- **The exchange of the fine classes of rows with the lists is realisable.** -/
theorem listExchange_realisable :
    ((shoreFineWires M d).wordL.tensor ((shoreKindCharts M).listChart (listR (N + 1)))).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor (shoreFineWires M d).wordL)
      (coordinateCodeExchange (D := pair.rightSupport) (X := (shoreFamily M).Tup (listR (N + 1)))) := by
  have h := list_exchange_mem M xfer conj keep N
  rw [leftHostAL_currents] at h
  rw [← cableListChart_eq M (listR (N + 1)), fineWordL_eq M d]
  exact h

include xfer in
/-- **The exchange of the fine classes of rows with the empty string is realisable.** -/
theorem unitExchange_realisable :
    ((shoreFineWires M d).wordL.tensor ((shoreKindCharts M).legString [])).Realisable
      (((shoreKindCharts M).legString []).tensor (shoreFineWires M d).wordL)
      (coordinateCodeExchange (D := pair.rightSupport) (X := Unit)) := by
  have hD := fineWireL_wire xfer d
  refine (hD.unitRight_symm.comp hD.unitLeft).of_eq ?_
  ext ⟨u, a⟩ ⟨b, u'⟩
  simp only [Matrix.mul_apply, coordRelabel_apply, coordinateCodeExchange]
  simp only [Equiv.punitProd, Equiv.prodPUnit]
  simp
  change _ = (1 : Matrix ((shoreFineWires M d).SL × Unit) ((shoreFineWires M d).SL × Unit) ℂ) (a, u) (b, u')
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

include xfer roots conj keep positive in
/-- **The passage through the empty string returning to `p` is realisable.** -/
theorem emptyPass_realisable :
    ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
        ((shoreKindCharts M).legString []))).Realisable
      ((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString [])).tensor
        (shoreFineWires M d).wordL) (Corner.emptyPass M (N + 1) r) := by
  have hc := Realisable.successive (listExchange_realisable M xfer conj keep d N)
    (unitExchange_realisable M xfer d) (listChart_wire (M := M) xfer positive (listR (N + 1)))
    (legString_wire (M := M) C positive [])
  have hR := returning_realisable M xfer roots conj keep C positive N r []
  have h := Realisable.sandwich (fineWireL_wire xfer d) hR (hR.adjoint C conj keep) hc
  unfold Corner.emptyPass thetaPass
  rw [inv_one, one_smul]
  exact h

include xfer roots conj keep positive in
/-- **The gluing map `Θ_{b, b' T}` of the first letter to the rest and its adjoint are realisable.** -/
theorem gluingCons_realisable (b b' : Bool) (T : List Bool) :
    (((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString [b])).tensor
          (((shoreKindCharts M).listChart (listR (N + 1))).tensor
            ((legAWord D period).tensor (legAWord D period)))).tensor
        (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString (b' :: T)))).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString (b :: b' :: T)))
      (Corner.gluingCons M (N + 1) r b b' T) :=
  gluing_realisable M xfer roots conj keep positive N r [] b b' T

theorem lamR_sq_inv :
    (Corner.lamR pair ^ 2)⁻¹ = ((q ^ 2 : ℕ) : ℂ) / ((pair.rightSupport.card ^ 2 : ℕ) : ℂ) := by
  rw [Corner.lamR]
  push_cast
  rw [mul_pow, mul_inv, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]

include xfer roots conj keep positive in
/-- **The passage through every nonempty string returning to `p` is realisable** (7g (i)). -/
theorem stringPassAux_realisable : ∀ (T : List Bool) (b : Bool),
    ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
        ((shoreKindCharts M).legString (b :: T)))).Realisable
      ((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString (b :: T))).tensor
        (shoreFineWires M d).wordL) (Corner.stringPassAux M (N + 1) r b T)
  | [], b => legPass_realisable M xfer roots conj keep positive d N r b
  | b' :: T, b => by
    have ih := stringPassAux_realisable T b'
    have h1 := legPass_realisable M xfer roots conj keep positive d N r b
    have hJ := transferPass_realisable M xfer roots conj keep positive d N r
    have w1 := listString_wire M xfer positive N [b]
    have wJ := listTransfer_wire M xfer positive N
    have w3 := listString_wire M xfer positive N (b' :: T)
    have hc := Realisable.successive (Realisable.successive h1 hJ w1 wJ) ih (w1.tensor_one wJ) w3
    have hΘ := gluingCons_realisable M xfer roots conj keep positive N r b b' T
    have h := Realisable.sandwich (fineWireL_wire xfer d) hΘ (hΘ.adjoint C conj keep) hc
    have hS : pair.rightSupport.card ≠ 0 := (card_rightSupport_pos xfer).ne'
    have scaled := ratio_smul_mem_bank h (n := q ^ 2) (d := pair.rightSupport.card ^ 2)
      (pow_ne_zero 2 positive.ne') (pow_ne_zero 2 hS)
    unfold Corner.stringPassAux thetaPass
    rw [lamR_sq_inv]
    exact scaled

include xfer roots conj keep positive in
/-- **The passage through every string returning to `p` is realisable** (7g (i)). -/
theorem stringPass_realisable (T : List Bool) :
    ((shoreFineWires M d).wordL.tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
        ((shoreKindCharts M).legString T))).Realisable
      ((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T)).tensor
        (shoreFineWires M d).wordL) (Corner.stringPass M (N + 1) r T) := by
  cases T with
  | nil => exact emptyPass_realisable M xfer roots conj keep positive d N r
  | cons b T => exact stringPassAux_realisable M xfer roots conj keep positive d N r T b

include xfer roots conj keep positive in
/-- **The adjoint of the passage through every string returning to `p` is realisable**, in the form of 7g (i). -/
theorem stringPass_adjoint_realisable (T : List Bool) :
    ((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString T)).tensor
        (Corner.fineRowsWord M d)).Realisable
      ((Corner.fineRowsWord M d).tensor (((shoreKindCharts M).listChart (listR (N + 1))).tensor
        ((shoreKindCharts M).legString T))) (Corner.stringPass M (N + 1) r T)ᴴ :=
  (stringPass_realisable M xfer roots conj keep positive d N r T).adjoint C conj keep

end Shores

end SymPlGH.Paper.Section15Steps
