module

public import SymPlGH.Paper.Section15PiecesT3_1572CellBridge
public import SymPlGH.Paper.Section15PiecesChartStringDomainCalc

/-!
# Lemma 15.76 ((T3) insertion): the display of (T3) from the transport along `T₁`

* `cutLiftCalc_cast_mem`: the maps of the calculus are kept by a cast of the word of values;
* `insVec_unit_chart_of_transport`: the chart at `e` of the unit of `T₁ T₂` with `x′ = τ(z)` inserted in the gap is
  `(L_e ⊗ 1) T (1_{T₁} ⊗ ch_ẽ(z) ⊗ 1_{T₂})`, from the display of (T2e) and the transport of the unit of `T₂`.

Paper: Lemma 15.76, the proof; Lemma 15.75 (T2e).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **The maps of the calculus are kept by a cast of the word of values.** -/
theorem cutLiftCalc_cast_mem (e : Fin k → ℂ) {X V W : List LO} (h : V = W) {Y : Matrix (LL k W) (LL k X) ℂ}
    (hY : Y ∈ (CL e).maps X W) :
    Y.submatrix (Equiv.cast (congrArg (fun T => LL k T) h)) id ∈ (CL e).maps X V := by
  subst h
  exact hY

/-- **The display of (T3) from the transport along `T₁`** (Lemma 15.76, the proof): for a reading `τ` of the calculus at
`ẽ` in that at `e` respecting products over `𝒩` and carrying the cut unit of `𝖠₀` on the word of `T₂` at `ẽ` to that at
`e`, a map `b_z` at `ẽ` from the unit into the word of `T_I`, and `x′ = τ(b_z)` read at the unit: if the chart of
`T` takes the same value on `one₁ ⊗_𝒩 X` and `u₁ ⊗_𝒩 X`, the display of (T2e) holds for `T₁` and the string `T_I T₂`,
and the chart at `ẽ` of `b_z ⊗_𝒩 u₂`, placed after `T₁`, is that of `ch_ẽ(z) ⊗ 1_{T₂}`, then the chart at `e` of the
unit of `T₁ T₂` with `x′` inserted in the gap is `(L_e ⊗ 1) T (1_{T₁} ⊗ ch_ẽ(z) ⊗ 1_{T₂})`. -/
theorem insVec_unit_chart_of_transport (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (T₁ TI T₂ : List (Cs.X pieceSort)) (e et : Fin k → ℂ) (z : LL k (zw TI.length) → ℂ)
    (hee : regAlgProd (frobRegAlg R) e e = e) (hcen : RegAlgCentral (frobRegAlg R) e)
    (hCe : ∀ W : List LO, Rt W e = Lf W e)
    (heet : regAlgProd (frobRegAlg R) et et = et) (hcet : RegAlgCentral (frobRegAlg R) et)
    (hCet : ∀ W : List LO, Rt W et = Lf W et)
    (τ : ∀ U U' : List LO, Matrix (LL k U') (LL k U) ℂ →ₗ[ℂ] Matrix (LL k U') (LL k U) ℂ)
    (hτmem : ∀ (U U' : List LO) (h : Matrix (LL k U') (LL k U) ℂ), h ∈ (CL et).maps U U' →
      τ U U' h ∈ (CL e).maps U U')
    (hτprod : ∀ (U U' V V' : List LO) (f₁ : Matrix (LL k U') (LL k U) ℂ) (f₂ : Matrix (LL k V') (LL k V) ℂ),
      f₁ ∈ (CL et).maps U U' → f₂ ∈ (CL et).maps V V' →
      τ (U ++ V) (U' ++ V') (LWP f₁ f₂) = LWP (τ U U' f₁) (τ V V' f₂))
    (bz : Matrix (LL k (zw TI.length)) (LL k []) ℂ) (hbz : bz ∈ (CL et).maps [] (zw TI.length))
    (hbu : Lf (zw T₂.length) et * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)) ∈
      (CL et).maps [] (zw T₂.length))
    (hue : Lf (zw T₂.length) e * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)) ∈
      (CL e).maps [] (zw T₂.length))
    (hτu : τ [] (zw T₂.length) (Lf (zw T₂.length) et * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length))) =
      Lf (zw T₂.length) e * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))
    (har : ∀ w, vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)) * Rt [] w =
      Rt (zw T₁.length) w * vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
    (one₁ : LL k (zw T₁.length) → ℂ)
    (hone : ∀ X : Matrix (LL k (zw (TI ++ T₂).length)) (LL k []) ℂ,
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
          (mapUnitVec M xfer roots conj keep positive d lxfer hpc R ((LWP (vc (zw T₁.length) one₁) X).submatrix
            (Equiv.cast (congrArg (fun U => LL k U)
              (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id)) =
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
          (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
            ((LWP (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length))) X).submatrix
              (Equiv.cast (congrArg (fun U => LL k U)
                (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id)))
    (hc : ∀ X ∈ (CL e).maps [] (zw (TI ++ T₂).length), ∀ b ∈ (CL et).maps [] (zw (TI ++ T₂).length),
      τ [] (zw (TI ++ T₂).length) b = X →
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
            (mapUnitVec M xfer roots conj keep positive d lxfer hpc R ((LWP (vc (zw T₁.length) one₁) X).submatrix
              (Equiv.cast (congrArg (fun U => LL k U)
                (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id)) =
          (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
              (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
            oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
              (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et (TI ++ T₂)
                (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
            pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)))
    (htail : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et (TI ++ T₂)
            (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
              ((LWP bz (Lf (zw T₂.length) et * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
                (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id))) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          ((pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z ⊗ₖ
            (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)).submatrix
              (numSplit TI T₂) (numSplit TI T₂))) :
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (Su u (T₁ ++ T₂).length))
          (mapUnitVec M xfer roots conj keep positive d lxfer hpc R (τ [] (zw TI.length) bz))) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI TI T₂
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z) := by
  set x' := mapUnitVec M xfer roots conj keep positive d lxfer hpc R (τ [] (zw TI.length) bz)
  have hτbz := hτmem _ _ bz hbz
  have hvx : vc (zw TI.length) x' = τ [] (zw TI.length) bz :=
    vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hcen hτbz
  have hxr : ∀ w, vc (zw TI.length) x' * Rt [] w = Rt (zw TI.length) w * vc (zw TI.length) x' := by
    intro w
    rw [hvx]
    exact cutLiftCalc_comm_wordRight M xfer roots conj keep positive d lxfer hpc hper R hτbz w
  have hxe : Lf (zw TI.length) e * vc (zw TI.length) x' = vc (zw TI.length) x' := by
    rw [hvx]
    exact cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hee hτbz
  have hb := cutLiftCalc_cast_mem M xfer roots conj keep positive d lxfer hpc R hper et
    (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂)
    (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R heet hcet hCet hbz hbu)
  have hX0 : LWP (vc (zw TI.length) x') (Lf (zw T₂.length) e *
      vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length))) ∈ (CL e).maps ([] ++ []) (zw TI.length ++ zw T₂.length) := by
    rw [hvx]
    exact cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hee hcen hCe hτbz hue
  rw [liftWordProd_vecCol_cut M xfer roots conj keep positive d lxfer hpc R e x' _ hxr hxe] at hX0
  have hX := cutLiftCalc_cast_mem M xfer roots conj keep positive d lxfer hpc R hper e
    (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂) hX0
  have hτb := transport_vecCol_unit M xfer roots conj keep positive d lxfer hpc R u TI T₂ e τ bz
    (Lf (zw T₂.length) et * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))
    (hτprod [] (zw TI.length) [] (zw T₂.length) _ _ hbz hbu) x' hvx.symm hτu hxr hxe
  exact insVec_unit_chart_of_display M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ e et z x' one₁ _ har
    (hone _) (hc _ hX _ hb hτb) htail

end SymPlGH.Paper.Section15Steps
