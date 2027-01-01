module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyAssoc
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapFix
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinIdent
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.PinCutCaps
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transports of the cut caps of the wire of all the shores (Lemmas 15.16 and 15.17)

Section 15 (the comparison with the genuine bimodule dual inserts one cup and contracts by the other cap;
`End(V) = V ⊗ Vᵛ`, the left action of the positions), Lemma 15.16 (the pins of the points of positive rank in a word of
`V` and `Vᵛ`), Lemma 15.17 (the transport to the openings of the base words).

On the words of all the shores at the cell (`CellCopyTransport`), with `T` the transport to the openings of the base
words, `c` the passage of the reference past the carrier of `V`, and `cup` the matrix of the cup of `V`:

* `copyCapAdj_hom`, `copy_extHom_capAdj`, `copyTransportE_capAdj`: **the adjoint of the cap of the wire is the opened
  cup**, `T(cap†) = 1 ⊗ cup`;
* `copyTransportE_leftUnitor_hom`, `copyTransportE_unitLeft_apply`: a cut `z` of the unit acting on the left of a word
  transports to `T z` beside the identity;
* `copyTransportE_pinCap`: **the adjoint cap of `W Wᵛ` cut in the middle by `z` transports to the left tensor rule
  of `T z ⊗ 1` applied to the cup**, `T(pinCap z) = ltensor_c (T z ⊗ 1) (1 ⊗ cup)`;
* `copyTransportE_pinCaps_cons`: the tensor product of the cut caps of a list transports by the tensor rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section WordTransportUnit

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (Rs : F.SlotResolution sort k)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pc : ∀ a, F.Carrier (Yl a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort Rs.ι) Rs.unitCol
    (F.compPass (Fine.wordCar Pc w) sort Rs.ι) ((1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ))

/-- **The opening of a natural map from the empty word to a word of two letters, read through the comparisons of
the readings with the openings, transports to itself**, `1 ⊗ g`. -/
theorem wmat_wordTransport_unit_letters {a b : L}
    {g : Matrix (Fine.wordTy Yl (.tensor (.letter a) (.letter b))) (Fine.wordTy Yl .empty) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar Pc .empty) (Fine.wordCar Pc (.tensor (.letter a) (.letter b))) g) :
    OpenedCarrierData.wmat (Fine.wordTransport Rs (corner_one Rs) (one_mem_refAlg' Rs) Pc pass
      (u := .empty) (v := .tensor (.letter a) (.letter b))
      ((unitCarrierIso Rs (corner_one Rs) (one_mem_refAlg' Rs) (passesCarrier_unitC Rs (corner_one Rs)
          (one_mem_refAlg' Rs))).hom ≫
        Fine.wordHom Rs (corner_one Rs) (one_mem_refAlg' Rs) Pc pass hg ≫
        (Fine.wordTensorIso Rs (corner_one Rs) (one_mem_refAlg' Rs) Pc pass (.letter a) (.letter b)).inv)) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g := by
  rw [← wordIso_letters_inv Rs (corner_one Rs) (one_mem_refAlg' Rs) Pc pass a b]
  exact (congrArg OpenedCarrierData.wmat (wordTransport_wordIso_conj Rs (corner_one Rs) (one_mem_refAlg' Rs) Pc pass
    (u := .empty) _)).trans rfl

end WordTransportUnit

section CutCapMats

open Matrix
open scoped Kronecker

variable {K W Z Y' : Type} [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
  [Fintype Y'] [DecidableEq Y']

/-- **A cut of the unit on the left of a word, as matrices**: the unitors around the right tensor rule of the cut
are the cut beside the identity. -/
theorem unitLeft_mats (G : Matrix (K × Unit) (K × Unit) ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ Carrier.leftUnitorMat W) * Fine.rtensorMat G W *
        ((1 : Matrix K K ℂ) ⊗ₖ Carrier.leftUnitorMat W)ᴴ =
      (Matrix.of fun t t₀ => G (t, ()) (t₀, ())) ⊗ₖ (1 : Matrix W W ℂ) := by
  ext ⟨t, y⟩ ⟨t₀, y₀⟩
  simp only [Carrier.leftUnitorMat, Fine.rtensorMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one,
    star_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton]
  by_cases h : y = y₀
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The right unitor beside the identity after the cut beside the identity drops the unit. -/
theorem rightUnitor_cut_mats (G : Matrix K K ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ Carrier.rightUnitorMat Y')ᴴ * (G ⊗ₖ (1 : Matrix Y' Y' ℂ)) =
      (G ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix ((Equiv.refl K).prodCongr (Equiv.prodPUnit Y'))
        ((Equiv.refl K).prodCongr (Equiv.refl Y')) := by
  ext ⟨t, y, u⟩ ⟨t₀, y₀⟩
  simp only [Carrier.rightUnitorMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one,
    star_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id, Equiv.prodPUnit_apply]
  by_cases h : y = y₀
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The cut cap, as matrices**: the left tensor rules of the right unitor and of the cut beside the identity,
applied to the cup, are the cut applied to the cup with the unit of the last letter dropped. -/
theorem pinCap_mats (c : Matrix (Z × K) (K × Z) ℂ) (hc : c * cᴴ = 1) (G : Matrix K K ℂ)
    (cup : Matrix (Z × Y') Unit ℂ) :
    ltensorMat c (((1 : Matrix K K ℂ) ⊗ₖ Carrier.rightUnitorMat Y')ᴴ) *
        ltensorMat c (G ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ cup) =
      (ltensorMat c (G ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ cup)).submatrix
        (Prod.map id (Prod.map id Prod.fst)) id := by
  rw [← ltensorMat_mul _ hc, rightUnitor_cut_mats, ltensorMat_submatrix_words]
  ext ⟨t, y, y', u⟩ ⟨t₀, u₀⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    Equiv.prodPUnit_apply, Prod.map_id]

/-- The entries at the unit of a product of two matrices beside the unit. -/
theorem unitEntries_kron_mul (A B : Matrix K K ℂ) (T : Matrix (K × Unit) (K × Unit) ℂ)
    (h : T = (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (B ⊗ₖ (1 : Matrix Unit Unit ℂ))) :
    (Matrix.of fun t t₀ => T (t, ()) (t₀, ())) = A * B := by
  subst h
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext t t₀
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

end CutCapMats

section FamPositions

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {O : OuterOpening S.outer} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg}
  {pDL : CPass O.res V M.DL} {pAR : CPass O.res V M.AR} {pL1 : CPass O.res V M.L1}
  {pLv : CPass O.res V M.Lv} {pAL : CPass O.res V M.AL} {pR1 : CPass O.res V M.R1}
  {pRv : CPass O.res V M.Rv} {pDR : CPass O.res V M.DR} {positive : 0 < q}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1))}

/-- The left position of a slot on the words with the projection letters reads as the left position. -/
theorem famExt_zL_hom (c₀ : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (l : Fin (M.outerFamily.slotCount O.sort false)) :
    ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).zL l).hom =
      M.leftPosS O hV l := by
  change 𝟙 _ ≫ M.leftPosS O hV l ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The right position of a slot on the words with the projection letters reads as the right position. -/
theorem famExt_zR_hom (c₀ : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
    (r : Fin (M.outerFamily.slotCount O.sort true)) :
    ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).zR r).hom =
      M.rightPosS O hV r := by
  change 𝟙 _ ≫ M.rightPosS O hV r ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end FamPositions

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl

set_option hygiene false in
local notation "FEDagY" => ReadWords.dagger (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv)).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))

open scoped Notation.JRY Notation.FVY_UY Notation.CoevY

set_option hygiene false in
local notation "passY" => Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY)
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR))

set_option hygiene false in
local notation "YV" => Fine.wordTy (YB) (Word.letter (Sum.inl ShoreCharged.V))

set_option hygiene false in
local notation "YVd" => Fine.wordTy (YB) (Word.letter (Sum.inl ShoreCharged.Vd))

set_option hygiene false in
local notation "cVY" => S.outer.compPass (Fine.wordCar (PcY) ((FBWY) ((FExtY).letter false))) Y.O.sort Y.O.res.ι

set_option hygiene false in
local notation "YW" => Fine.wordTy (YB) ((FBWY) ((FExtY).letter false))

set_option hygiene false in
local notation "YWd" => Fine.wordTy (YB) ((FBWY) ((FExtY).letter true))

/-- **The cup of `V`**: the copy of the points of `V`, a vector of `V ⊗ Vᵛ`. -/
abbrev copyCoevMat : Matrix (Fin q × Fin q) Unit ℂ := coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ

/-! ### The adjoint cap of the wire -/

/-- **The adjoint of the cap of the wire of all the shores is the opened cup read through the unitary comparison of
the dual.** -/
theorem copyCapAdj_hom : ((FEDagY).adjoint (FExtY).cap).hom =
    (CoevY) ≫ ((FVY) ◁ BimCat.bimMonoidalDagger.adjoint (UY)) :=
  capAdj_of_adjoint_eq BimCat.bimMonoidalDagger rfl (sideWire_cap_eq Y.M.leftSide Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv))

/-- **The adjoint of the cap of the wire of all the shores transported to the base words is the opened cup**
(Section 15). -/
theorem copy_extHom_capAdj : ReadWords.extHom (fun a => ((FRngY) a).j) ((FEDagY).adjoint (FExtY).cap) =
    (InducedCategory.homMk (CoevY) : @Quiver.Hom (ReadWords.Words (JRY)) _ Word.empty
      (Word.tensor (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)))) := by
  have hu : BimCat.bimMonoidalDagger.adjoint (UY) ≫ (UY) = 𝟙 _ :=
    dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply InducedCategory.hom_ext
  exact transport_wireCap BimCat.bimMonoidalDagger _ (CoevY) (UY) (copyCapAdj_hom Y) hu

/-- **The adjoint of the cap of the wire of all the shores transports to the opening of the cup**, `1 ⊗ cup`. -/
theorem copyTransportE_capAdj : copyTransportE Y ((FEDagY).adjoint (FExtY).cap) =
    (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ copyCoevMat (q := q) :=
  (copyTransportE_eq_of_extHom Y (copy_extHom_capAdj Y)).trans
    (wmat_wordTransport_unit_letters Y.O.res (PcY) _ (a := Sum.inl ShoreCharged.V) (b := Sum.inl ShoreCharged.Vd)
      Y.M.cup_hom)

/-! ### Cuts of the unit -/

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem copy_adjoint_leftUnitor_inv (u : FEWY) : (FEDagY).adjoint (λ_ u).inv = (λ_ u).hom :=
  ((congrArg (FEDagY).adjoint ((FEDagY).adjoint_leftUnitor u)).symm).trans ((FEDagY).adjoint_adjoint _)

/-- **The transport of the left unitor**: the left unitor matrix beside the identity of the reference. -/
theorem copyTransportE_leftUnitor_hom {u : FEWY} (hu : (FJCY) u) :
    copyTransportE Y (λ_ u).hom = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      Carrier.leftUnitorMat (Fine.wordTy (YB) ((FBWY) u)) :=
  (congrArg (copyTransportE Y) (copy_adjoint_leftUnitor_inv Y u)).symm.trans
    ((copyTransportE_adjoint Y (λ_ u).inv).trans ((congrArg Matrix.conjTranspose
      (copyTransportE_leftUnitor_inv Y hu)).trans (Matrix.conjTranspose_conjTranspose _)))

/-- The reading of a cut of the unit on the reference. -/
def copyCutMat (z : 𝟙_ (FEWY) ⟶ 𝟙_ (FEWY)) : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ :=
  Matrix.of fun t t₀ => copyTransportE Y z (t, ()) (t₀, ())

/-- **A cut of the unit acting on the left of a word transports to the cut beside the identity of the word.** -/
theorem copyTransportE_unitLeft (z : 𝟙_ (FEWY) ⟶ 𝟙_ (FEWY)) {u : FEWY} (hu : (FJCY) u) :
    copyTransportE Y (unitLeft z u) =
      copyCutMat Y z ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((FBWY) u)) (Fine.wordTy (YB) ((FBWY) u)) ℂ) := by
  have e : copyTransportE Y (unitLeft z u) = copyTransportE Y ((λ_ u).inv ≫ (z ▷ u) ≫ (λ_ u).hom) := rfl
  exact e.trans ((copyTransportE_comp Y (λ_ u).inv ((z ▷ u) ≫ (λ_ u).hom)).trans ((congrArg₂ (· * ·)
    ((copyTransportE_comp Y (z ▷ u) (λ_ u).hom).trans (congrArg₂ (· * ·) (copyTransportE_leftUnitor_hom Y hu)
      (copyTransportE_whiskerRight Y hu z))) (copyTransportE_leftUnitor_inv Y hu)).trans
    (unitLeft_mats (copyTransportE Y z))))

/-! ### The cut caps -/

set_option maxHeartbeats 12000000 in
/-- **The adjoint cap of `W Wᵛ` cut in the middle by a cut `z` of the unit transports to the left tensor rule of the
cut beside the identity of `Vᵛ`, applied to the opened cup** (Lemma 15.16):
`T(pinCap z) = ltensor_c (T z ⊗ 1) (1 ⊗ cup)`, with `c` the passage of the reference past the carrier of `V`. -/
theorem copyTransportE_pinCap (z : 𝟙_ (FEWY) ⟶ 𝟙_ (FEWY)) :
    copyTransportE Y ((FExtY).pinCap z) =
      (ltensorMat (cVY) (copyCutMat Y z ⊗ₖ (1 : Matrix (YWd) (YWd) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (show Matrix ((YW) × (YWd)) Unit ℂ from copyCoevMat (q := q)))).submatrix
        (Prod.map id (Prod.map id Prod.fst)) id := by
  have hW : (FJCY) ((FExtY).letter false) := copy_letter_coiso Y false
  have hWd : (FJCY) ((FExtY).letter true) := copy_letter_coiso Y true
  have hc : (cVY) * (cVY)ᴴ = 1 :=
    (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) ((FBWY) ((FExtY).letter false)))).2
  have e : (FExtY).pinCap z = (FEDagY).adjoint (FExtY).cap ≫
      (((FExtY).letter false ◁ unitLeft z ((FExtY).letter true)) ≫
        ((FExtY).letter false ◁ (ρ_ ((FExtY).letter true)).inv)) := rfl
  have c1 := copyTransportE_comp Y ((FEDagY).adjoint (FExtY).cap)
    (((FExtY).letter false ◁ unitLeft z ((FExtY).letter true)) ≫
      ((FExtY).letter false ◁ (ρ_ ((FExtY).letter true)).inv))
  have c2 := copyTransportE_comp Y ((FExtY).letter false ◁ unitLeft z ((FExtY).letter true))
    ((FExtY).letter false ◁ (ρ_ ((FExtY).letter true)).inv)
  have w1 := copyTransportE_whiskerLeft Y hW (unitLeft z ((FExtY).letter true))
  have w2 := copyTransportE_whiskerLeft Y hW (ρ_ ((FExtY).letter true)).inv
  exact ((congrArg (copyTransportE Y) e).trans (c1.trans (congrArg₂ (· * ·) (c2.trans (congrArg₂ (· * ·)
      (w2.trans ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).letter false)))
        (copyTransportE_rightUnitor_inv Y hWd)).trans (ltensor_eq_ltensorMat Y _ _)))
      (w1.trans ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).letter false)))
        (copyTransportE_unitLeft Y z hWd)).trans (ltensor_eq_ltensorMat Y _ _)))))
      (copyTransportE_capAdj Y)))).trans
    (pinCap_mats (cVY) hc (copyCutMat Y z) _)

set_option maxHeartbeats 4000000 in
/-- **The transported cut cap** (`copyTransportE_pinCap`) on the coordinates `Fin q` of `V` and `Vᵛ`, with the
passage of the reference past `V = L1`. -/
theorem copyTransportE_pinCap_std (z : 𝟙_ (FEWY) ⟶ 𝟙_ (FEWY)) :
    copyTransportE Y ((FExtY).pinCap z) =
      (ltensorMat ((outerCodeFamily _ _ Y.M.hL Y.M.hR).compPass Y.M.L1 Y.O.sort Y.O.res.ι)
          (copyCutMat Y z ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ copyCoevMat (q := q))).submatrix
        (fun r : Fin Y.O.k × (Fin q × (Fin q × Unit)) => (r.1, (r.2.1, r.2.2.1))) id :=
  copyTransportE_pinCap Y z

/-- The coordinates of the word `W Wᵛ` are `Fin q × (Fin q × Unit)`. -/
theorem copy_pairWordTy :
    Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj [false, true])) = (Fin q × (Fin q × Unit)) := rfl

/-- The cup of `V` is the coevaluation vector `Σ_y e_y ⊗ e_y`. -/
theorem copyCoevMat_eq : copyCoevMat (q := q) = Matrix.of fun y _ => if y.1 = y.2 then 1 else 0 := by
  ext ⟨y, y'⟩ u
  simp only [copyCoevMat, coordinateCopy, Carrier.onesRow, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_one, mul_one, Prod.mk.injEq]
  by_cases h : y = y'
  · subst h; simp
  · simp [h, Ne.symm h]

/-! ### The positions -/

/-- **The left position of a slot transports to the left action of the position of the left reference point.** -/
theorem copyTransportE_zL (l : Fin (FExtY).hL) :
    copyTransportE Y ((FExtY).zL l) = ((Y.O.position (s := false) S.charts.left.referenceClass
      (S.outer.slotAt Y.O.sort false l) : Y.O.res.refAlg) : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ) := by
  have hz := (Y.O.position (s := false) S.charts.left.referenceClass (S.outer.slotAt Y.O.sort false l)).2
  have central := Y.O.position_central Y.M.flipsL (S.outer.slotAt Y.O.sort false l)
  have h : ReadWords.extHom (fun a => ((FRngY) a).j) ((FExtY).zL l) =
      (InducedCategory.homMk (Y.M.leftPosS Y.O (corner_one Y.O.res) l) :
        @Quiver.Hom (ReadWords.Words (JRY)) _ Word.empty Word.empty) :=
    (ReadWords.extHom_unitHom _ _).trans (congrArg InducedCategory.homMk (famExt_zL_hom (c₀ := cellPair₀ Y) l))
  exact (copyTransportE_eq_of_extHom Y h).trans ((congrArg OpenedCarrierData.wmat
    (Fine.wordTransport_centralUnit Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passY)
      (Y.O.cornerPos (corner_one Y.O.res) (s := false) S.charts.left.referenceClass (S.outer.slotAt Y.O.sort false l))
      (Y.O.cornerPos_central (corner_one Y.O.res) Y.M.flipsL (S.outer.slotAt Y.O.sort false l)) hz central rfl)).trans
    (Fine.wmat_cmpHom_words Y.O.res (PcY) (passY) _))

/-- **The right position of a slot transports to the left action of the position of the right reference point.** -/
theorem copyTransportE_zR (r : Fin (FExtY).hR) :
    copyTransportE Y ((FExtY).zR r) = ((Y.O.position (s := true) S.charts.right.referenceClass
      (S.outer.slotAt Y.O.sort true r) : Y.O.res.refAlg) : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ) := by
  have hz := (Y.O.position (s := true) S.charts.right.referenceClass (S.outer.slotAt Y.O.sort true r)).2
  have central := Y.O.position_central Y.M.flipsR (S.outer.slotAt Y.O.sort true r)
  have h : ReadWords.extHom (fun a => ((FRngY) a).j) ((FExtY).zR r) =
      (InducedCategory.homMk (Y.M.rightPosS Y.O (corner_one Y.O.res) r) :
        @Quiver.Hom (ReadWords.Words (JRY)) _ Word.empty Word.empty) :=
    (ReadWords.extHom_unitHom _ _).trans (congrArg InducedCategory.homMk (famExt_zR_hom (c₀ := cellPair₀ Y) r))
  exact (copyTransportE_eq_of_extHom Y h).trans ((congrArg OpenedCarrierData.wmat
    (Fine.wordTransport_centralUnit Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passY)
      (Y.O.cornerPos (corner_one Y.O.res) (s := true) S.charts.right.referenceClass (S.outer.slotAt Y.O.sort true r))
      (Y.O.cornerPos_central (corner_one Y.O.res) Y.M.flipsR (S.outer.slotAt Y.O.sort true r)) hz central rfl)).trans
    (Fine.wmat_cmpHom_words Y.O.res (PcY) (passY) _))

/-- **The cut of a position pair `z^L_l z^R_r` transports to the product of the left actions of the positions of the
reference point pair at the two slots** (Section 15). -/
theorem copyCutMat_pos (l : Fin (FExtY).hL) (r : Fin (FExtY).hR) :
    copyCutMat Y ((FExtY).zL l ≫ (FExtY).zR r) =
      ((Y.O.position (s := false) S.charts.left.referenceClass (S.outer.slotAt Y.O.sort false l) : Y.O.res.refAlg) :
          Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) *
        ((Y.O.position (s := true) S.charts.right.referenceClass (S.outer.slotAt Y.O.sort true r) : Y.O.res.refAlg) :
          Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) := by
  have central := Y.O.position_central Y.M.flipsL (S.outer.slotAt Y.O.sort false l)
  have hzR := (Y.O.position (s := true) S.charts.right.referenceClass (S.outer.slotAt Y.O.sort true r)).2
  have hc : ((Y.O.position (s := false) S.charts.left.referenceClass
          (S.outer.slotAt Y.O.sort false l) : Y.O.res.refAlg) :
        Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) *
      ((Y.O.position (s := true) S.charts.right.referenceClass (S.outer.slotAt Y.O.sort true r) : Y.O.res.refAlg) :
        Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) =
      ((Y.O.position (s := true) S.charts.right.referenceClass (S.outer.slotAt Y.O.sort true r) : Y.O.res.refAlg) :
        Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) *
      ((Y.O.position (s := false) S.charts.left.referenceClass (S.outer.slotAt Y.O.sort false l) : Y.O.res.refAlg) :
        Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) := central _ hzR
  have h := (copyTransportE_comp Y ((FExtY).zL l) ((FExtY).zR r)).trans
    (congrArg₂ (· * ·) (copyTransportE_zR Y r) (copyTransportE_zL Y l))
  exact (unitEntries_kron_mul _ _ _ h).trans hc.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
