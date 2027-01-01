module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Structure.CentreRange
public import SymPlGH.Evaluation.Odd.Codes.PointCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# A code of the words of the cell read at the copied point pair (Section 15)

Lemma 15.17 (`e = l p` the image of the copied points; the host at `e` is the cut opening of
`C_0` over `eK⁺`; the reading at the last pair of slots: composites, adjoints and the
tensor formulas of Lemma 13.25; the code of the centre: the product multiplied by
`d_B^(1/2)`, the unit divided by it).

On the words with projection letters of the cell, a projection `e`, a product `μ` and a unit `u = p u₀` of an object `X`
with the laws of a range passage cut on its passive legs, where `e` absorbs the left and the right action of a closed
arrow `p` reading as the indicator of the copied point pair, read at the cell as `Codes.PointCodeReads` at the copied
point pair (`cellPointReads`). A range passage on a word of an alphabet read in these words, with product `a • μ` and
unit `b • u` for `a b = 1`, gives such data (`cellRangeReads`); its blocks at the copied point pair form a code of
Lemma 13.19 (`cellRangeCode`).

* `cellRead_leftUnitor_inv_comp'`, `cellRead_rightUnitor_inv_comp'`, `cellRead_associator_hom_comp'`,
  `cellRead_associator_inv_comp'`: the reading after a structural map is the reading times the structural matrix;
* `cellPoint_E_idem`, …, `cellPoint_frobenius`: the laws of `Codes.PointCodeReads` for the readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural ract_natural)
open scoped Kronecker

section Cell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.EDagC RNatCell.Notation.CR_2
  RNatCell.Notation.BW RNatCell.Notation.YB_4 RNatCell.Notation.TUP

set_option hygiene false in
local notation "CPt" => cellPt M O l₀ hl₀ r₀ hr₀

/-! ### The reading after the structural maps, as products -/

/-- The reading at the cell after the inverse left unitor: the reading times the adjoint of the left unitor
matrix. -/
theorem cellRead_leftUnitor_inv_comp' (h_vv : V * Vᴴ = 1) {u w : EW} {g : 𝟙_ (EW) ⊗ u ⟶ w}
    (hg : g ∈ (EActC).actual) :
    (CR) ((λ_ u).inv ≫ g) = (CR) g *
      (show Matrix (TUP × wordTy (YB) ((BW) (@MonoidalCategoryStruct.tensorObj (EW) _ _ (𝟙_ (EW)) u)))
        (TUP × wordTy (YB) ((BW) u)) ℂ
        from ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (wordTy (YB) ((BW) u)))ᴴ) := by
  have hg' := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have hli := ChainData.leftUnitor_inv_actual
    (act := cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite) ((BW) u)
  rw [cellRead_leftUnitor_inv_comp]
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hli hg',
    pairRead_leftUnitor_inv (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv]
  rfl

/-- The reading at the cell after the inverse right unitor: the reading times the adjoint of the right unitor
matrix. -/
theorem cellRead_rightUnitor_inv_comp' (h_vv : V * Vᴴ = 1) {u w : EW} {g : u ⊗ 𝟙_ (EW) ⟶ w}
    (hg : g ∈ (EActC).actual) :
    (CR) ((ρ_ u).inv ≫ g) = (CR) g *
      (show Matrix (TUP × wordTy (YB) ((BW) (@MonoidalCategoryStruct.tensorObj (EW) _ _ u (𝟙_ (EW)))))
        (TUP × wordTy (YB) ((BW) u)) ℂ
        from ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (wordTy (YB) ((BW) u)))ᴴ) := by
  have hg' := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have hri : (@MonoidalCategoryStruct.rightUnitor (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M)
      (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ _ ((BW) u)).inv ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
    have h := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
      finite).adjoint_mem ((cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
        finite).rightUnitor_mem ((BW) u))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  rw [cellRead_rightUnitor_inv_comp]
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hri hg',
    pairRead_rightUnitor_inv (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv]
  rfl

/-- The reading at the cell after the associator: the reading times the reassociation. -/
theorem cellRead_associator_hom_comp' (h_vv : V * Vᴴ = 1) {u v w x : EW} {g : u ⊗ (v ⊗ w) ⟶ x}
    (hg : g ∈ (EActC).actual) :
    (CR) ((α_ u v w).hom ≫ g) = (CR) g *
      (show Matrix (TUP × wordTy (YB) ((BW) (@MonoidalCategoryStruct.tensorObj (EW) _ _ u
          (@MonoidalCategoryStruct.tensorObj (EW) _ _ v w))))
        (TUP × wordTy (YB) ((BW) (@MonoidalCategoryStruct.tensorObj (EW) _ _
          (@MonoidalCategoryStruct.tensorObj (EW) _ _ u v) w))) ℂ
        from (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (wordTy (YB) ((BW) u))
          (wordTy (YB) ((BW) v)) (wordTy (YB) ((BW) w)))ᴴ) := by
  have hg' := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have ha := (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C
    finite).associator_mem ((BW) u) ((BW) v) ((BW) w)
  rw [cellRead_associator_hom_comp]
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv ha hg',
    Fine.pairRead_associator (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv]
  rfl

/-- The reading at the cell after the inverse associator: the reading times the adjoint of the reassociation. -/
theorem cellRead_associator_inv_comp' (h_vv : V * Vᴴ = 1) {u v w x : EW} {g : (u ⊗ v) ⊗ w ⟶ x}
    (hg : g ∈ (EActC).actual) :
    (CR) ((α_ u v w).inv ≫ g) = (CR) g *
      (show Matrix (TUP × wordTy (YB) ((BW) (@MonoidalCategoryStruct.tensorObj (EW) _ _
          (@MonoidalCategoryStruct.tensorObj (EW) _ _ u v) w)))
        (TUP × wordTy (YB) ((BW) (@MonoidalCategoryStruct.tensorObj (EW) _ _ u
          (@MonoidalCategoryStruct.tensorObj (EW) _ _ v w)))) ℂ
        from ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (wordTy (YB) ((BW) u))
          (wordTy (YB) ((BW) v)) (wordTy (YB) ((BW) w)))ᴴ)ᴴ) := by
  have hg' := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have ha := ChainData.associator_inv_actual
    (act := cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
    ((BW) u) ((BW) v) ((BW) w)
  rw [cellRead_associator_inv_comp]
  erw [Fine.pairRead_comp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv ha hg',
    pairRead_associator_inv (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv]
  rfl

/-! ### The readings as matrices on the coordinates of the base word -/

/-- **The reading at the cell of an endomorphism**, on the coordinates of the base word. -/
noncomputable def cellPointE {X : EW} (e : X ⟶ X) :
    Matrix (TUP × wordTy (YB) ((BW) X)) (TUP × wordTy (YB) ((BW) X)) ℂ :=
  (CR) e

/-- **The reading at the cell of a product**, on the coordinates of the base word and of its square. -/
noncomputable def cellPointM {X : EW} (mu : X ⊗ X ⟶ X) :
    Matrix (TUP × wordTy (YB) ((BW) X)) (TUP × (wordTy (YB) ((BW) X) × wordTy (YB) ((BW) X))) ℂ :=
  (CR) mu

/-- **The reading at the cell of a unit**, on the coordinates of the base word. -/
noncomputable def cellPointU {X : EW} (u : 𝟙_ (EW) ⟶ X) :
    Matrix (TUP × wordTy (YB) ((BW) X)) (TUP × Unit) ℂ :=
  (CR) u

/-- **The passage of the frame of the last two slots past the base word.** -/
noncomputable def cellPointT (X : EW) :
    Matrix (wordTy (YB) ((BW) X) × TUP) (TUP × wordTy (YB) ((BW) X)) ℂ :=
  (S.outer).framePassage (wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
    (shoreFine M xfer (rightFine M xfer))) ((BW) X)) (Fine.lastTwo O.sort)

set_option hygiene false in
local notation "PE" => cellPointE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
local notation "PM" => cellPointM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
local notation "PU" => cellPointU M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

open scoped RNatCell.Notation.PT

/-! ### The laws of the readings -/

/-- A closed arrow reading as the indicator of the copied point pair vanishes off the columns over it. -/
theorem cellPoint_pos_rSupp {p : 𝟙_ (EW) ⟶ 𝟙_ (EW)}
    (hpe : (CR) p = pointProj (CPt) Unit) : RSupp (CPt) ((CR) p) := by
  rw [hpe]
  exact rSupp_pointProj

/-- The unit `p u₀` cut by an actual closed arrow is actual. -/
theorem cellPoint_unit_actual {p : 𝟙_ (EW) ⟶ 𝟙_ (EW)} (hpE : p ∈ (EActC).actual) {X : EW}
    {u u₀ : 𝟙_ (EW) ⟶ X} (hu₀ : u₀ ∈ (EActC).actual) (hu : lact p (𝟙_ (EW)) ≫ u₀ = u) :
    u ∈ (EActC).actual := by
  rw [← hu]
  exact (EActC).comp_mem ((EActC).comp_mem (ChainData.leftUnitor_inv_actual (act := EActC) _)
    ((EActC).comp_mem ((EActC).whiskerRight_mem _ hpE) ((EActC).leftUnitor_mem _))) hu₀

/-- The point reading of an idempotent is idempotent. -/
theorem cellPoint_E_idem (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} (he : e ∈ (EActC).actual) (h : e ≫ e = e) :
    (PE) e * (PE) e = (PE) e := by
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he he
  rw [h] at h1
  exact h1.symm

/-- The point reading of a self-adjoint map is self-adjoint. -/
theorem cellPoint_E_adj (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} (he : e ∈ (EActC).actual)
    (h : (EDagC).adjoint e = e) : ((PE) e)ᴴ = (PE) e := by
  have h1 := cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he
  rw [h] at h1
  exact h1.symm

/-- **A map absorbing the left action of the position vanishes off the columns over the copied point pair.** -/
theorem cellPoint_E_supp (h_vv : V * Vᴴ = 1) {p : 𝟙_ (EW) ⟶ 𝟙_ (EW)} (hpE : p ∈ (EActC).actual)
    (hpr : RSupp (CPt) ((CR) p)) {X : EW} {e : X ⟶ X} (he : e ∈ (EActC).actual) (h : lact p X ≫ e = e) :
    RSupp (CPt) ((PE) e) := by
  have h1 := cellRead_lact_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv p (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hpE) hpr he
  rw [h] at h1
  exact h1

/-- **The unit cut by the position vanishes off the columns over the copied point pair.** -/
theorem cellPoint_U_supp (h_vv : V * Vᴴ = 1) {p : 𝟙_ (EW) ⟶ 𝟙_ (EW)} (hpE : p ∈ (EActC).actual)
    (hpr : RSupp (CPt) ((CR) p)) {X : EW} {u u₀ : 𝟙_ (EW) ⟶ X} (hu₀ : u₀ ∈ (EActC).actual)
    (hu : lact p (𝟙_ (EW)) ≫ u₀ = u) : RSupp (CPt) ((PU) u) := by
  have h1 := cellRead_lact_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv p (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hpE) hpr hu₀
  rw [hu] at h1
  exact h1

/-- **A map absorbing both actions of the position is fixed by the square of the block of the passage at the copied
point pair.** -/
theorem cellPoint_E_pass (h_vv : V * Vᴴ = 1) {p : 𝟙_ (EW) ⟶ 𝟙_ (EW)} (hpE : p ∈ (EActC).actual)
    (hpe : (CR) p = pointProj (CPt) Unit) {X : EW} {e : X ⟶ X} (he : e ∈ (EActC).actual)
    (hl : lact p X ≫ e = e) (hr : ract p X ≫ e = e) :
    pointBlock (CPt) ((PE) e) *
      ((SymPlGH.CopyPartition.passageBlock ((PT) X) (CPt) (CPt))ᴴ *
        SymPlGH.CopyPartition.passageBlock ((PT) X) (CPt) (CPt)) = pointBlock (CPt) ((PE) e) := by
  have h1 := pointBlock_cellRead_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw h_vv p (ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hpE) hpe he
    (cellPoint_E_supp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv hpE
      (cellPoint_pos_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hpe) he hl).row_cut
  rw [hr] at h1
  exact h1.symm

/-- The point reading keeps the absorption of the projection by the multiplication. -/
theorem cellPoint_mul_proj (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} (he : e ∈ (EActC).actual)
    (hmu : mu ∈ (EActC).actual) (h : mu ≫ e = mu) : (PE) e * (PM) mu = (PM) mu := by
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hmu he
  rw [h] at h1
  exact h1.symm

/-- The point reading keeps the absorption of the tensor square of the projection. -/
theorem cellPoint_tensor_mul (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} (he : e ∈ (EActC).actual)
    (hmu : mu ∈ (EActC).actual) (h : (e ⊗ₘ e) ≫ mu = mu) :
    (PM) mu * (ltensorMat ((PT) X) ((PE) e) * rtensorMat ((PE) e) (wordTy (YB) ((BW) X))) = (PM) mu := by
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv (Detectors.Alpha.actual_tensorHom (EActC) he he) hmu
  rw [cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he he, h] at h1
  exact h1.symm

/-- The point reading keeps the absorption of the projection by the unit. -/
theorem cellPoint_unit_proj (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {u : 𝟙_ (EW) ⟶ X} (he : e ∈ (EActC).actual)
    (hu : u ∈ (EActC).actual) (h : u ≫ e = u) : (PE) e * (PU) u = (PU) u := by
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hu he
  rw [h] at h1
  exact h1.symm

/-- The point reading keeps associativity. -/
theorem cellPoint_mul_assoc (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} (he : e ∈ (EActC).actual)
    (hmu : mu ∈ (EActC).actual) (h : (mu ⊗ₘ e) ≫ mu = (α_ X X X).hom ≫ (e ⊗ₘ mu) ≫ mu) :
    (PM) mu * (ltensorMat ((PT) X) ((PE) e) * rtensorMat ((PM) mu) (wordTy (YB) ((BW) X))) =
      (PM) mu * (ltensorMat ((PT) X) ((PM) mu) * rtensorMat ((PE) e) (wordTy (YB) ((BW) X) × wordTy (YB) ((BW) X))) *
        ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat (wordTy (YB) ((BW) X))
          (wordTy (YB) ((BW) X)) (wordTy (YB) ((BW) X)))ᴴ) := by
  have hme := Detectors.Alpha.actual_tensorHom (EActC) hmu he
  have hem := Detectors.Alpha.actual_tensorHom (EActC) he hmu
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hme hmu
  simp only [cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv hmu he] at h1
  have h3 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hem hmu
  simp only [cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he hmu] at h3
  have h4 := cellRead_associator_hom_comp' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw h_vv ((EActC).comp_mem hem hmu)
  simp only [h3] at h4
  simp only [h, h4] at h1
  exact h1.symm

/-- The point reading keeps the left unit law. -/
theorem cellPoint_unit_mul (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} {u : 𝟙_ (EW) ⟶ X}
    (he : e ∈ (EActC).actual) (hmu : mu ∈ (EActC).actual) (hu : u ∈ (EActC).actual)
    (h : (λ_ X).inv ≫ (u ⊗ₘ e) ≫ mu = e) :
    (PM) mu * (ltensorMat ((PT) X) ((PE) e) * rtensorMat ((PU) u) (wordTy (YB) ((BW) X))) *
      ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (wordTy (YB) ((BW) X)))ᴴ = (PE) e := by
  have hue := Detectors.Alpha.actual_tensorHom (EActC) hu he
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hue hmu
  rw [cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hu he] at h1
  have h4 := cellRead_leftUnitor_inv_comp' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw h_vv ((EActC).comp_mem hue hmu)
  rw [h1, h] at h4
  exact h4.symm

/-- The point reading keeps the right unit law. -/
theorem cellPoint_mul_unit (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} {u : 𝟙_ (EW) ⟶ X}
    (he : e ∈ (EActC).actual) (hmu : mu ∈ (EActC).actual) (hu : u ∈ (EActC).actual)
    (h : (ρ_ X).inv ≫ (e ⊗ₘ u) ≫ mu = e) :
    (PM) mu * (ltensorMat ((PT) X) ((PU) u) * rtensorMat ((PE) e) Unit) *
      ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (wordTy (YB) ((BW) X)))ᴴ = (PE) e := by
  have heu := Detectors.Alpha.actual_tensorHom (EActC) he hu
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv heu hmu
  rw [cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he hu] at h1
  have h4 := cellRead_rightUnitor_inv_comp' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw h_vv ((EActC).comp_mem heu hmu)
  rw [h1, h] at h4
  exact h4.symm

/-- The point reading keeps the special law. -/
theorem cellPoint_special (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} (he : e ∈ (EActC).actual)
    (hmu : mu ∈ (EActC).actual) {s : ℂ} (h : (EDagC).adjoint mu ≫ mu = s • e) :
    (PM) mu * ((PM) mu)ᴴ = s • (PE) e := by
  have hadj := (EActC).adjoint_mem hmu
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hadj hmu
  rw [cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    hmu] at h1
  have hse := (EActC).comp_mem hadj hmu
  rw [h] at hse
  rw [h, cellRead_smul_of_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he hse] at h1
  exact h1.symm

/-- The point reading keeps the Frobenius law. -/
theorem cellPoint_frobenius (h_vv : V * Vᴴ = 1) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} (he : e ∈ (EActC).actual)
    (hmu : mu ∈ (EActC).actual)
    (h : (e ⊗ₘ (EDagC).adjoint mu) ≫ (α_ X X X).inv ≫ (mu ⊗ₘ e) = mu ≫ (EDagC).adjoint mu) :
    (ltensorMat ((PT) X) ((PE) e) * rtensorMat ((PM) mu) (wordTy (YB) ((BW) X))) *
      ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ (Frames.CodeFamily.Carrier.assocMat (wordTy (YB) ((BW) X))
        (wordTy (YB) ((BW) X)) (wordTy (YB) ((BW) X)))ᴴ)ᴴ *
      (ltensorMat ((PT) X) ((PM) mu)ᴴ * rtensorMat ((PE) e) (wordTy (YB) ((BW) X))) = ((PM) mu)ᴴ * (PM) mu := by
  have hadj := (EActC).adjoint_mem hmu
  have hme := Detectors.Alpha.actual_tensorHom (EActC) hmu he
  have hea := Detectors.Alpha.actual_tensorHom (EActC) he hadj
  have hai := ChainData.associator_inv_actual (act := EActC) X X X
  have h0 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hea ((EActC).comp_mem hai hme)
  simp only [cellRead_associator_inv_comp' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw h_vv hme,
    cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      hmu he,
    cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      he hadj,
    cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      hmu] at h0
  have h1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hmu hadj
  simp only [cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hmu] at h1
  simp only [h, h1] at h0
  exact h0.symm

/-! ### The reads at the copied point pair -/

/-- **The reads at the copied point pair of a code of the words of the cell cut by the position** (Lemma 15.17): for a
closed arrow `p` reading as the indicator of the copied point pair, a projection `e` absorbing both actions of `p`, a
product `μ` and a unit `u = p u₀` with the laws of a range passage cut on the passive legs and the special law with the
scalar `s`, the readings of `e`, `μ`, `u` and the passage of the frame of the last two slots past the base word. -/
noncomputable def cellPointReads (h_vv : V * Vᴴ = 1) {p : 𝟙_ (EW) ⟶ 𝟙_ (EW)} (hpE : p ∈ (EActC).actual)
    (hpe : (CR) p = pointProj (CPt) Unit) {X : EW} {e : X ⟶ X} {mu : X ⊗ X ⟶ X} {u u₀ : 𝟙_ (EW) ⟶ X} (s : ℂ)
    (he : e ∈ (EActC).actual) (hmu : mu ∈ (EActC).actual) (hu₀ : u₀ ∈ (EActC).actual)
    (hu : lact p (𝟙_ (EW)) ≫ u₀ = u) (e_idem : e ≫ e = e) (e_adj : (EDagC).adjoint e = e)
    (e_lact : lact p X ≫ e = e) (e_ract : ract p X ≫ e = e) (mul_proj : mu ≫ e = mu)
    (tensor_mul : (e ⊗ₘ e) ≫ mu = mu) (unit_proj : u ≫ e = u)
    (mul_assoc : (mu ⊗ₘ e) ≫ mu = (α_ X X X).hom ≫ (e ⊗ₘ mu) ≫ mu)
    (unit_mul : (λ_ X).inv ≫ (u ⊗ₘ e) ≫ mu = e) (mul_unit : (ρ_ X).inv ≫ (e ⊗ₘ u) ≫ mu = e)
    (special : (EDagC).adjoint mu ≫ mu = s • e)
    (frobenius : (e ⊗ₘ (EDagC).adjoint mu) ≫ (α_ X X X).inv ≫ (mu ⊗ₘ e) = mu ≫ (EDagC).adjoint mu) :
    Codes.PointCodeReads (CPt) (wordTy (YB) ((BW) X)) where
  E := (PE) e
  M := (PM) mu
  U := (PU) u
  T := (PT) X
  s := s
  E_idem := cellPoint_E_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he e_idem
  E_adj := cellPoint_E_adj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he e_adj
  E_supp := cellPoint_E_supp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hpE (cellPoint_pos_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw hpe) he e_lact
  U_supp := cellPoint_U_supp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hpE (cellPoint_pos_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw hpe) hu₀ hu
  E_pass := cellPoint_E_pass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hpE hpe he e_lact e_ract
  mul_proj := cellPoint_mul_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu mul_proj
  tensor_mul := cellPoint_tensor_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he hmu tensor_mul
  unit_proj := cellPoint_unit_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he (cellPoint_unit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw hpE hu₀ hu) unit_proj
  mul_assoc := cellPoint_mul_assoc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he hmu mul_assoc
  unit_mul := cellPoint_unit_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu (cellPoint_unit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw hpE hu₀ hu) unit_mul
  mul_unit := cellPoint_mul_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv he hmu (cellPoint_unit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw hpE hu₀ hu) mul_unit
  special := cellPoint_special M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv he hmu special
  frobenius := cellPoint_frobenius M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv he hmu frobenius

/-! ### Range passages of the words of an alphabet -/

/-- **The reads at the copied point pair of a range passage on a word of an alphabet** (Lemma 15.17): a range passage
`B` of the words of an alphabet read in the words with projection letters of the cell, with product `a • μ` and unit
`b • u` for `a b = 1`, whose projection is actual and absorbs both actions of a closed arrow `p` reading as the
indicator of the copied point pair, and whose unscaled unit is `u = u₀ p`; the scalar of the special law is
`|a|⁻²`. -/
noncomputable def cellRangeReads (h_vv : V * Vᴴ = 1) {L : Type} {f : L → EW} {Z : Detectors.Alpha.AWords f}
    (B : RangePassage (Detectors.Alpha.AWords.dagger (EDagC) f) Z) {mu : Z ⊗ Z ⟶ Z}
    {u u₀ : 𝟙_ (Detectors.Alpha.AWords f) ⟶ Z} {a b : ℂ} (hmul : B.mul = a • mu) (hunit : B.unit = b • u)
    (hab : a * b = 1) (p : 𝟙_ (Detectors.Alpha.AWords f) ⟶ 𝟙_ (Detectors.Alpha.AWords f))
    (hpE : p.hom ∈ (EActC).actual) (hpe : (CR) p.hom = pointProj (CPt) Unit) (he : B.e.hom ∈ (EActC).actual)
    (hmu : mu.hom ∈ (EActC).actual) (hu₀ : u₀.hom ∈ (EActC).actual) (hel : lact p Z ≫ B.e = B.e)
    (her : ract p Z ≫ B.e = B.e) (hu : u = u₀ ≫ lact p Z) :
    Codes.PointCodeReads (CPt) (wordTy (YB) ((BW) (Detectors.Alpha.aread f Z : _))) :=
  cellPointReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (p := p.hom) hpE hpe (X := Detectors.Alpha.aread f Z) (e := B.e.hom) (mu := mu.hom) (u := u.hom) (u₀ := u₀.hom)
    (((starRingEnd ℂ) a * a)⁻¹) he hmu hu₀
    ((congrArg InducedCategory.Hom.hom (lact_natural p u₀)).trans (congrArg InducedCategory.Hom.hom hu.symm) :)
    (congrArg InducedCategory.Hom.hom B.e_idem :) (congrArg InducedCategory.Hom.hom B.e_adj :)
    (congrArg InducedCategory.Hom.hom hel :) (congrArg InducedCategory.Hom.hom her :)
    (congrArg InducedCategory.Hom.hom (RangePassage.mul₀_proj hmul hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.tensor_mul₀ hmul hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.unit₀_proj hunit hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.mul₀_assoc_cut hmul hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.unit₀_mul_cut hmul hunit hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.mul₀_unit_cut hmul hunit hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.mul₀_special hmul hab) :)
    (congrArg InducedCategory.Hom.hom (RangePassage.mul₀_frobenius_cut hmul hab) :)

/-- **The code of a range passage at the copied point pair** (Lemma 15.17): on the coordinates of the base
word, the projection, the product `a • m₀` and the unit `b • η₀` read at the copied point pair (Lemma 13.19). -/
noncomputable def cellRangeCode (h_vv : V * Vᴴ = 1) {L : Type} {f : L → EW} {Z : Detectors.Alpha.AWords f}
    (B : RangePassage (Detectors.Alpha.AWords.dagger (EDagC) f) Z) {mu : Z ⊗ Z ⟶ Z}
    {u u₀ : 𝟙_ (Detectors.Alpha.AWords f) ⟶ Z} {a b : ℂ} (hmul : B.mul = a • mu) (hunit : B.unit = b • u)
    (hab : a * b = 1) (p : 𝟙_ (Detectors.Alpha.AWords f) ⟶ 𝟙_ (Detectors.Alpha.AWords f))
    (hpE : p.hom ∈ (EActC).actual) (hpe : (CR) p.hom = pointProj (CPt) Unit) (he : B.e.hom ∈ (EActC).actual)
    (hmu : mu.hom ∈ (EActC).actual) (hu₀ : u₀.hom ∈ (EActC).actual) (hel : lact p Z ≫ B.e = B.e)
    (her : ract p Z ≫ B.e = B.e) (hu : u = u₀ ≫ lact p Z) : Codes.FrobCode :=
  (cellRangeReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv B hmul
    hunit hab p hpE hpe he hmu hu₀ hel her hu).code hab
    (inv_mul_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one hab))
      (left_ne_zero_of_mul_eq_one hab)))

end Cell

end SymPlGH.Evaluation.Odd.Record
