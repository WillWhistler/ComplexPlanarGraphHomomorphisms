module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFreeFrame
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKPairRead

/-!
# The squares of the codes of a cell over two independent slot pairs (Lemma 15.17)

Lemma 15.17 (the relative crossing of Lemma 15.16 between `X¹` and `Y²`, transported
through (b), with `K := A ⊗ B` ordered by the old symmetry), Lemma 15.16 and its completion for
lifts of one sort (reflection through the erased exchanges).

At the cell of a support pair, fix a second slot pair of its frame (`RNatCell.secondPair`: the last slot of each code
before the cell, or the slot of the cell of a code with one point). A square `(U ◁ h) ≫ x′ = x ≫ (h ▷ U)` of the words
of the cell has its **frame readings** (`RNatCell.FrameReadings`): the regular readings of
`FM(x′) · S FM(U ◁ h) S* − S FM(h ▷ U) S* · FM(x)` with the exchanges `S₀`, `S₁` of the second slot pair with the cell
inserted together, alone, or erased, and the erased expression on all tuples. From them the square holds over two
independent slot pairs (`RNatCell.twoPairRead_sq_of_readings`). For the crossings of the codes of a cell, cut by the
range of the first code, with the ranges, the projections and the passages through the letters of the second code, the
maps placed at the first pair are cut cables of the first code, natural for the outer codes
(`RealizedCode.pinWordPass_of_read`), so the squares of the inputs of the cell codes
(`RNatCell.kPairRead_sqE_of_readings`, `RNatCell.kPairRead_sqP_of_readings`, `RNatCell.kPairRead_sqPass_of_readings`)
follow from the frame readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section PinWord

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)

/-- **A crossing read as an opened cable is natural for the outer codes passing the pins and the word** (Lemma 15.17:
old naturality), when the opened cable is natural for the outer codes. -/
theorem RealizedCode.pinWordPass_of_read (T : PassiveWord S)
    {x : R.wire Xs.l ⊗ R.evalTree T.tree ⟶ R.evalTree T.tree ⊗ R.wire Xs.l}
    (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hL : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T.carrier) (T.carrier.tensor (oldCarrier S Os.word)) L)
    (hread : (R.read x).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      ((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        L).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2))) :
    R.pinWordPass (R.evalTree T.tree ⊗ R.wire Xs.l) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read x) =
      (R.read x ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
        R.pinWordPass (R.wire Xs.l ⊗ R.evalTree T.tree) := by
  have h1 := CodeFamily.Carrier.Hom.assoc (pinCarrier S) (oldWordCarrier S Os.word) T.carrier
  have h2 := (h1.comp hL).comp (passInMat_hom T.carrier (oldWordCarrier S Os.word)).adjoint
  have h3 : CodeFamily.Carrier.Hom ((pinCarrier S).tensor ((oldWordCarrier S Os.word).tensor T.carrier))
      ((pinCarrier S).tensor (T.carrier.tensor (oldWordCarrier S Os.word)))
      (((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        Os.word))ᴴ * L).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2))) := by
    convert h2 using 1
    rw [← Matrix.mul_assoc]
    ext i ⟨a, wo, wt⟩
    exact (CodeFamily.Carrier.mul_assocMat_apply ((Fine.passInMat (pairPassage T.carrier)
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ * L) i a wo wt).symm
  rw [← hread] at h3
  have nat := pairPassage_natural h3
  rw [pairPassage_carrierTensor (pinCarrier S) (T.carrier.tensor (oldWordCarrier S Os.word)),
    pairPassage_carrierTensor T.carrier (oldWordCarrier S Os.word),
    pairPassage_carrierTensor (pinCarrier S) ((oldWordCarrier S Os.word).tensor T.carrier),
    pairPassage_carrierTensor (oldWordCarrier S Os.word) T.carrier, ← T.pass_eq R,
    ← passIn_wireWordCoords R Xs.l Xs.word, ← R.passIn_tensor, ← R.passIn_tensor] at nat
  unfold OnePairRead.passIn at nat
  rw [successiveCarrierPassage_reindex, successiveCarrierPassage_reindex, one_kron_submatrix,
    submatrix_kron_one] at nat
  have e1 : (Prod.map id (Prod.map id ⇑((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
      ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm) :
        oneSlotPt S × (oneSlotPt S × (T.W × WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word)) → _) =
      ⇑((Equiv.refl (oneSlotPt S)).prodCongr ((Equiv.refl (oneSlotPt S)).prodCongr
        ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)) := rfl
  have e2 : (Prod.map (Prod.map id ⇑((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
      ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) id :
        (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W)) × oneSlotPt S → _) =
      ⇑(((Equiv.refl (oneSlotPt S)).prodCongr ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
        ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm).prodCongr (Equiv.refl (oneSlotPt S))) := rfl
  rw [e1, Matrix.submatrix_mul_equiv, e2, Matrix.submatrix_mul_equiv] at nat
  refine Matrix.submatrix_injective ?_ ?_ nat
  all_goals first
    | exact Function.Surjective.prodMap (Function.Surjective.prodMap Function.surjective_id (Equiv.surjective _))
        Function.surjective_id
    | exact Function.Surjective.prodMap Function.surjective_id
        (Function.Surjective.prodMap Function.surjective_id (Equiv.surjective _))

end PinWord

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- The first slot of the last pair of the cell has sort `false`. -/
theorem cellSort_C₀ : Y.O.sort (Fin.natAdd Y.O.n (0 : Fin 2)) = false :=
  (congrArg Y.O.sort (Fin.ext (by simp))).trans ((Fine.lastTwo_zero Y.O.sort).symm.trans (congrFun (cell_last_two Y) 0))

/-- The second slot of the last pair of the cell has sort `true`. -/
theorem cellSort_C₁ : Y.O.sort (Fin.natAdd Y.O.n (1 : Fin 2)) = true :=
  (congrArg Y.O.sort (Fin.ext (by simp))).trans ((Fine.lastTwo_one Y.O.sort).symm.trans (congrFun (cell_last_two Y) 1))

/-- **The second slot pair of the frame of the cell**: the last slot of each code before the cell, or the slot of the
cell of a code with one point. -/
def secondPair : Fine.SecondPair (F := S.outer) Y.O.sort :=
  Classical.choice (Fine.SecondPair.nonempty (cellSort_C₀ Y) (cellSort_C₁ Y) Y.O.full)

/-- **The frame readings of a square** of the words of the cell with the second slot pair `Dp`: the regular readings
of its expression with the exchanges of the second slot pair with the cell inserted together, with the first erased
and with the second erased, and the vanishing of the expression with both erased. -/
def FrameReadings (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) (U : (onePairRead Y).𝒜) {T T' : (onePairRead Y).𝒜}
    (h : T ⟶ T') (x : U ⊗ T ⟶ T ⊗ U) (x' : U ⊗ T' ⟶ T' ⊗ U) : Prop :=
  (S.outer.regularProjectionOn Y.O.sort ⊗ₖ
      (1 : Matrix ((onePairRead Y).idx (T' ⊗ U)) ((onePairRead Y).idx (T' ⊗ U)) ℂ)) *
      Fine.frameDiff (S.outer.swapExchange Y.O.sort Dp.P₀ (Fin.natAdd _ 0) *
        S.outer.swapExchange Y.O.sort Dp.P₁ (Fin.natAdd _ 1)) (wireFM Y x') (wireFM Y (U ◁ h)) (wireFM Y (h ▷ U))
        (wireFM Y x) = 0 ∧
    (S.outer.regularProjectionOn Y.O.sort ⊗ₖ
        (1 : Matrix ((onePairRead Y).idx (T' ⊗ U)) ((onePairRead Y).idx (T' ⊗ U)) ℂ)) *
      Fine.frameDiff (S.outer.swapExchange Y.O.sort Dp.P₁ (Fin.natAdd _ 1)) (wireFM Y x') (wireFM Y (U ◁ h))
        (wireFM Y (h ▷ U)) (wireFM Y x) = 0 ∧
    (S.outer.regularProjectionOn Y.O.sort ⊗ₖ
        (1 : Matrix ((onePairRead Y).idx (T' ⊗ U)) ((onePairRead Y).idx (T' ⊗ U)) ℂ)) *
      Fine.frameDiff (S.outer.swapExchange Y.O.sort Dp.P₀ (Fin.natAdd _ 0)) (wireFM Y x') (wireFM Y (U ◁ h))
        (wireFM Y (h ▷ U)) (wireFM Y x) = 0 ∧
    wireFM Y x' * wireFM Y (U ◁ h) - wireFM Y (h ▷ U) * wireFM Y x = 0

/-- **A square of the words of the cell holds over two independent slot pairs from its frame readings**, when the
maps placed at the first pair are natural for the outer codes passing the pins and the word. -/
theorem twoPairRead_sq_of_readings (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) (U : (onePairRead Y).𝒜)
    {T T' : (onePairRead Y).𝒜} {h : T ⟶ T'} (hh : (onePairRead Y).act h) (x : U ⊗ T ⟶ T ⊗ U)
    (x' : U ⊗ T' ⟶ T' ⊗ U) (hx : (onePairRead Y).act x) (hx' : (onePairRead Y).act x')
    (hn : (onePairRead Y).pinWordPass (T ⊗ U) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ (onePairRead Y).read x) =
      ((onePairRead Y).read x ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * (onePairRead Y).pinWordPass (U ⊗ T))
    (hn' : (onePairRead Y).pinWordPass (T' ⊗ U) *
        ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ (onePairRead Y).read x') =
      ((onePairRead Y).read x' ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * (onePairRead Y).pinWordPass (U ⊗ T'))
    (hr : FrameReadings Y Dp U h x x') :
    (onePairRead Y).twoPairRead.beside U h ≫ (onePairRead Y).twoPairRead.place x' =
      (onePairRead Y).twoPairRead.place x ≫ (onePairRead Y).twoPairRead.beside' U h :=
  twoPairRead_sq_of_frame Y Dp (Fine.SecondPair.baseTup Y.O.full) U hh x x' hn hn'
    (Dp.frameDiff_eq_zero (fun s => (Y.O.full s).le) (cellLastTwo_ne Y) (Fine.pairOpened_lastPairOpen _ _)
      (Fine.pairOpened_lastPairOpen _ _) (Fine.pairOpened_lastPairOpen _ _) (Fine.pairOpened_lastPairOpen _ _)
      (wireFM_regular Y hx') (wireFM_regular Y ((onePairRead Y).act_whiskerLeft U hh))
      (wireFM_regular Y ((onePairRead Y).act_whiskerRight hh U)) (wireFM_regular Y hx) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)

variable (Lc : RNatSort → LeftOpenedCode S) (X : ∀ t, RealizedCode (onePairRead Y) (cellCodes Y Lc t))

/-- **sqE at the cell from the frame readings** (Lemma 15.17): the square of the crossing of the first code, cut by
its range, with the range of the second over two independent slot pairs. -/
theorem kPairRead_sqE_of_readings
    (hr : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (X s).l) (X t).range
      ((X s).cutCab (WireTree.ofList (X t).l)) ((X s).cutCab (WireTree.ofList (X t).l))) (s t : RNatSort) :
    (kPairRead Y).beside ((onePairRead Y).wire (X s).l) (X t).range ≫
        (kPairRead Y).place ((X s).cutCab (WireTree.ofList (X t).l)) =
      (kPairRead Y).place ((X s).cutCab (WireTree.ofList (X t).l)) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (X s).l) (X t).range := by
  have hL := ((cellCodes Y Lc s).oldE.kron (CodeFamily.Carrier.Hom.id (oldWordCarrier S (cellCodes Y Lc t).word))).comp
    (letterCable_hom (cellCodes Y Lc s) (cellCodes Y Lc t))
  have hn := (X s).pinWordPass_of_read (codePassive (cellCodes Y Lc t) (X t).l (X t).word) _ hL
    ((X s).cutCab_read_passive _ _
      (treeCable_word (cellCodes Y Lc s).letterPassA _ (fun _ => rfl) (X t).l (X t).word))
  exact twoPairRead_sq_of_readings Y (secondPair Y) _ (X t).range_act _ _ ((X s).cutCab_act _) ((X s).cutCab_act _)
    hn hn (hr s t)

/-- **sqP at the cell from the frame readings** (Lemma 15.17), the crossing cut by the range of the first code. -/
theorem kPairRead_sqP_of_readings
    (hr : ∀ s t, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (X s).l) (X t).proj
      ((X s).cutCab (WireTree.ofList (X t).l)) ((X s).cutCab (WireTree.ofList (X t).l))) (s t : RNatSort) :
    (kPairRead Y).beside ((onePairRead Y).wire (X s).l) (X t).proj ≫
        (kPairRead Y).place ((X s).cutCab (WireTree.ofList (X t).l)) =
      (kPairRead Y).place ((X s).cutCab (WireTree.ofList (X t).l)) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (X s).l) (X t).proj := by
  have hL := ((cellCodes Y Lc s).oldE.kron (CodeFamily.Carrier.Hom.id (oldWordCarrier S (cellCodes Y Lc t).word))).comp
    (letterCable_hom (cellCodes Y Lc s) (cellCodes Y Lc t))
  have hn := (X s).pinWordPass_of_read (codePassive (cellCodes Y Lc t) (X t).l (X t).word) _ hL
    ((X s).cutCab_read_passive _ _
      (treeCable_word (cellCodes Y Lc s).letterPassA _ (fun _ => rfl) (X t).l (X t).word))
  exact twoPairRead_sq_of_readings Y (secondPair Y) _ (X t).proj_act _ _ ((X s).cutCab_act _) ((X s).cutCab_act _)
    hn hn (hr s t)

/-- **sqPass at the cell from the frame readings** (Lemma 15.17): the square of the crossing of the first code, cut by
its range, with the passage of the second through a letter `W`, `Wᵛ`. -/
theorem kPairRead_sqPass_of_readings
    (hr : ∀ s t b, FrameReadings Y (secondPair Y) ((onePairRead Y).wire (X s).l) ((X t).pass b)
      ((X s).cutCab (.tensor (WireTree.ofList (X t).l) (.letter b)))
      ((X s).cutCab (.tensor (.letter b) (WireTree.ofList (X t).l)))) (s t : RNatSort) (b : Bool) :
    (kPairRead Y).beside ((onePairRead Y).wire (X s).l) ((X t).pass b) ≫
        (kPairRead Y).place ((X s).cutCab (.tensor (.letter b) (WireTree.ofList (X t).l))) =
      (kPairRead Y).place ((X s).cutCab (.tensor (WireTree.ofList (X t).l) (.letter b))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (X s).l) ((X t).pass b) := by
  have hb := isKeptD_shoreDLetter_wire (period := period) b
  have hpaHom : CodeFamily.Carrier.Hom
      ((oldCarrier S (cellCodes Y Lc s).word).tensor (chargedDCarrier period S.V S.W (wireDLetter period b)))
      ((chargedDCarrier period S.V S.W (wireDLetter period b)).tensor (oldCarrier S (cellCodes Y Lc s).word))
      ((cellCodes Y Lc s).letterPassA (wireDLetter period b)) := by
    rw [(cellCodes Y Lc s).letterPassA_kept _ hb]
    exact (cellCodes Y Lc s).oldPass _ hb
  have hL := ((cellCodes Y Lc s).oldE.kron
    (CodeFamily.Carrier.Hom.id (wordLetterPassive (cellCodes Y Lc t) (X t).l (X t).word b).carrier)).comp
      (successive_hom (letterCable_hom (cellCodes Y Lc s) (cellCodes Y Lc t)) hpaHom)
  have hL' := ((cellCodes Y Lc s).oldE.kron
    (CodeFamily.Carrier.Hom.id (letterWordPassive (cellCodes Y Lc t) (X t).l (X t).word b).carrier)).comp
      (successive_hom hpaHom (letterCable_hom (cellCodes Y Lc s) (cellCodes Y Lc t)))
  have hn := (X s).pinWordPass_of_read (wordLetterPassive (cellCodes Y Lc t) (X t).l (X t).word b) _ hL
    ((X s).cutCab_read_passive _ _ (treeCable_wordLetter (cellCodes Y Lc s) (X t).l (X t).word b))
  have hn' := (X s).pinWordPass_of_read (letterWordPassive (cellCodes Y Lc t) (X t).l (X t).word b) _ hL'
    ((X s).cutCab_read_passive _ _ (treeCable_letterWord (cellCodes Y Lc s) (X t).l (X t).word b))
  exact twoPairRead_sq_of_readings Y (secondPair Y) _ ((X t).pass_act b) _ _ ((X s).cutCab_act _)
    ((X s).cutCab_act _) hn hn' (hr s t b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
