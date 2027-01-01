module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairVacua
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellRange
public import SymPlGH.Evaluation.Odd.Detectors.PairCodeWords
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The total-zero lifts of the two probes at the cell of the last pair of slots (Section 15)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection that `P_B` induces on the corresponding word
in `P`, for `B = D D` and `P_B` the total-zero pair `P_DD`; `P_B` passes the S-host and the seed cables, so in the
representative of the chain it induces a projection by acting on the probe in the middle, which is `1_M` tensored
with a projection on the lifted word, actual by the contraction rule of Lemma 15.17; the total-zero projection of
the word `D D`, the sum of the products of the opened positions of total grade zero), Lemma 15.17.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters (`cellExt`):

* `cellShorePairCode`: the coordinates of the two letters of the probe of each shore of the cell on the span of `1`
  and its total-zero pair (`ShoreSide.shorePairCode`: `P_DD` of `D_L` at the left shore, slot `r₀`; its conjugate of
  `D_R` at the mirror shore, slot `l₀`), and `cellWordPairCode` the same in the words of the cell, actual on the
  matrices whose map is a supported actual map of the words;
* `cellPDDW`, `cellPDDE`: **the total-zero pair of the probe of each shore at the cell** on the square `P (P 𝟙)` of
  the probe, the descent of the cut of the opened total-zero pair, in the words of the cell and on the words with the
  projection letters; idempotent, self-adjoint, a supported actual map, fixing the tensor of the units, and natural for
  the passages of the square of the probe through `W` and `Wᵛ` (`cellPDDE_passes`);
* `cellPDDLift`: **the total-zero lift of each probe at the cell**, of length two, the range of `cellPDDE` split by its
  projection letter (`cellPDDLift_proj`), fixing the tensor of the units (`cellPDDLift_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Descents of natural matrices of the two letters of a probe -/

namespace SymPlGH.Evaluation.Odd.Detectors.PairCode

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} {act : ActualClass d}
  {Y : Type} [Fintype Y] [DecidableEq Y] (K : PairCode X act Y)

/-- Equal natural matrices have equal maps. -/
theorem map_eq_of_eq {Q₁ Q₂ : Matrix (Y × Y) (Y × Y) ℂ} (e : Q₁ = Q₂) (h₁ : K.natural Q₁) (h₂ : K.natural Q₂) :
    K.map Q₁ h₁ = K.map Q₂ h₂ := by
  subst e; rfl

/-- **The descent of an idempotent natural matrix is idempotent** on `P (P 𝟙)`. -/
theorem pairPower_map_idem (he : A.EvNorm) {Q : Matrix (Y × Y) (Y × Y) ℂ} (h : K.natural Q) (hQ : Q * Q = Q) :
    FrobeniusPair.pairPower X (K.map Q h) ≫ FrobeniusPair.pairPower X (K.map Q h) =
      FrobeniusPair.pairPower X (K.map Q h) := by
  rw [← FrobeniusPair.pairPower_comp X he (K.host Q h) (K.host Q h), ← K.map_mul Q Q h h]
  exact congrArg (FrobeniusPair.pairPower X) (K.map_eq_of_eq hQ _ _)

/-- **The descent of a self-adjoint natural matrix is self-adjoint** on `P (P 𝟙)`. -/
theorem pairPower_map_adjoint (he : A.EvNorm) {Q : Matrix (Y × Y) (Y × Y) ℂ} (h : K.natural Q) (hQ : Qᴴ = Q) :
    d.adjoint (FrobeniusPair.pairPower X (K.map Q h)) = FrobeniusPair.pairPower X (K.map Q h) := by
  rw [← FrobeniusPair.pairPower_adjoint X he (K.host Q h), ← K.map_adjoint Q h]
  exact congrArg (FrobeniusPair.pairPower X) (K.map_eq_of_eq hQ _ _)

/-- **The descent of a natural matrix fixing the vector of ones fixes the tensor of the units** of `P (P 𝟙)`. -/
theorem pairPower_map_unit (he : A.EvNorm) {Q : Matrix (Y × Y) (Y × Y) ℂ} (h : K.natural Q)
    (fix : Q *ᵥ (fun _ => 1) = fun _ => 1) :
    ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C))))) ≫
        FrobeniusPair.pairPower X (K.map Q h) =
      (λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C)))) :=
  FrobeniusPair.unit_pairPower X he (K.host Q h) (K.map_unit Q h fix)

end SymPlGH.Evaluation.Odd.Detectors.PairCode

namespace SymPlGH.Evaluation.Odd.Chains.ShoreData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Chains.EndAlgebra
  SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {Wi : WireData d}
  {dim : DimData d} {ho hp : ℕ} {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
  (S : ShoreData act Wi dim own opp) {Y : Type} [Fintype Y] [DecidableEq Y] (K : PairCode S.X act Y)

/-- **The descent of a natural matrix passes the passage of `P (P 𝟙)` through `W`**, cabled from the chain. -/
theorem pairPower_chain {Q : Matrix (Y × Y) (Y × Y) ℂ} (h : K.natural Q) :
    (FrobeniusPair.pairPower S.X (K.map Q h) ▷ Wi.W) ≫
        (S.chainPassage.tensorLeft (S.chainPassage.tensorLeft (Passage.ofUnit Wi.W))).map =
      (S.chainPassage.tensorLeft (S.chainPassage.tensorLeft (Passage.ofUnit Wi.W))).map ≫
        (Wi.W ◁ FrobeniusPair.pairPower S.X (K.map Q h)) :=
  powerTwo_comm S.chainPassage (S.pair_chain_comm (K.host Q h))

/-- **The descent of a natural matrix passes the passage of `P (P 𝟙)` through `Wᵛ`**, cabled from the genuine mate of
the chain. -/
theorem pairPower_mate {Q : Matrix (Y × Y) (Y × Y) ℂ} (h : K.natural Q) :
    (FrobeniusPair.pairPower S.X (K.map Q h) ▷ Wi.Wd) ≫
        (S.matePassage.tensorLeft (S.matePassage.tensorLeft (Passage.ofUnit Wi.Wd))).map =
      (S.matePassage.tensorLeft (S.matePassage.tensorLeft (Passage.ofUnit Wi.Wd))).map ≫
        (Wi.Wd ◁ FrobeniusPair.pairPower S.X (K.map Q h)) :=
  powerTwo_comm S.matePassage (S.pair_mate_comm (K.host Q h))

end SymPlGH.Evaluation.Odd.Chains.ShoreData

/-! ### The square of a probe on the words with more letters -/

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- **A map of `P (P 𝟙)` passing the passage of `P (P 𝟙)` through `Z` passes it on the words with more letters.** -/
theorem powerTwo_comm_inl {P Z : Words B} (p : Passage (dagger B d) P Z) {f : P ⊗ (P ⊗ 𝟙_ (Words B)) ⟶
      P ⊗ (P ⊗ 𝟙_ (Words B))}
    (h : (f ▷ Z) ≫ (p.tensorLeft (p.tensorLeft (Passage.ofUnit Z))).map =
      (p.tensorLeft (p.tensorLeft (Passage.ofUnit Z))).map ≫ (Z ◁ f)) :
    @MonoidalCategoryStruct.whiskerRight (Words (Sum.elim B B')) _ _ _ _ (inlHom (B' := B') f) (inlWord Z) ≫
        ((passageInl (B' := B') p).tensorLeft ((passageInl (B' := B') p).tensorLeft
          (Passage.ofUnit (d := dagger (Sum.elim B B') d) (inlWord Z : Words (Sum.elim B B'))))).map =
      ((passageInl (B' := B') p).tensorLeft ((passageInl (B' := B') p).tensorLeft
        (Passage.ofUnit (d := dagger (Sum.elim B B') d) (inlWord Z : Words (Sum.elim B B'))))).map ≫
        @MonoidalCategoryStruct.whiskerLeft (Words (Sum.elim B B')) _ _ (inlWord Z) _ _ (inlHom (B' := B') f) := by
  have e := congrArg (inlHom (B' := B')) h
  rw [inlHom_comp, inlHom_comp, inlHom_whiskerRight, inlHom_whiskerLeft, ← inlHom_tensorLeft_ofUnit] at e
  exact e

/-- **A map of `P (P 𝟙)` fixing the tensor of two units fixes it on the words with more letters.** -/
theorem unitPowTwo_fix_inl {P : Words B} (u : 𝟙_ (Words B) ⟶ P)
    {f : P ⊗ (P ⊗ 𝟙_ (Words B)) ⟶ P ⊗ (P ⊗ 𝟙_ (Words B))}
    (h : ((λ_ (𝟙_ (Words B))).inv ≫ (u ⊗ₘ ((λ_ (𝟙_ (Words B))).inv ≫ (u ⊗ₘ 𝟙 (𝟙_ (Words B)))))) ≫ f =
      (λ_ (𝟙_ (Words B))).inv ≫ (u ⊗ₘ ((λ_ (𝟙_ (Words B))).inv ≫ (u ⊗ₘ 𝟙 (𝟙_ (Words B)))))) :
    ((λ_ (𝟙_ (Words (Sum.elim B B')))).inv ≫ (inlHom (B' := B') u ⊗ₘ ((λ_ (𝟙_ (Words (Sum.elim B B')))).inv ≫
        (inlHom (B' := B') u ⊗ₘ 𝟙 (𝟙_ (Words (Sum.elim B B'))))))) ≫ inlHom (B' := B') f =
      (λ_ (𝟙_ (Words (Sum.elim B B')))).inv ≫ (inlHom (B' := B') u ⊗ₘ ((λ_ (𝟙_ (Words (Sum.elim B B')))).inv ≫
        (inlHom (B' := B') u ⊗ₘ 𝟙 (𝟙_ (Words (Sum.elim B B')))))) := by
  have e := congrArg (inlHom (B' := B')) h
  rw [inlHom_comp, inlHom_comp, inlHom_tensorHom', inlHom_comp, inlHom_tensorHom', inlHom_leftUnitor_inv,
    inlHom_id] at e
  exact e

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre RNatCell.Notation.ChAct Notation.ExtC Notation.PRC RNatCell.Notation.EDagC
  RNatCell.Notation.EActC

/-! ### The coordinates of the two letters of the probes at the cell -/

/-- The fine labels of the probe of a shore of the cell: the right support at the left shore (`false`), the left
support at the mirror shore (`true`). -/
abbrev cellLetter (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) (b : Bool) : Type :=
  ↥(cond b pair.leftSupport pair.rightSupport)

/-- **The coordinates of the two letters of the probe of each shore at the cell** (Lemma 15.16):
on the span of `1` and the total-zero pair, `P_DD` of `D_L` at the left shore (slot `r₀`), its conjugate of `D_R` at the
mirror shore (slot `l₀`). -/
abbrev cellShorePairCode : ∀ b : Bool, PairCode ((Pre).toShores.sh b).S.X BimCat.allMaps (cellLetter pair b)
  | false => M.leftSide.shorePairCode (M.leftPDD d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀) fun _ => True
  | true => M.rightSide.shorePairCode (M.rightPDD d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l₀) fun _ => True

/-- The total-zero pair of the fine strand of each shore of the cell: `P_DD` of `D_L` at the left shore, its conjugate
of `D_R` at the mirror shore. -/
abbrev cellPDDMat : ∀ b : Bool, Matrix (cellLetter pair b × cellLetter pair b) (cellLetter pair b × cellLetter pair b) ℂ
  | false => (M.leftPDD d).P
  | true => (M.rightPDD d).P

/-- The total-zero pair lies in the span of `1` and itself. -/
theorem cellPDDMat_natural : ∀ b, (cellShorePairCode M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b).natural
    (cellPDDMat M d b)
  | false => ⟨0, 1, by simp⟩
  | true => ⟨0, 1, by simp⟩

/-- The inputs of each shore at the cell are supported actual maps. -/
theorem cell_shore_actual : ∀ b, (Pre).toShores.ShoreActual b (ChAct)
  | false => cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  | true => cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- **The shore of each side of the cell in the words of the cell** (Lemma 15.16). -/
abbrev cellShoreW (b : Bool) :=
  (Pre).toShores.shoreToWords b (ChAct)
    (cell_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b)

/-- The matrices whose map of the two letters of the probe is a supported actual map of the words of the cell. -/
def CellPairBank (b : Bool)
    (Q : Matrix (cellLetter pair b × cellLetter pair b) (cellLetter pair b × cellLetter pair b) ℂ) : Prop :=
  ∃ h : (cellShorePairCode M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b).natural Q,
    (ReadWords.hm (B := (Pre).toShores.read) (X := .tensor (.letter (.D b)) (.letter (.D b)))
      (Y := .tensor (.letter (.D b)) (.letter (.D b)))
      ((cellShorePairCode M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b).map Q h)) ∈ (ChAct).actual

/-- **The coordinates of the two letters of the probe of each shore at the cell, read in the words of the cell**
(Lemma 15.16), actual on the matrices whose map is a supported actual map of the words. -/
abbrev cellWordPairCode (b : Bool) :
    PairCode ((Pre).toShores.liftProbe b) (ChAct) (cellLetter pair b) :=
  PairCode.liftShoreWords (Pre).toShores b (cellShorePairCode M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)
    (ChAct) (CellPairBank M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (fun _ _ hb => by
      obtain ⟨_, hm'⟩ := hb
      exact hm')

/-- **The total-zero pair of each shore lies in the bank at the cell** (`ShoreSideInputs.cutPair_actual` at the
opened total-zero pair, `cellRangeActual_openedPDDL`, `cellRangeActual_openedPDDR`). -/
theorem cellPDDMat_bank : ∀ b, CellPairBank M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw b (cellPDDMat M d b)
  | false => ⟨cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false,
      mem_rangeLetterAct_of_transport _
        ((cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀
          hw).cutPair_actual (M.leftPDD d).hom
          (cellRangeActual_openedPDDL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d))⟩
  | true => ⟨cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true,
      mem_rangeLetterAct_of_transport _
        ((cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
          hw).cutPair_actual (M.rightPDD d).hom
          (cellRangeActual_openedPDDR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d))⟩

/-! ### The total-zero pair on the square of the probe -/

/-- **The total-zero pair of the probe of each shore at the cell, on the square `P (P 𝟙)`, in the words of the cell**
(Lemma 15.16): the descent of the cut of the opened total-zero pair. -/
abbrev cellPDDW (b : Bool) :=
  FrobeniusPair.pairPower (cellShoreW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw b).X
    ((cellWordPairCode M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      b).map (cellPDDMat M d b) (cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b))

open scoped RNatCell.Notation.NtP_Kw_etc RNatCell.Notation.Sw

/-- The total-zero pair of each shore is idempotent. -/
theorem cellPDDMat_idem : ∀ b, cellPDDMat M d b * cellPDDMat M d b = cellPDDMat M d b
  | false => (M.leftPDD d).idem
  | true => (M.rightPDD d).idem

/-- The total-zero pair of each shore is self-adjoint. -/
theorem cellPDDMat_conjTranspose : ∀ b, (cellPDDMat M d b)ᴴ = cellPDDMat M d b
  | false => (M.leftPDD d).conjTranspose
  | true => (M.rightPDD d).conjTranspose

/-- The total-zero pair of each shore fixes the vector of ones. -/
theorem cellPDDMat_fix : ∀ b, cellPDDMat M d b *ᵥ (fun _ => 1) = fun _ => 1
  | false => (M.leftPDD d).fix
  | true => (M.rightPDD d).fix

/-- **The total-zero pair on the square of the probe is a supported actual map** of the words of the cell (the
contraction rule of Lemma 15.17: `FrobeniusPair.pairPower_actual`). -/
theorem cellPDDW_actual (b : Bool) : (PW) b ∈ (ChAct).actual :=
  FrobeniusPair.pairPower_actual ((Sw) b).X (ChAct) ((Sw) b).c_actual ((Sw) b).ev_actual ((Sw) b).ι_actual
    (((Kw) b).map_actual _ ((NtP) b)
      (cellPDDMat_bank M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))

/-- The total-zero pair on the square of the probe is idempotent. -/
theorem cellPDDW_idem (b : Bool) : (PW) b ≫ (PW) b = (PW) b :=
  PairCode.pairPower_map_idem ((Kw) b) ((Sw) b).he ((NtP) b) (cellPDDMat_idem M d b)

/-- The total-zero pair on the square of the probe is self-adjoint. -/
theorem cellPDDW_adjoint (b : Bool) :
    (ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint ((PW) b) =
      (PW) b :=
  PairCode.pairPower_map_adjoint ((Kw) b) ((Sw) b).he ((NtP) b) (cellPDDMat_conjTranspose M d b)

/-! ### The total-zero pair on the words with the projection letters -/

/-- **The total-zero pair of the probe of each shore at the cell on the words with the projection letters**, on the
square of the probe of the side of the cell. -/
abbrev cellPDDE : ∀ b : Bool, ((ExtC).side b).power 2 ⟶ ((ExtC).side b).power 2
  | false => ReadWords.inlHom (B' := PRC) ((PW) false)
  | true => ReadWords.inlHom (B' := PRC) ((PW) true)

open scoped RNatCell.Notation.PE

/-- **The total-zero pair on the words with the projection letters is a supported actual map.** -/
theorem cellPDDE_actual : ∀ b, (PE) b ∈ (EActC).actual
  | false => ReadWords.extAct_inl _ _ _ _ _ _
      (cellPDDW_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  | true => ReadWords.extAct_inl _ _ _ _ _ _
      (cellPDDW_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)

/-- The total-zero pair on the words with the projection letters is idempotent. -/
theorem cellPDDE_idem (b : Bool) : (PE) b ≫ (PE) b = (PE) b := by
  have e := (ReadWords.inlHom_comp (B' := PRC) _ _).symm.trans (congrArg (ReadWords.inlHom (B' := PRC))
    (cellPDDW_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))
  cases b <;> exact e

/-- The total-zero pair on the words with the projection letters is self-adjoint. -/
theorem cellPDDE_adjoint (b : Bool) : (EDagC).adjoint ((PE) b) = (PE) b := by
  have e := (ReadWords.inlHom_adjoint (B' := PRC) _).symm.trans (congrArg (ReadWords.inlHom (B' := PRC))
    (cellPDDW_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))
  cases b <;> exact e

/-- **The total-zero pair on the square of the probe passes the passages of the square through `W` and `Wᵛ`**
(Lemma 15.16: `P_B` passes the S-host and the seed cables, so the induced projection passes the chain and its mate). -/
theorem cellPDDE_passes (b c : Bool) :
    ObjNatural (((ExtC).side b).powerPassage c 2) (((ExtC).side b).powerPassage c 2) ((PE) b) := by
  cases b <;> cases c
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) false).chainPassage
      (ShoreData.pairPower_chain ((Sw) false) ((Kw) false) ((NtP) false))
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) false).matePassage
      (ShoreData.pairPower_mate ((Sw) false) ((Kw) false) ((NtP) false))
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) true).chainPassage
      (ShoreData.pairPower_chain ((Sw) true) ((Kw) true) ((NtP) true))
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) true).matePassage
      (ShoreData.pairPower_mate ((Sw) true) ((Kw) true) ((NtP) true))

/-- **The total-zero pair on the square of the probe fixes the tensor of the units** (Lemma 15.16:
the induced projection
fixes the tensor of the units). -/
theorem cellPDDE_unit (b : Bool) : ((ExtC).side b).unitPow 2 ≫ (PE) b = ((ExtC).side b).unitPow 2 := by
  cases b
  · exact ReadWords.unitPowTwo_fix_inl (B' := PRC) ((Sw) false).X.unitP
      (PairCode.pairPower_map_unit ((Kw) false) ((Sw) false).he ((NtP) false) (cellPDDMat_fix M d false))
  · exact ReadWords.unitPowTwo_fix_inl (B' := PRC) ((Sw) true).X.unitP
      (PairCode.pairPower_map_unit ((Kw) true) ((Sw) true).he ((NtP) true) (cellPDDMat_fix M d true))

/-- The splitting of the total-zero pair on the square of the probe by its projection letter. -/
abbrev cellPDDSplit (b : Bool) :=
  ReadWords.extSplit (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw a).iso)
    (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      a).proj)
    ((PE) b)
    (cellPDDE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellPDDE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellPDDE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

set_option hygiene false in
local notation "PSplit" => cellPDDSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

/-- The range projection of the splitting passes the passages of the square of the probe. -/
theorem cellPDDSplit_passes (b c : Bool) :
    (((EDagC).adjoint ((PSplit) b).incl ≫ ((PSplit) b).incl) ▷ (ExtC).letter c) ≫
        (((ExtC).side b).powerPassage c 2).map =
      (((ExtC).side b).powerPassage c 2).map ≫
        ((ExtC).letter c ◁ ((EDagC).adjoint ((PSplit) b).incl ≫ ((PSplit) b).incl)) := by
  rw [((PSplit) b).incl_proj]
  exact cellPDDE_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b c

/-! ### The total-zero lifts of the two probes -/

/-- **The total-zero lift of each probe at the cell** (Lemma 15.16 with `B = D D` and `P_B` the total-zero pair `P_DD`):
the range of the total-zero pair on the square of the probe, split by its projection letter. -/
def cellPDDLift (b : Bool) : TotalZeroLift ((ExtC).side b) where
  n := 2
  range := ((PSplit) b).range
  incl := ((PSplit) b).incl
  incl_actual := ((PSplit) b).incl_actual
  incl_iso := ((PSplit) b).incl_iso
  passes := cellPDDSplit_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw b

open scoped Notation.PLift

/-- **The projection of the total-zero lift is the total-zero pair on the square of the probe.** -/
theorem cellPDDLift_proj (b : Bool) : ((PLift) b).proj = (PE) b :=
  ((PSplit) b).incl_proj

/-- **The projection of each total-zero lift at the cell fixes the tensor of the units** (for Lemma 15.17). -/
theorem cellPDDLift_fix (b : Bool) :
    ((ExtC).side b).unitPow ((PLift) b).n ≫ ((PLift) b).proj = ((ExtC).side b).unitPow ((PLift) b).n := by
  rw [cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b]
  exact cellPDDE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b

end SymPlGH.Evaluation.Odd.Record
