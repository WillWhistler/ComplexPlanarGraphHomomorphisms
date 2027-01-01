module

public import SymPlGH.Evaluation.Odd.Record.PaddedFullPassage
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellChain
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairCharts

/-!
# The full members of the padded passage of a shore, and at the cell (Lemma 15.16; Lemma 15.17)

Lemma 15.16 (the padding), Lemma 15.17 (the realisation at the last pair of slots, also for one slot of each sort
kept last together).

For shores on one wire read as ranges of actual projections over the members of a frame bank opened by the slots
before the last two, with a shore `s` whose inputs are supported actual maps (`ShoreActual`):

* `Shores.rangeActual_chiL`, `Shores.rangeActual_ev`, `Shores.rangeActual_chiMate`: the Morita factor
  `χ : D ⊗ M → M ⊗ P` of the shore, the evaluation of `E = M Mᵛ` and, when the unit of `E` is range-actual, the mate
  `χ' : Mᵛ ⊗ D → P ⊗ Mᵛ` of `χ` are range-actual;
* `Shores.rangeActual_padPass`, `Shores.padPass_unitary`: for a word `T` read as a range with a range-actual unitary
  passage `r` of the descended probe, the padded passage `D ⊗ Z_T → Z_T ⊗ D`, `Z_T = (M ⊗ T) ⊗ Mᵛ`, is range-actual
  and unitary;
* `Shores.padRange_left`, `Shores.padRange_right`: when the range of the letter `D` is the cut by the seed position of
  a base word that the position passes, the range of `D ⊗ Z_T` is all of that base word beside the range of `Z_T`, and
  the same on the right (`pM = M`, `Mᵛ p = Mᵛ`);
* `Shores.padPassMember_gram`, `Shores.padPassMember_cogram`: so the full members satisfy on all tuples
  `N_Tᴴ N_T = T_D (1_D ⊗ E_T) T_Dᴴ` and `N_T N_Tᴴ = E_T ⊗ 1_D`.

At an outer opening whose last two slots carry the cell (`cellOpenedAct`, `cellRange`, `cellLeftActual`), the inputs of
these statements for the left shore: `cell_D_range` (the cut of `calA = F(D_L)` by the position),
`cell_slotCount_le` and `cell_lastTwo_ne` (the slot counts and the two sorts of the cell).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Shores

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {hV : CornerData R.refAlg V}
  {hp : V * Vᴴ ∈ R.refAlg} {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : FrameBank (sort := sort) (Y := Y) P}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type}
  (Sh : ReadWords.Shores act' τ)
  (rl : ∀ a, ReadWords.RangeLetterData (pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)
  (ha : Sh.ShoreActual s (Sh.rangeAct (pairOpenedAct R hV hp P pass B) rl))

include ha in
/-- **The Morita factor of an actual shore is range-actual** (for Lemma 21.5): `χ = b_0^*` is a composite of the
host corner, the evaluation of `E = M Mᵛ` and the splitting `ι`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.rangeActual_chiL :
    RangeActual (pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
      (rangeTensor _ (rl (.M s)) (rl (.P s))) (Sh.sh s).S.X.chiL :=
  transport_mem_of_rangeLetterAct (EndAlgebra.FrobeniusProbe.chiL_actual _ ha.c ha.ev ha.ι)

include ha in
/-- **The evaluation of `E = M Mᵛ` of an actual shore is range-actual.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.rangeActual_ev :
    RangeActual (pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.M s))) (rangeUnit _)
      (Sh.sh s).S.A.ev :=
  transport_mem_of_rangeLetterAct ha.ev

variable (hunit : RangeActual (pairOpenedAct R hV hp P pass B) (rangeUnit _)
  (rangeTensor _ (rl (.M s)) (rl (.Md s))) (Sh.sh s).S.A.unit)

include ha hunit in
/-- **The mate of the Morita factor along the evaluation of `E = M Mᵛ` is range-actual** (the
padding in the proof of Lemma 15.16: on the right the required passage `χ' : H D → P H` is the mate of
`χ` through `H = Mᵛ`), when the unit of `E` is. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.rangeActual_chiMate :
    RangeActual (pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
      (rangeTensor _ (rl (.P s)) (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) :=
  RangeActual.evMate hunit (Sh.rangeActual_ev rl s ha) (Sh.rangeActual_chiL rl s ha)

include ha hunit in
/-- **The padded passage of an actual shore is range-actual** (Lemma 15.16, the padding), for a
range-actual passage `r` of the descended probe through a word `T` read as a range. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.rangeActual_padPass {T : BimCat (cornerRefFrobenius hV)}
    (rT : ReadWords.RangeLetterData (pairOpenedAct R hV hp P pass B) T)
    {r : (Sh.sh s).S.X.P ⊗ T ⟶ T ⊗ (Sh.sh s).S.X.P}
    (hr : RangeActual (pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) r) :
    RangeActual (pairOpenedAct R hV hp P pass B)
      (rangeTensor _ (rl (.D s)) (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))
      (rangeTensor _ (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s)))
      (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
        (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r) :=
  RangeActual.padPass (Sh.rangeActual_chiL rl s ha) (Sh.rangeActual_chiMate rl s ha hunit) hr

/-- **The padded passage of a shore is unitary** (Lemma 15.16, the padding: both padding changes are
unitary, the mate by
the dual snake of `E = M Mᵛ`), for a unitary passage of the descended probe. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.padPass_unitary (hsd : (Sh.sh s).S.A.SnakeDual)
    {T : BimCat (cornerRefFrobenius hV)}
    {r : (Sh.sh s).S.X.P ⊗ T ⟶ T ⊗ (Sh.sh s).S.X.P}
    (ur : r ≫ BimCat.bimMonoidalDagger.adjoint r = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint r ≫ r = 𝟙 _) :
    Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
        (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r ≫
      BimCat.bimMonoidalDagger.adjoint (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
        (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r) = 𝟙 _ ∧
    BimCat.bimMonoidalDagger.adjoint (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
        (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r) ≫
      Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
        (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r = 𝟙 _ :=
  Chains.padPass_unitary _ (Sh.sh s).S.X.chiL_unitary
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) ur

variable (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
    unitLeft (Sh.sh s).S.G.p (Words.real (letterRead R hV hp P pass) (rl (.D s)).base))

include hk in
/-- **The range of `D ⊗ Z_T` is all of the base word of `D` beside the range of `Z_T`**
(Lemma 15.16, the padding: the free
presentation of `D` at its right leg removes the `pK` factor since `pM = M`), when the range of `D` is the
cut by the seed position of its base word and the position passes that word. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.padRange_left
    (hA : UnitCommutes (Sh.sh s).S.G.p (Words.real (letterRead R hV hp P pass) (rl (.D s)).base))
    {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (pairOpenedAct R hV hp P pass B) T) :
    BimCat.bimMonoidalDagger.adjoint
        (rangeTensor _ (rl (.D s)) (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))).j ≫
      (rangeTensor _ (rl (.D s)) (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))).j =
    Words.real (letterRead R hV hp P pass) (rl (.D s)).base ◁
      (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).j ≫
        (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).j) := by
  refine Chains.cut_tensor_range _ hk hA ?_
  rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight]
  change (unitLeft (Sh.sh s).S.G.p (Sh.sh s).S.A.M ▷ T) ▷ (Sh.sh s).S.A.Md = _
  rw [(Sh.sh s).S.M_supp, id_whiskerRight, id_whiskerRight]
  rfl

include hk in
/-- **The range of `Z_T ⊗ D` is the range of `Z_T` beside all of the base word of `D`** (Lemma 15.16, the padding, using
`H p = H`). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.padRange_right (hsd : (Sh.sh s).S.A.SnakeDual)
    {T : BimCat (cornerRefFrobenius hV)}
    (rT : ReadWords.RangeLetterData (pairOpenedAct R hV hp P pass B) T) :
    BimCat.bimMonoidalDagger.adjoint
        (rangeTensor _ (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))).j ≫
      (rangeTensor _ (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))).j =
    (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).j ≫
        (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).j) ▷
      Words.real (letterRead R hV hp P pass) (rl (.D s)).base := by
  refine Chains.tensor_cut_range _ hk ?_
  rw [MoritaWire.unitRight_tensor]
  change ((Sh.sh s).S.A.M ⊗ T) ◁ unitRight (Sh.sh s).S.G.p (Sh.sh s).S.A.Md = _
  rw [unitRight_Md hsd (Sh.sh s).S.M_supp, MonoidalCategory.whiskerLeft_id]
  rfl

section Members

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA2 : lastTwo sort 0 ≠ lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include ha hunit hk hcard hA2 h_vv

/-- **The Gram identity of the full member of the padded passage of a shore** on all tuples
(Lemma 15.16: the padded
passage is unitary on all of `D_L ⊗ Z_T`): `N_Tᴴ N_T = T_D (1_D ⊗ E_T) T_Dᴴ`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.padPassMember_gram (hsd : (Sh.sh s).S.A.SnakeDual)
    (hA : UnitCommutes (Sh.sh s).S.G.p (Words.real (letterRead R hV hp P pass) (rl (.D s)).base))
    {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (pairOpenedAct R hV hp P pass B) T)
    {r : (Sh.sh s).S.X.P ⊗ T ⟶ T ⊗ (Sh.sh s).S.X.P}
    (hr : RangeActual (pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) r)
    (ur : r ≫ BimCat.bimMonoidalDagger.adjoint r = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint r ≫ r = 𝟙 _) :
    (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
        (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r))ᴴ *
      padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
        (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r) =
    ltensorMat (F.framePassage (wordCar P (rl (.D s)).base) sort)
      (padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))) :=
  Record.padPassMember_gram hcard hA2 h_vv (Sh.rangeActual_padPass rl s ha hunit rT hr) (Sh.padPass_unitary s hsd ur)
    (Sh.padRange_left rl s hk hA rT)

/-- **The co-Gram identity of the full member of the padded passage of a shore** on all tuples (Lemma 15.16):
`N_T N_Tᴴ = E_T ⊗ 1_D`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.padPassMember_cogram (hsd : (Sh.sh s).S.A.SnakeDual)
    {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (pairOpenedAct R hV hp P pass B) T)
    {r : (Sh.sh s).S.X.P ⊗ T ⟶ T ⊗ (Sh.sh s).S.X.P}
    (hr : RangeActual (pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) r)
    (ur : r ≫ BimCat.bimMonoidalDagger.adjoint r = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint r ≫ r = 𝟙 _) :
    padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
        (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r) *
      (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
        (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) r))ᴴ =
    rtensorMat (padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))))
      (wordTy Y (rl (.D s)).base) :=
  Record.padPassMember_cogram hcard hA2 h_vv (Sh.rangeActual_padPass rl s ha hunit rT hr) (Sh.padPass_unitary s hsd ur)
    (Sh.padRange_right rl s hk hsd rT)

end Members

end Shores

section Cell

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

/-- **The cut probe of the left shore at the cell is the cut of `calA = F(D_L)` by the position**
(Lemma 15.16): the range
projection of the letter `D` of the cell on its base word is the left action of the seed position. -/
theorem cell_D_range :
    BimCat.bimMonoidalDagger.adjoint
        (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          (.D false)).j ≫
      (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          (.D false)).j =
    unitLeft ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh false).S.G.p
      (Words.real (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv
        pDR)
        (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          (.D false)).base) := by
  change BimCat.bimMonoidalDagger.adjoint ((M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR
      pL1 pLv (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).k ≫ 𝟙 _) ≫
    ((M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).k ≫ 𝟙 _) = _
  rw [Category.comp_id]
  exact (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
    (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).krange

omit M in
/-- **Every code of the outer opening has as many points as slots of its sort.** -/
theorem cell_slotCount_le : ∀ s, S.outer.slotCount O.sort s ≤ Fintype.card (S.outer.X s) :=
  fun s => (O.full s).le

include l₀ hl₀ r₀ hr₀ in
/-- **The last two slots of the cell have different sorts.** -/
theorem cell_lastTwo_ne : lastTwo O.sort 0 ≠ lastTwo O.sort 1 := by
  rw [lastTwo_zero, lastTwo_one, cell_sortL M O l₀ hl₀, cell_sortR M O r₀ hr₀]
  decide

end Cell

end SymPlGH.Evaluation.Odd.Record
