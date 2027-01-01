module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeOnto
public import SymPlGH.Evaluation.Odd.Fine.SlotConjTransport
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The transports at the cell of the maps whiskered by a word in the wire (Lemmas 15.17 and 13.25)

Lemma 15.17 (the base change: the realisation at the first pair of slots) and
Lemma 13.25 (the tensor rule: the second branch moves past `F(Y)` by `χ_Y`).

The comparison `T T' ≅ T ⊗ T'` of two words in the wire transports to the compression of the opening of the bijection
of the coordinates of the base words (`cellExt_appendIso_transport`). Hence for a map `k` of words over the alphabet
of the cell whose realization transports to the compression of a bimodule matrix `X`, the realization of `Z ◁ k`, for
a word `Z` realized by a unitary, transports to the compression of `X` carried past the base word of `Z` between the
two bijections (`cellTransport_whiskerLeft_opened`), and that of `k ▷ Z` to the compression of `X ⊗ 1`
(`cellTransport_whiskerRight_opened`). These hold for every such map, actual or not.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section ExtWhisker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L₀ : Type}
  {read₀ : L₀ → BimCat Fr} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr)))}
  {L : Type} {B : L → BimCat Fr} {β : L → Word L₀} (j : ∀ a, B a ⟶ Words.real read₀ (β a))

/-- **The transport to the base words of a map whiskered on the left by a word with a unitary isometry into its base
word** is the transport whiskered by the base word. -/
theorem extHom_whiskerLeft_coiso {u : ReadWords.Words (ReadWords.extRead act₀ B)} (hu : ExtCoiso j u)
    {v w : ReadWords.Words (ReadWords.extRead act₀ B)} (f : v ⟶ w) :
    ReadWords.extHom j (u ◁ f) =
      @MonoidalCategoryStruct.whiskerLeft (ReadWords.Words read₀) _ _
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u) _ _ (ReadWords.extHom j f) := by
  calc ReadWords.extHom j (u ◁ f) = ReadWords.extHom j (𝟙 u ⊗ₘ f) := by rw [MonoidalCategory.id_tensorHom]
    _ = ReadWords.extHom j (𝟙 u) ⊗ₘ ReadWords.extHom j f := extHom_tensorHom j _ _
    _ = 𝟙 _ ⊗ₘ ReadWords.extHom j f := by rw [extHom_id_of_coiso j hu]
    _ = _ := MonoidalCategory.id_tensorHom _ _

/-- **The transport to the base words of a map whiskered on the right by a word with a unitary isometry into its base
word** is the transport whiskered by the base word. -/
theorem extHom_whiskerRight_coiso {u : ReadWords.Words (ReadWords.extRead act₀ B)} (hu : ExtCoiso j u)
    {v w : ReadWords.Words (ReadWords.extRead act₀ B)} (f : v ⟶ w) :
    ReadWords.extHom j (f ▷ u) =
      @MonoidalCategoryStruct.whiskerRight (ReadWords.Words read₀) _ _ _ _ (ReadWords.extHom j f)
        (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u) := by
  calc ReadWords.extHom j (f ▷ u) = ReadWords.extHom j (f ⊗ₘ 𝟙 u) := by rw [MonoidalCategory.tensorHom_id]
    _ = ReadWords.extHom j f ⊗ₘ ReadWords.extHom j (𝟙 u) := extHom_tensorHom j _ _
    _ = ReadWords.extHom j f ⊗ₘ 𝟙 _ := by rw [extHom_id_of_coiso j hu]
    _ = _ := MonoidalCategory.tensorHom_id _ _

end ExtWhisker


section ExtTransport

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))
  {act₀ : ActualClass (ReadWords.dagger (letterRead R hV hp P pass) (BimCat.bimMonoidalDagger))}
  {Lx : Type} {B : Lx → BimCat (cornerRefFrobenius hV)} {β : Lx → Word L}
  (j : ∀ a, B a ⟶ Words.real (letterRead R hV hp P pass) (β a))
  (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (j a) = 𝟙 _)

set_option hygiene false in
local notation "bw" => ReadWords.baseWord (Sum.elim β (ReadWords.ProjLetter.base (act₀ := act₀)))

include hj in
/-- **The transport of a map whiskered on the left by a word with a unitary isometry into its base word, between two
maps**: with transports the compressions of bimodule matrices `A`, `X`, `C`, the transport of `a ≫ (u₀ ◁ φ) ≫ c` is
the compression of `C (X carried past the base word of u₀) A`. -/
theorem extTransport_whiskerLeft {x₁ x₂ u₀ u₁ u₂ : ReadWords.Words (ReadWords.extRead act₀ B)} (hu₀ : ExtCoiso j u₀)
    (a : x₁ ⟶ u₀ ⊗ u₁) (φ : u₁ ⟶ u₂) (c : u₀ ⊗ u₂ ⟶ x₂)
    {A : Matrix (Fin k × wordTy Y (.tensor ((bw) u₀) ((bw) u₁))) (Fin k × wordTy Y ((bw) x₁)) ℂ}
    {X : Matrix (Fin k × wordTy Y ((bw) u₂)) (Fin k × wordTy Y ((bw) u₁)) ℂ}
    {Cm : Matrix (Fin k × wordTy Y ((bw) x₂)) (Fin k × wordTy Y (.tensor ((bw) u₀) ((bw) u₂))) ℂ}
    (hA : OpenedCarrierData.IsBimMat (wordData R hV hp P pass ((bw) x₁))
      (wordData R hV hp P pass (.tensor ((bw) u₀) ((bw) u₁))) A)
    (hX : OpenedCarrierData.IsBimMat (wordData R hV hp P pass ((bw) u₁)) (wordData R hV hp P pass ((bw) u₂)) X)
    (hC : OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.tensor ((bw) u₀) ((bw) u₂)))
      (wordData R hV hp P pass ((bw) x₂)) Cm)
    (eA : wordTransport R hV hp P pass (ReadWords.extHom j a).hom = OpenedCarrierData.cmpHom A hA)
    (eX : wordTransport R hV hp P pass (ReadWords.extHom j φ).hom = OpenedCarrierData.cmpHom X hX)
    (eC : wordTransport R hV hp P pass (ReadWords.extHom j c).hom = OpenedCarrierData.cmpHom Cm hC) :
    ∃ h', wordTransport R hV hp P pass (ReadWords.extHom j (a ≫ (u₀ ◁ φ) ≫ c)).hom =
      OpenedCarrierData.cmpHom (Cm * (ltensor R P ((bw) u₀) X * A)) h' := by
  have hL := isBimMat_ltensor_word R hV hp P pass ((bw) u₀) hX
  refine ⟨(hA.comp hL).comp hC, ?_⟩
  have hmid : wordTransport R hV hp P pass (ReadWords.extHom j (u₀ ◁ φ)).hom = OpenedCarrierData.cmpHom _ hL := by
    rw [extHom_whiskerLeft_coiso j hu₀]
    exact wordTransport_whiskerLeft_eq R hV hp P pass ((bw) u₀) _ hX eX hL
  rw [ReadWords.extHom_comp hj, ReadWords.extHom_comp hj, InducedCategory.comp_hom, InducedCategory.comp_hom,
    wordTransport_comp, wordTransport_comp, eA, hmid, eC]
  erw [OpenedCarrierData.cmpHom_comp hL hC, OpenedCarrierData.cmpHom_comp hA (hL.comp hC)]
  exact OpenedCarrierData.cmpHom_congr (Matrix.mul_assoc _ _ _) _ _

include hj in
/-- **The transport of a map whiskered on the right by a word with a unitary isometry into its base word, between two
maps**: the transport of `a ≫ (φ ▷ u₀) ≫ c` is the compression of `C (X ⊗ 1) A`. -/
theorem extTransport_whiskerRight {x₁ x₂ u₀ u₁ u₂ : ReadWords.Words (ReadWords.extRead act₀ B)} (hu₀ : ExtCoiso j u₀)
    (a : x₁ ⟶ u₁ ⊗ u₀) (φ : u₁ ⟶ u₂) (c : u₂ ⊗ u₀ ⟶ x₂)
    {A : Matrix (Fin k × wordTy Y (.tensor ((bw) u₁) ((bw) u₀))) (Fin k × wordTy Y ((bw) x₁)) ℂ}
    {X : Matrix (Fin k × wordTy Y ((bw) u₂)) (Fin k × wordTy Y ((bw) u₁)) ℂ}
    {Cm : Matrix (Fin k × wordTy Y ((bw) x₂)) (Fin k × wordTy Y (.tensor ((bw) u₂) ((bw) u₀))) ℂ}
    (hA : OpenedCarrierData.IsBimMat (wordData R hV hp P pass ((bw) x₁))
      (wordData R hV hp P pass (.tensor ((bw) u₁) ((bw) u₀))) A)
    (hX : OpenedCarrierData.IsBimMat (wordData R hV hp P pass ((bw) u₁)) (wordData R hV hp P pass ((bw) u₂)) X)
    (hC : OpenedCarrierData.IsBimMat (wordData R hV hp P pass (.tensor ((bw) u₂) ((bw) u₀)))
      (wordData R hV hp P pass ((bw) x₂)) Cm)
    (eA : wordTransport R hV hp P pass (ReadWords.extHom j a).hom = OpenedCarrierData.cmpHom A hA)
    (eX : wordTransport R hV hp P pass (ReadWords.extHom j φ).hom = OpenedCarrierData.cmpHom X hX)
    (eC : wordTransport R hV hp P pass (ReadWords.extHom j c).hom = OpenedCarrierData.cmpHom Cm hC) :
    ∃ h', wordTransport R hV hp P pass (ReadWords.extHom j (a ≫ (φ ▷ u₀) ≫ c)).hom =
      OpenedCarrierData.cmpHom (Cm * (rtensor ((bw) u₀) X * A)) h' := by
  have hL := isBimMat_rtensor_word R hV hp P pass ((bw) u₀) hX
  refine ⟨(hA.comp hL).comp hC, ?_⟩
  have hmid : wordTransport R hV hp P pass (ReadWords.extHom j (φ ▷ u₀)).hom = OpenedCarrierData.cmpHom _ hL := by
    rw [extHom_whiskerRight_coiso j hu₀]
    exact wordTransport_whiskerRight_eq R hV hp P pass ((bw) u₀) _ hX eX hL
  rw [ReadWords.extHom_comp hj, ReadWords.extHom_comp hj, InducedCategory.comp_hom, InducedCategory.comp_hom,
    wordTransport_comp, wordTransport_comp, eA, hmid, eC]
  erw [OpenedCarrierData.cmpHom_comp hL hC, OpenedCarrierData.cmpHom_comp hA (hL.comp hC)]
  exact OpenedCarrierData.cmpHom_congr (Matrix.mul_assoc _ _ _) _ _

end ExtTransport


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

local notation "Rng" => cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

open scoped Notation.ExtC Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.CR_2 RNatCell.Notation.LObj_2
  RNatCell.Notation.Alph RNatCell.Notation.YB_3 RNatCell.Notation.PB RNatCell.Notation.CBase RNatCell.Notation.CL_2

set_option hygiene false in
local notation "BW" => ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base)

open scoped RNatCell.Notation.TUP

set_option hygiene false in
local notation "WA" => wireAppendEquiv (ExtC) (YB) (Sum.elim (fun a => ((Rng) a).base)
  ReadWords.ProjLetter.base)

open scoped RNatCell.Notation.Pc RNatCell.Notation.passc

set_option hygiene false in
local notation "jC" => fun a => ((Rng) a).j

set_option hygiene false in
local notation "DW" => Fine.wordData O.res hV hp (Pc) (passc)

set_option hygiene false in
local notation "TrW" => Fine.wordTransport O.res hV hp (Pc) (passc)

set_option maxHeartbeats 1000000 in
/-- **The comparison `T T' ≅ T ⊗ T'` of two words in the wire transports to the compression of the opening of the
bijection of the coordinates of the base words.** -/
theorem cellExt_appendIso_transport (h_vv : V * Vᴴ = 1) (T T' : List Bool) :
    ∃ hb, TrW (ReadWords.extHom (jC) ((ExtC).appendIso T T').hom).hom =
      OpenedCarrierData.cmpHom ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T T')) hb := by
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    ((ExtC).appendIso_hom_actual T T')
  obtain ⟨Mb, -, hpo, -, g', hb, hgM, e⟩ := Fine.pairReads_pairRead hφ
  have hr : (CR) ((ExtC).appendIso T T').hom = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T') :=
    cellRead_appendIso_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv T T'
  have hpo₀ : Fine.PairOpened O.sort Mb ((CR) ((ExtC).appendIso T T').hom) := hpo
  have hpo' : Fine.PairOpened O.sort Mb ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T')) := hr ▸ hpo₀
  have hM : Mb = (1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ ofEquiv ((WA) T T') :=
    hpo'.eq_of_same_tail (Fine.pairOpened_one_kron _ O.sort)
  have hg : g' = (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T T') := by
    rw [hgM, hM]; exact FrameBank.cmp_one_kron (R := O.res) _
  subst hg
  exact ⟨hb, e⟩

set_option maxHeartbeats 900000 in
/-- **The inverse comparison `T ⊗ T' ≅ T T'` transports to the compression of the opening of the inverse bijection.** -/
theorem cellExt_appendIso_inv_transport (h_vv : V * Vᴴ = 1) (T T' : List Bool) :
    ∃ hb, TrW (ReadWords.extHom (jC) ((ExtC).appendIso T T').inv).hom =
      OpenedCarrierData.cmpHom ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T T').symm) hb := by
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    ((ExtC).appendIso_inv_actual T T')
  obtain ⟨Mb, -, hpo, -, g', hb, hgM, e⟩ := Fine.pairReads_pairRead hφ
  have hr : (CR) ((ExtC).appendIso T T').inv = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T').symm :=
    cellRead_appendIso_inv M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv T T'
  have hpo₀ : Fine.PairOpened O.sort Mb ((CR) ((ExtC).appendIso T T').inv) := hpo
  have hpo' : Fine.PairOpened O.sort Mb ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T').symm) := hr ▸ hpo₀
  have hM : Mb = (1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ ofEquiv ((WA) T T').symm :=
    hpo'.eq_of_same_tail (Fine.pairOpened_one_kron _ O.sort)
  have hg : g' = (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T T').symm := by
    rw [hgM, hM]; exact FrameBank.cmp_one_kron (R := O.res) _
  subst hg
  exact ⟨hb, e⟩

set_option maxHeartbeats 1800000 in
/-- **The transport of a map of words in the wire whiskered on the left by a word in the wire**, read through the
comparisons `T₀ T ≅ T₀ ⊗ T`, is the compression of its opened matrix carried past the base word of `T₀`, between the
bijections of the coordinates; for every map whose transport is the compression of a bimodule matrix. -/
theorem cellExt_whiskerLeft_transport (h_vv : V * Vᴴ = 1) (T₀ : List Bool) {T₁ T₂ : List Bool}
    (φ : (ExtC).wordObj T₁ ⟶ (ExtC).wordObj T₂)
    {X : Matrix (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj T₂)))
      (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj T₁))) ℂ}
    (hX : OpenedCarrierData.IsBimMat ((DW) ((BW) ((ExtC).wordObj T₁))) ((DW) ((BW) ((ExtC).wordObj T₂))) X)
    (e : TrW (ReadWords.extHom (jC) φ).hom = OpenedCarrierData.cmpHom X hX) :
    ∃ h', TrW (ReadWords.extHom (jC) (((ExtC).appendIso T₀ T₁).hom ≫ ((ExtC).wordObj T₀ ◁ φ) ≫
        ((ExtC).appendIso T₀ T₂).inv)).hom =
      OpenedCarrierData.cmpHom
        (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T₀ T₂).symm :
            Matrix (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj (T₀ ++ T₂))))
              (Fin O.k × Fine.wordTy (YB) (.tensor ((BW) ((ExtC).wordObj T₀)) ((BW) ((ExtC).wordObj T₂)))) ℂ) *
          (Fine.ltensor O.res (Pc) ((BW) ((ExtC).wordObj T₀)) X *
            ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T₀ T₁) :
              Matrix (Fin O.k × Fine.wordTy (YB) (.tensor ((BW) ((ExtC).wordObj T₀)) ((BW) ((ExtC).wordObj T₁))))
                (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj (T₀ ++ T₁)))) ℂ))) h' := by
  obtain ⟨hU', eU⟩ := cellExt_appendIso_transport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw h_vv T₀ T₁
  obtain ⟨hW', eW⟩ := cellExt_appendIso_inv_transport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots l₀ hl₀ r₀ hr₀ hw h_vv T₀ T₂
  exact extTransport_whiskerLeft O.res hV hp (Pc) (passc) (jC) (fun a => ((Rng) a).iso)
    (cell_wordObj_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T₀)
    _ φ _ hU' hX hW' eU e eW

set_option maxHeartbeats 1800000 in
/-- **The transport of a map of words in the wire whiskered on the right by a word in the wire**, read through the
comparisons `T T₀ ≅ T ⊗ T₀`, is the compression of its opened matrix tensored with the identity of the base word of
`T₀`, between the bijections of the coordinates. -/
theorem cellExt_whiskerRight_transport (h_vv : V * Vᴴ = 1) (T₀ : List Bool) {T₁ T₂ : List Bool}
    (φ : (ExtC).wordObj T₁ ⟶ (ExtC).wordObj T₂)
    {X : Matrix (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj T₂)))
      (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj T₁))) ℂ}
    (hX : OpenedCarrierData.IsBimMat ((DW) ((BW) ((ExtC).wordObj T₁))) ((DW) ((BW) ((ExtC).wordObj T₂))) X)
    (e : TrW (ReadWords.extHom (jC) φ).hom = OpenedCarrierData.cmpHom X hX) :
    ∃ h', TrW (ReadWords.extHom (jC) (((ExtC).appendIso T₁ T₀).hom ≫ (φ ▷ (ExtC).wordObj T₀) ≫
        ((ExtC).appendIso T₂ T₀).inv)).hom =
      OpenedCarrierData.cmpHom
        (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T₂ T₀).symm :
            Matrix (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj (T₂ ++ T₀))))
              (Fin O.k × Fine.wordTy (YB) (.tensor ((BW) ((ExtC).wordObj T₂)) ((BW) ((ExtC).wordObj T₀)))) ℂ) *
          (Fine.rtensor ((BW) ((ExtC).wordObj T₀)) X *
            ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ofEquiv ((WA) T₁ T₀) :
              Matrix (Fin O.k × Fine.wordTy (YB) (.tensor ((BW) ((ExtC).wordObj T₁)) ((BW) ((ExtC).wordObj T₀))))
                (Fin O.k × Fine.wordTy (YB) ((BW) ((ExtC).wordObj (T₁ ++ T₀)))) ℂ))) h' := by
  obtain ⟨hU', eU⟩ := cellExt_appendIso_transport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw h_vv T₁ T₀
  obtain ⟨hW', eW⟩ := cellExt_appendIso_inv_transport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots l₀ hl₀ r₀ hr₀ hw h_vv T₂ T₀
  exact extTransport_whiskerRight O.res hV hp (Pc) (passc) (jC) (fun a => ((Rng) a).iso)
    (cell_wordObj_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw T₀)
    _ φ _ hU' hX hW' eU e eW

end SymPlGH.Evaluation.Odd.Record
