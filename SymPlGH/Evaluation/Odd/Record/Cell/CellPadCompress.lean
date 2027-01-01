module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCutRead
public import SymPlGH.Evaluation.Odd.Fine.PairReadsPointMat
public import SymPlGH.Evaluation.Odd.Fine.PadCompress
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The padded presentations at the cell as compressions of the reading at the copied point pair (Lemmas 15.16 and 15.17)

Lemma 15.16 (the padding: the free presentations of a probe through the pads), Lemma 15.17 (the reading at the last
pair of slots; the pads `S = eW`, `Sᵛ = Wᵛe` of the matching cut;
the copied point pair).

For a map `φ` of the words with projection letters, `padBlock φ` is the block over the copied point pair `cellPt` of
the reading at the cell of `S φ Sᵛ`, and `cellPadXi u` the coordinates of `S u Sᵛ` over the pair:

* `cellPad_mat`: **the bimodule matrix of `S φ Sᵛ` is `Ξ_wᴴ (1 ⊗ padBlock φ) Ξ_u`**, `1` on the tuples of all slots;
* `padBlock_comp`, `padBlock_adjoint`: the blocks are multiplicative and preserve adjoints on actual maps;
* `cellPadIso`, `cellPadIso_isometry`, `cellPadIso_intertwines`: the coordinates cut by the block of the padded
  identity are an isometry, intertwined by the blocks: `(1 ⊗ padBlock φ) U_u = U_w mat (S φ Sᵛ)`;
* `cellPadU`, `cellPadU_isometry`, **`cellPadU_intertwines`**, **`cellPadU_compress`**: for a map `χ` read by two
  padded presentations as `Φ`, through the presentations at the unit and a coordinate `q₀` of `S Sᵛ`:
  `(1 ⊗ padBlock (χ ▷ 1)) U = U' Φ` and `Φ = U'ᴴ (1 ⊗ padBlock (χ ▷ 1)) U`, `U, U'` isometries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Decision.Spaces.Pair (lact ract)
open scoped Kronecker

/-! ### The bimodule matrix of a map from that of its transport -/

section Transport

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {L₀ : Type}
  {read₀ : L₀ → BimCat Fr} {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := Fr)))}
  {L : Type} {B : L → BimCat Fr} {β : L → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}

/-- **The bimodule matrix of a map of words with projection letters** is the compression through the isometries of
the words of a compression of its transport. -/
theorem mat_eq_of_extHom (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := Fr)).adjoint (j a) = 𝟙 _)
    {u w : ReadWords.Words (ReadWords.extRead act₀ B)} (f : u ⟶ w) {a b : Type} [Fintype a] [Fintype b]
    (Kw : Matrix a (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) w)).bim.ι ℂ)
    (Ku : Matrix b (Words.real read₀ (ReadWords.baseWord (Sum.elim β ReadWords.ProjLetter.base) u)).bim.ι ℂ)
    (N : Matrix a b ℂ) (h : BimCat.mat (ReadWords.extHom j f).hom = Kwᴴ * N * Ku) :
    BimCat.mat f.hom = (Kw * BimCat.mat (ReadWords.extJ j w))ᴴ * N * (Ku * BimCat.mat (ReadWords.extJ j u)) := by
  have hJu := congrArg BimCat.mat (ReadWords.extJ_iso hj u)
  have hJw := congrArg BimCat.mat (ReadWords.extJ_iso hj w)
  rw [BimCat.mat_comp, BimCat.mat_id] at hJu hJw
  have e : BimCat.mat (ReadWords.extHom j f).hom =
      BimCat.mat (ReadWords.extJ j w) * BimCat.mat f.hom * (BimCat.mat (ReadWords.extJ j u))ᴴ := rfl
  rw [eq_transport_of_isometry hJw hJu (BimCat.mat f.hom), ← e, h]
  exact compress_transport _ _ _ _ _

end Transport

section PadCompress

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

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.BWd_eQ_etc
  RNatCell.Notation.BB_3 RNatCell.Notation.CR_2 RNatCell.Notation.BW RNatCell.Notation.PB RNatCell.Notation.YB_3
  Notation.LetM Notation.LetH RNatCell.Notation.EDagC RNatCell.Notation.passc Notation.PW_PadM

/-- **The block over the copied point pair of a padded map**: the block over `cellPt` of the reading at the cell of
`S φ Sᵛ`. -/
def padBlock {u w : EW} (φ : u ⟶ w) :
    Matrix (Fine.wordTy (YB) ((BW) (PW w))) (Fine.wordTy (YB) ((BW) (PW u))) ℂ :=
  pointBlock (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) (PadM φ))

open scoped RNatCell.Notation.PBk

/-- **The coordinates of a padded word over the copied point pair**: the coordinates over `cellPt` of its base word
after the isometry of the word into its base word. -/
def cellPadXi (u : EW) :
    Matrix (S.outer.Tup O.sort × Fine.wordTy (YB) ((BW) (PW u)))
      (Words.real (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) (PW u)).bim.ι ℂ :=
  pointCoord O.res hV hp (PB) (passc) ((BW) (PW u)) (cellPt M O l₀ hl₀ r₀ hr₀) *
    BimCat.mat (ReadWords.extJ (fun a => ((Rng) a).j) (PW u))

/-- **The bimodule matrix of a map padded by the pads of the matching cut** is the compression of `1 ⊗ padBlock φ`
through the coordinates of the padded words over the copied point pair (Lemmas 15.16 and 15.17). -/
theorem cellPad_mat (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    BimCat.mat (PadM φ).hom = (cellPadXi M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw w)ᴴ *
      ((1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ (PBk φ)) * cellPadXi M xfer O hV hp pDL pAR pL1
          pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u := by
  have hpa : (PadM φ) ∈ (EActC).actual := (EActC).whiskerRight_mem _ ((EActC).whiskerLeft_mem _ hφ)
  have hl := cellRead_padCut_lSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv hφ
  have hr := cellRead_padCut_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv hφ
  have hf := eq_diagonal_kron_pointBlock hl hr
  have hact := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hpa
  have hR := Fine.pairReads_pairRead (B := BB) hact
  unfold cellRead at hf
  rw [hf] at hR
  have hm := Fine.mat_eq_pointCoord hR
  exact mat_eq_of_extHom (fun a => ((Rng) a).iso) _ _ _ _ hm

/-- **The blocks of padded maps are multiplicative** on actual maps. -/
theorem padBlock_comp (h_vv : V * Vᴴ = 1) {u v w : EW} {φ : u ⟶ v} {ψ : v ⟶ w} (hφ : φ ∈ (EActC).actual)
    (hψ : ψ ∈ (EActC).actual) : (PBk (φ ≫ ψ)) = (PBk ψ) * (PBk φ) := by
  have e : (PadM (φ ≫ ψ)) = (PadM φ) ≫ (PadM ψ) := by
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  have hpφ : (PadM φ) ∈ (EActC).actual := (EActC).whiskerRight_mem _ ((EActC).whiskerLeft_mem _ hφ)
  have hpψ : (PadM ψ) ∈ (EActC).actual := (EActC).whiskerRight_mem _ ((EActC).whiskerLeft_mem _ hψ)
  unfold padBlock
  rw [e, cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      hpφ hpψ]
  exact pointBlock_mul_of_rowCut (RSupp.row_cut (cellRead_padCut_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv hψ)) _

/-- **The blocks of padded maps preserve adjoints** on actual maps. -/
theorem padBlock_adjoint (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    (PBk ((EDagC).adjoint φ)) = (PBk φ)ᴴ := by
  have e : (EDagC).adjoint (PadM φ) = (PadM ((EDagC).adjoint φ)) := by
    rw [(EDagC).adjoint_whiskerRight, (EDagC).adjoint_whiskerLeft]
  have hpφ : (PadM φ) ∈ (EActC).actual := (EActC).whiskerRight_mem _ ((EActC).whiskerLeft_mem _ hφ)
  unfold padBlock
  rw [← e, cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv hpφ, pointBlock_conjTranspose]

/-- The padded identity has the identity matrix. -/
theorem cellPad_mat_id (u : EW) : BimCat.mat (PadM (𝟙 u)).hom = 1 := by
  have e : (PadM (𝟙 u)) = 𝟙 _ := by
    simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  rw [e]
  rfl

/-- The block of the padded identity is an orthogonal projection. -/
theorem padBlock_id_idem (h_vv : V * Vᴴ = 1) (u : EW) : (PBk (𝟙 u)) * (PBk (𝟙 u)) = (PBk (𝟙 u)) := by
  rw [← padBlock_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      ((EActC).id_mem u) ((EActC).id_mem u), Category.comp_id]

/-- The pad block of an identity is self-adjoint. -/
theorem padBlock_id_conjTranspose (h_vv : V * Vᴴ = 1) (u : EW) : (PBk (𝟙 u))ᴴ = (PBk (𝟙 u)) := by
  rw [← padBlock_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      ((EActC).id_mem u), (EDagC).adjoint_id]

/-- The block of a padded map is cut by the blocks of the padded identities. -/
theorem padBlock_cut (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    (PBk φ) = (PBk (𝟙 w)) * (PBk φ) * (PBk (𝟙 u)) := by
  rw [← padBlock_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv hφ
      ((EActC).id_mem w), Category.comp_id,
    ← padBlock_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        ((EActC).id_mem u) hφ, Category.id_comp]

/-- **The coordinates of the padded word over the copied point pair, cut by the block of the padded identity**: the
compressing isometry `(1 ⊗ p) Ξ`. -/
def cellPadIso (u : EW) :
    Matrix (S.outer.Tup O.sort × Fine.wordTy (YB) ((BW) (PW u)))
      (Words.real (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) (PW u)).bim.ι ℂ :=
  padU (cellPadXi M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u) (PBk (𝟙
      u))

/-- The pad isometry of the cell is an isometry. -/
theorem cellPadIso_isometry (h_vv : V * Vᴴ = 1) (u : EW) :
    (cellPadIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u)ᴴ *
        cellPadIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u = 1 := by
  have h := cellPad_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      ((EActC).id_mem u)
  rw [cellPad_mat_id] at h
  exact padCompress_isometry (padBlock_id_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw h_vv u) (padBlock_id_conjTranspose M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv u) h.symm

/-- **The bimodule matrix of a padded map is the compression of its block by the isometries.** -/
theorem cellPad_mat_iso (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    BimCat.mat (PadM φ).hom = (cellPadIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw w)ᴴ *
      ((1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ (PBk φ)) * cellPadIso M xfer O hV hp pDL pAR pL1
          pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u :=
  padCompress_eq (padBlock_id_conjTranspose M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw h_vv w) (cellPad_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
          hl₀ r₀ hr₀ hw h_vv hφ) (padBlock_cut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
              l₀ hl₀ r₀ hr₀ hw h_vv hφ)

set_option maxHeartbeats 400000 in
/-- **The block of a padded map intertwines the isometries**: `(1 ⊗ padBlock φ) U_u = U_w · mat (S φ Sᵛ)`. -/
theorem cellPadIso_intertwines (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    ((1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ (PBk φ)) * cellPadIso M xfer O hV hp pDL pAR pL1 pLv
        pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u =
      cellPadIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw w *
          BimCat.mat (PadM φ).hom := by
  have hφa : φ ≫ (EDagC).adjoint φ ∈ (EActC).actual := (EActC).comp_mem hφ ((EActC).adjoint_mem hφ)
  have hG : (BimCat.mat (PadM φ).hom)ᴴ * BimCat.mat (PadM φ).hom = (cellPadIso M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u)ᴴ *
      ((1 : Matrix (S.outer.Tup O.sort) (S.outer.Tup O.sort) ℂ) ⊗ₖ ((PBk φ)ᴴ * (PBk φ))) * cellPadIso M xfer O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw u := by
    have h1 := cellPad_mat_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv hφa
    have hφ' : (EDagC).adjoint φ ∈ (EActC).actual := (EActC).adjoint_mem hφ
    have h2 := padBlock_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv hφ hφ'
    have h3 := padBlock_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv hφ
    have e : (PadM (φ ≫ (EDagC).adjoint φ)) = (PadM φ) ≫ (EDagC).adjoint (PadM φ) := by
      rw [(EDagC).adjoint_whiskerRight, (EDagC).adjoint_whiskerLeft]
      simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
    have h4 : BimCat.mat (PadM (φ ≫ (EDagC).adjoint φ)).hom =
        (BimCat.mat (PadM φ).hom)ᴴ * BimCat.mat (PadM φ).hom := by
      rw [e]
      rfl
    rw [h2, h3] at h1
    rw [← h4]
    exact h1
  exact padCompress_intertwines (cellPadIso_isometry M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ hl₀ r₀ hr₀ hw h_vv w) (cellPad_mat_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv hφ) hG

/-! ### The padded presentations as compressions -/

open scoped Notation.KwC_PPres_etc

/-- The matrix of the left presentation at the unit. -/
def cellPresMat {X : EW} (Pr : PPres X) := SymPlGH.Evaluation.Frames.Coord.mat (Pr.presL (𝟙_ (EW))).hom

open scoped RNatCell.Notation.CPM

set_option maxHeartbeats 400000 in
/-- The presentation matrix of the cell is a coisometry. -/
theorem cellPresMat_unitary {X : EW} (Pr : PPres X) : (CPM) Pr * ((CPM) Pr)ᴴ = 1 := by
  have h := congrArg Coord.mat (Pr.presL (𝟙_ (EW))).inv_hom_id
  have hu := congrArg Coord.mat (Pr.presL_unitary (𝟙_ (EW)))
  rw [Coord.mat_comp, Coord.mat_id, ← hu] at h
  exact h

set_option hygiene false in
local notation "CPMu" => cellPresMat_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀

/-- **The coordinate isometry of a padded presentation over the copied point pair** (Lemmas 15.16 and 15.17): the
compressing isometry of the padded word `S (X ⊗ 1) Sᵛ` through the inverse presentation at the unit, at a coordinate
`q₀` of `S Sᵛ`. -/
def cellPadU {X : EW} (Pr : PPres X) (q₀ : QC) :
    Matrix (S.outer.Tup O.sort × Fine.wordTy (YB) ((BW) (PW (@MonoidalCategoryStruct.tensorObj (EW) _ _ X
      (𝟙_ (EW)))))) Pr.Xo.ι ℂ :=
  presU ((CPI) (@MonoidalCategoryStruct.tensorObj (EW) _ _ X (𝟙_ (EW)))) ((CPM) Pr) q₀

set_option hygiene false in
local notation "CPU" => cellPadU M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

set_option maxHeartbeats 1300000 in
/-- A map read by two padded presentations has, at the unit, the bimodule matrix `P_Yᴴ (Φ ⊗ 1) P_X`. -/
theorem cellPad_mat_of_readsL₂ {X Y : EW} {Pr : PPres X} {Pr' : PPres Y} {χ : X ⟶ Y} {Φ : Pr.Xo ⟶ Pr'.Xo}
    (h : PaddingPresentations.ReadsL₂ Pr Pr' χ Φ) :
    BimCat.mat (PadM (χ ▷ 𝟙_ (EW))).hom =
      ((CPM) Pr')ᴴ * Coord.mat (Φ ▷ (QCo)) * (CPM) Pr := by
  have e := congrArg Coord.mat (h (𝟙_ (EW)))
  have hu := congrArg Coord.mat (Pr'.presL_unitary (𝟙_ (EW)))
  rw [Coord.mat_comp, Coord.mat_comp, ← hu] at e
  exact e

set_option hygiene false in
local notation "CPMr" => cellPad_mat_of_readsL₂ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀

end PadCompress

end SymPlGH.Evaluation.Odd.Record
