module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Fine.PinDiagCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The left action of a closed arrow reading as a diagonal (Section 15)

Section 15 (the positions read as indicators of copied points), Lemma 15.17.

* `pairRead_lact_diag`: the left action on a word of an actual closed arrow reading at the last two slots as
  `diag z ⊗ 1` reads as `diag z ⊗ 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair (lact)
open scoped Kronecker

/-- The left unitor conjugates the right tensor rule of a diagonal to the diagonal. -/
theorem leftUnitor_conj_diag {X : Type} [Fintype X] [DecidableEq X] {Z : Type} [Fintype Z] [DecidableEq Z]
    (z : X → ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat Z : Matrix Z (Unit × Z) ℂ)) *
        rtensorMat (Matrix.diagonal z ⊗ₖ (1 : Matrix Unit Unit ℂ)) Z *
      ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat Z : Matrix Z (Unit × Z) ℂ))ᴴ =
      Matrix.diagonal z ⊗ₖ (1 : Matrix Z Z ℂ) := by
  have h := leftUnitor_diag_rtensor (Y := Z) z
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h

section Reading

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}
  (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)
  (h_vv : V * Vᴴ = 1) {B : FrameBank (sort := sort) (Y := Y) P}

include hcard hA h_vv

/-- **The left action of a closed arrow reading as a diagonal reads as the diagonal** on every word. -/
theorem pairRead_lact_diag {q : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty}
    (hq : q ∈ (pairOpenedAct R hV hp P pass B).actual) {z : F.Tup (lastTwo sort) → ℂ}
    (hqe : pairRead R hV hp P pass B q = Matrix.diagonal z ⊗ₖ (1 : Matrix Unit Unit ℂ)) (w : Word L) :
    pairRead R hV hp P pass B (lact (K := ReadWords.Words (letterRead R hV hp P pass)) q w) =
      Matrix.diagonal z ⊗ₖ (1 : Matrix (wordTy Y w) (wordTy Y w) ℂ) := by
  have hli : (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (letterRead R hV hp P pass)) _ _ w).inv ∈
      (pairOpenedAct R hV hp P pass B).actual := by
    have h := (pairOpenedAct R hV hp P pass B).adjoint_mem ((pairOpenedAct R hV hp P pass B).leftUnitor_mem w)
    rwa [(ReadWords.dagger (letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_leftUnitor] at h
  have hwr := (pairOpenedAct R hV hp P pass B).whiskerRight_mem w hq
  have hl := (pairOpenedAct R hV hp P pass B).leftUnitor_mem w
  unfold SymPlGH.Decision.Spaces.Pair.lact
  rw [pairRead_comp hcard hA h_vv hli ((pairOpenedAct R hV hp P pass B).comp_mem hwr hl),
    pairRead_comp hcard hA h_vv hwr hl, pairRead_whiskerRight hcard hA h_vv hq,
    pairRead_leftUnitor_inv hcard hA h_vv, pairRead_leftUnitor hcard hA h_vv, hqe]
  exact leftUnitor_conj_diag z

end Reading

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

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.EDagC RNatCell.Notation.BB_3
  RNatCell.Notation.CR_2 RNatCell.Notation.YB_3 RNatCell.Notation.BW RNatCell.Notation.JC

include l₀ hl₀ r₀ hr₀ in
/-- **The left action of a closed arrow reading as a diagonal reads as the diagonal** on every word with a unitary
isometry into its base word, at the cell. -/
theorem cellRead_lact_diag (h_vv : V * Vᴴ = 1) (p : 𝟙_ (EW) ⟶ 𝟙_ (EW))
    (hpa : ReadWords.extHom (fun a => ((Rng) a).j) p ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual)
    {z : S.outer.Tup (Fine.lastTwo O.sort) → ℂ} (hpe : (CR) p = Matrix.diagonal z ⊗ₖ (1 : Matrix Unit Unit ℂ))
    {u : EW} (hu : (JC) u) :
    (CR) (lact p u) = Matrix.diagonal z ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((BW) u)) (Fine.wordTy (YB) ((BW) u)) ℂ) := by
  have e : lact p u = lact p u ≫ 𝟙 u := (Category.comp_id _).symm
  unfold cellRead at hpe ⊢
  rw [e, extHom_lact_comp, extHom_id_of_coiso _ hu, Category.comp_id]
  exact pairRead_lact_diag (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hpa hpe _

end Cell

end SymPlGH.Evaluation.Odd.Record
