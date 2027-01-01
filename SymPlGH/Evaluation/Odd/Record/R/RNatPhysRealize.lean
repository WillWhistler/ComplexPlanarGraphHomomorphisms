module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetters
public import SymPlGH.Evaluation.Odd.Record.R.RNatUnitHead
public import SymPlGH.Evaluation.Odd.Record.R.RNatChainUnit
public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysFrame
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreRanges
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The realization over the whole old reference is physical at the frame of the datum with the wire

Lemma 15.17 (the realisation of a lift `X` at the first pair of slots of `K` is `X^1 := F_B(U X)`;
the transported objects with their passages at the regular reference), Lemma 13.19 (the regular frame; the
old codes beside the new ones; in the central case restriction at `1_K` is inverse to the extension), Lemma 17.24 (any
number of occurrences gives one actual tensor at the boundary of the frame and the remaining free legs).

A member `Mb` of the bank of the cell, commuting with the regular projection of the old reference, is realized over the
whole old reference at the record (`RNatCell.realBank`). Its value at the unit
is the chain of the old reference after `Mb` after the unit column: `(K ⊗ 1) cmp(Mb) (η ⊗ 1)`, `K = ιᴴ H ι_O`
(`RecordDatum.unitRead_recordWordRealizeAtL`). The regular projections cancel (`FrameChain.chainK_cmp_unitCol`): it
is `(ιᴴ H₀ ⊗ 1) Mb (1_O ⊗ 1)` with `H₀` the unit head diagram and `1_O` the unit of the old frame. Each factor is a
member at the member frame placement of the datum with the wire: `H₀` is drawn from units and permutation diagrams of
the extended family, the unit of the old frame is the unit of its old word, and `Mb` is a member at the frame of the
outer codes and the base words of the letters, which are the old word of the extended family and the words of the
letters at the placement (`RNatCell.bankMem_oldFrame`). So the value at the unit of the realization is realized at the
placement (`RNatCell.uRealized_realBank`), and the realization is physical at the frame of the datum with the wire
with no free legs (`RNatCell.phys0_realBank`), as is the realization of every actual map over the alphabet of the cell
(`RNatCell.phys0_realNat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames CopyFrame
  FrobCodeFamily
open scoped Matrix Kronecker

/-- The product of two matrices beside the identity is the product of the two beside the identity. -/
theorem kron_one_mul {I J K V : Type} [Fintype J] [Fintype V] [DecidableEq V] (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    (A * B) ⊗ₖ (1 : Matrix V V ℂ) = (A ⊗ₖ (1 : Matrix V V ℂ)) * (B ⊗ₖ (1 : Matrix V V ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

namespace FrameChain

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The regular projections cancel in the chain of a regular member after the unit column** (Lemma 13.19): the chain
`K = ιᴴ H ι_O` after the compression of a member commuting with the regular projection of the old reference, after the
unit column `ι_Oᴴ 1`, is `ιᴴ H₀` beside the identity after the member after the unit of the old frame beside the
identity, with `H₀` the unit head diagram. -/
theorem chainK_cmp_unitCol {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (Mb : Matrix (F.Tup O.sort × Z) (F.Tup O.sort × Y) ℂ)
    (hreg : Mb * ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((O.res.ι * O.res.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb) :
    ((frameChainOf F G M C O R'').K ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((O.res.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (((Jw F G M C R'')ᴴ * unitHeadMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O)) ⊗ₖ
          (1 : Matrix Z Z ℂ)) * Mb *
        ((Matrix.of fun (_ : F.Tup O.sort) (_ : Unit) => (1 : ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  set P := O.res.ι * O.res.ιᴴ with hPdef
  set A := (Jw F G M C R'')ᴴ * headMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O)
    with hAdef
  set ones := (Matrix.of fun (_ : F.Tup O.sort) (_ : Unit) => (1 : ℂ)) with honesdef
  have hP : P * P = P := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc O.res.ιᴴ, O.res.iso, Matrix.one_mul]
  have hAP : A * P = (Jw F G M C R'')ᴴ *
      unitHeadMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) := by
    have hJ : (Jw F G M C R'')ᴴ * frameP F G M C = (Jw F G M C R'')ᴴ := by
      rw [← Jw_range, ← Matrix.mul_assoc, Jw_iso, Matrix.one_mul]
    rw [hAdef, hPdef, O.res.range, Matrix.mul_assoc, ← headMat_regular F G M C O _ _ _ (newWord_disjoint F G M C O),
      ← Matrix.mul_assoc, hJ, Jw_unitHeadMat F G M C O _ _ _ (newWord_disjoint F G M C O)]
  have e1 : ((frameChainOf F G M C O R'').K ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((O.res.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (P ⊗ₖ (1 : Matrix Z Z ℂ)) * (Mb * (P ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (ones ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    change ((A * O.res.ι) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((O.res.ιᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb * (O.res.ι ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (O.res.unitCol ⊗ₖ (1 : Matrix Y Y ℂ)) = _
    rw [unitCol_eq_ones, hPdef, honesdef]
    simp only [kron_one_mul, Matrix.mul_assoc]
  rw [e1, hreg, ← hAP, kron_one_mul A P]
  rw [show (A ⊗ₖ (1 : Matrix Z Z ℂ)) * (P ⊗ₖ (1 : Matrix Z Z ℂ)) * ((P ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb) *
      (ones ⊗ₖ (1 : Matrix Y Y ℂ)) = (A ⊗ₖ (1 : Matrix Z Z ℂ)) * ((P * P) ⊗ₖ (1 : Matrix Z Z ℂ)) * Mb *
      (ones ⊗ₖ (1 : Matrix Y Y ℂ)) by rw [kron_one_mul P P]; simp only [Matrix.mul_assoc], hP]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word PhysicalFrame
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

/-- The ordered product of two charts whose pins are recast is the recast ordered product. -/
theorem orderedProductChart_recast {q a a' b b' : ℕ} {I I' J J' : Type}
    (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ)
    (B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ) (h₁ : a' = a) (h₂ : b' = b) (e₁ : I' ≃ I) (e₂ : J' ≃ J) :
    (orderedProductChart A B).submatrix (fun pins => pins ∘ Fin.cast (congrArg₂ (· + ·) h₁ h₂).symm)
        (Equiv.prodCongr e₁ e₂) =
      orderedProductChart (A.submatrix (fun pins => pins ∘ Fin.cast h₁.symm) e₁)
        (B.submatrix (fun pins => pins ∘ Fin.cast h₂.symm) e₂) := by
  subst h₁ h₂
  rfl

/-- A matrix beside the identity of a reindexed type is the matrix beside the identity, reindexed. -/
theorem kron_one_reindex {I J V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (A : Matrix I J ℂ) (e : V' ≃ V) :
    A ⊗ₖ (1 : Matrix V' V' ℂ) =
      (A ⊗ₖ (1 : Matrix V V ℂ)).submatrix (Equiv.prodCongr (Equiv.refl I) e) (Equiv.prodCongr (Equiv.refl J) e) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

namespace RNatCell

open SymPlGH.Even.Record CopyFrame FrameChain FrobCodeFamily
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (Np : N.Placement) {Xp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Xp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Xp.palette.rightOrder}
  (xfer : FineToLocal D period Xp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

open scoped Notation.Lpal Notation.Cr Notation.fullC_ewC SymPlGH.Evaluation.Odd.Record.Notation.WFP_2 Notation.BBY
  Notation.YB Notation.cl Notation.oldW_tupO

/-- **A member of the bank of the cell is a member at the old word of the extended family and the words of the
letters at the placement**, read on the points of the old word as tuples and on the coordinates of the record words. -/
theorem bankMem_oldFrame {l l' : List Bool}
    {Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l'))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    (hMb : Mb ∈ (BBY).mem (wireBase Y l) (wireBase Y l')) :
    Mb.submatrix (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l')) (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l)) ∈
      (Lpal).currentCodeMapBank
        (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (l.map (cl)))))
        (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (l'.map (cl)))))
        (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (l.map (cl)))))
        (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (l'.map (cl)))))
        (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (l.map (cl))))
        (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (l'.map (cl)))) :=
  by
  have hO := Np.len_wordAmb_oldWord xfer roots C conj keep Y.O.sort
  have hu := len_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l
  have hv := len_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l'
  have sO := Np.shores_wordAmb_oldWord xfer roots C conj keep Y.O.sort
  have cO := Np.currents_wordAmb_oldWord xfer roots C conj keep Y.O.sort
  have wO := Np.wordChart_oldWord xfer roots C conj keep Y.O.sort
  exact (Lpal).currentCodeMapBank_recastCuts hMb (congrArg₂ (· + ·) hO hu) (congrArg₂ (· + ·) hO hv)
    ((Fine.append_comp_cast hO hu _ _).trans
      (congrArg₂ Fin.append sO (palShores_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l)))
    ((Fine.append_comp_cast hO hv _ _).trans
      (congrArg₂ Fin.append sO (palShores_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l')))
    ((Fine.append_comp_cast hO hu _ _).trans
      (congrArg₂ Fin.append cO (palCurrents_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l)))
    ((Fine.append_comp_cast hO hv _ _).trans
      (congrArg₂ Fin.append cO (palCurrents_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l')))
    (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l)) (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l'))
    ((orderedProductChart_recast _ _ hO hu _ _).trans
      (congrArg₂ orderedProductChart wO (palChart_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l)))
    ((orderedProductChart_recast _ _ hO hv _ _).trans
      (congrArg₂ orderedProductChart wO (palChart_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l')))

set_option hygiene false in
local notation "H0" => N.family.unitHeadDiag (oldW) (newWord S.outer N.G N.mixed Cd) Cd.frameWord
  (places S.outer N.G N.mixed Cd Y.O) (places_get S.outer N.G N.mixed Cd Y.O)

open scoped Notation.WI_cellCentre

/-- **The unit of the old frame beside the identity of a word of letters of the cell is a member** at the placement. -/
theorem bankMem_oldUnitBeside (l : List Bool) :
    ((mat (N.family.wordUnit (oldW))) ⊗ₖ (1 : Matrix ((WI) (l.map (cl))) ((WI) (l.map (cl))) ℂ)).submatrix id
        (Equiv.punitProd _).symm ∈
      (Lpal).currentCodeMapBank (shores ((WFP).wordW (l.map (cl))))
        (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (l.map (cl)))))
        (currents ((WFP).wordW (l.map (cl))))
        (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (l.map (cl)))))
        ((WFP).wordCh (l.map (cl))) (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (l.map (cl)))) := by
  have h1 := CodeRanges.WordMem.mem_wordChart (Cr) ((Cr).diagMem_wordUnit (ewC) (oldW))
  have h2 := (Lpal).currentCodeMapBank_parallel h1 ((WFP).wordCh_wire (l.map (cl)))
  exact (Lpal).currentCodeMapBank_recastCuts h2 (Nat.zero_add _).symm rfl (append_emptyLeft_cast _ _) rfl
    (append_emptyLeft_cast _ _) rfl (Equiv.punitProd _).symm (Equiv.refl _)
    (by rw [CodeRanges.orderedProductChart_wordChart_nil_left]; exact chart_emptyLeft_cast _) (by ext; rfl)

/-- **The unit head diagram beside the identity of a word of letters of the cell is a member** at the placement: it
is drawn from units and permutation diagrams of the extended family. -/
theorem bankMem_headBeside (l : List Bool) :
    (mat (H0) ⊗ₖ (1 : Matrix ((WI) (l.map (cl))) ((WI) (l.map (cl))) ℂ)) ∈
      (Lpal).currentCodeMapBank (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (l.map (cl)))))
        (Fin.append (shores ((Cr).wordAmb Cd.frameWord)) (shores ((WFP).wordW (l.map (cl)))))
        (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (l.map (cl)))))
        (Fin.append (currents ((Cr).wordAmb Cd.frameWord)) (currents ((WFP).wordW (l.map (cl)))))
        (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (l.map (cl))))
        (orderedProductChart ((Cr).wordChart Cd.frameWord) ((WFP).wordCh (l.map (cl)))) := by
  have hH : (Cr).DiagMem (H0) :=
    (((Cr).diagMem_wordUnit (ewC) _).tensor ((Cr).diagMem_id (ewC) _)).comp ((Cr).diagMem_permDiag (ewC) _ _ _ _)
  exact (Lpal).currentCodeMapBank_parallel (CodeRanges.WordMem.mem_wordChart (Cr) hH) ((WFP).wordCh_wire (l.map (cl)))

/-- **The member realizing the value at the unit of the realization of a member of the bank of the cell**: the unit
head diagram beside the identity, after the member read at the old word, after the unit of the old frame beside the
identity. -/
def realBankMember {l l' : List Bool}
    (Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l'))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l)) ℂ) :
    Matrix (Shape.Idx Cd.frameCode.H (X.adjoinWireDatum E false).letterDim (.prod .ref (.word (l'.map (cl)))))
      (Shape.Idx Cd.frameCode.H (X.adjoinWireDatum E false).letterDim (.word (l.map (cl)))) ℂ :=
  (mat (H0) ⊗ₖ (1 : Matrix ((WI) (l'.map (cl))) ((WI) (l'.map (cl))) ℂ)) *
    Mb.submatrix (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l')) (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l)) *
    ((mat (N.family.wordUnit (oldW)) ⊗ₖ (1 : Matrix ((WI) (l.map (cl))) ((WI) (l.map (cl))) ℂ)).submatrix id
      (Equiv.punitProd _).symm)

/-- **The member realizing the value at the unit is a member at the shapes of the placement.** -/
theorem shapeMem_realBankMember {l l' : List Bool}
    {Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l'))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    (hMb : Mb ∈ (BBY).mem (wireBase Y l) (wireBase Y l')) :
    (WFP).ShapeMem (.word (l.map (cl))) (.prod .ref (.word (l'.map (cl)))) (realBankMember Y N R' X E Mb) := by
  right
  have hA := ResiduePalette.scaledMem_of_mem (bankMem_oldUnitBeside Y N R' X E Np xfer roots conj keep positive l)
  have hB := ResiduePalette.scaledMem_of_mem (bankMem_oldFrame Y N R' X E Np xfer roots conj keep positive hMb)
  have hC := ResiduePalette.scaledMem_of_mem (bankMem_headBeside Y N R' X E Np xfer roots conj keep positive l')
  have h1 := ResiduePalette.scaledMem_series (orderedProductChart_isometry _ _ ((Cr).wordChart_iso (oldW))
    ((WFP).wordCh_iso (l.map (cl)))) hA hB
  have h2 := ResiduePalette.scaledMem_series (orderedProductChart_isometry _ _ ((Cr).wordChart_iso (oldW))
    ((WFP).wordCh_iso (l'.map (cl)))) h1 hC
  have r := ResiduePalette.scaledMem_recastCuts (u' := shores ((WFP).shapeWord (.word (l.map (cl)))))
    (v' := shores ((WFP).shapeWord (.prod .ref (.word (l'.map (cl))))))
    (p' := currents ((WFP).shapeWord (.word (l.map (cl)))))
    (q' := currents ((WFP).shapeWord (.prod .ref (.word (l'.map (cl))))))
    (A' := (WFP).shapeChart (.word (l.map (cl)))) (B' := (WFP).shapeChart (.prod .ref (.word (l'.map (cl))))) h2
    rfl rfl rfl (shores_tensor _ _).symm rfl (currents_tensor _ _).symm (Equiv.refl _) (Equiv.refl _) rfl rfl
  refine (congrArg (· ∈ _) ?_).mp r
  unfold realBankMember
  rw [Matrix.mul_assoc _ (Mb.submatrix _ _)]
  rfl

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The unit of the datum with the wire read in `ℂ` is the unit of the resolution of the regular frame. -/
theorem realize_hη (i : Fin (X.adjoinWireDatum E false).rdim) :
    X.L.complexEmbedding ((X.adjoinWireDatum E false).unit i) = Cd.compUnit R'.ι i () :=
  (X.unitVecC_eq i).symm

/-- **The opening of the member realizing the value at the unit** is the frame coordinates after the unit head
diagram beside the identity, after the member, after the unit of the old frame beside the identity, in the
coordinates of the record words. -/
theorem lineOpenR_realBankMember {l l' : List Bool}
    (Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l'))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l)) ℂ) :
    lineOpenR R'.ι (.prod .ref (.word (l'.map (cl)))) * realBankMember Y N R' X E Mb =
      ((((Jw S.outer N.G N.mixed Cd R')ᴴ * unitHeadMat S.outer N.G N.mixed Cd Y.O (newWord S.outer N.G N.mixed Cd)
          (places S.outer N.G N.mixed Cd Y.O) (places_get S.outer N.G N.mixed Cd Y.O)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (wireBase Y l')) (Fine.wordTy (YB) (wireBase Y l')) ℂ)) * Mb *
        ((Matrix.of fun (_ : S.outer.Tup Y.O.sort) (_ : Unit) => (1 : ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (wireBase Y l)) (Fine.wordTy (YB) (wireBase Y l)) ℂ))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (wireEquiv Y N R' X E l'))
        ((wireEquiv Y N R' X E l).trans (Equiv.punitProd _).symm) := by
  have hw : ∀ x, mat (N.family.wordUnit (oldW)) x () = 1 := fun x => by
    have h : mat (N.family.wordUnit (oldW)) ((tupO).symm (tupO x)) () = 1 :=
      congrFun (congrFun (FrameChain.wordUnit_tup S.outer N.G N.mixed Y.O) (tupO x)) ()
    rwa [Equiv.symm_apply_apply] at h
  have ha : mat (H0) ⊗ₖ (1 : Matrix ((WI) (l'.map (cl))) ((WI) (l'.map (cl))) ℂ) =
      (unitHeadMat S.outer N.G N.mixed Cd Y.O (newWord S.outer N.G N.mixed Cd) (places S.outer N.G N.mixed Cd Y.O)
        (places_get S.outer N.G N.mixed Cd Y.O) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (wireBase Y l')) (Fine.wordTy (YB) (wireBase Y l')) ℂ)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (wireEquiv Y N R' X E l'))
        (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l')) := by
    ext ⟨t, w⟩ ⟨x, w'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, (wireEquiv Y N R' X E l').injective.eq_iff, unitHeadMat]
  have hb : ((mat (N.family.wordUnit (oldW))) ⊗ₖ (1 : Matrix ((WI) (l.map (cl))) ((WI) (l.map (cl))) ℂ)).submatrix id
        (Equiv.punitProd _).symm =
      ((Matrix.of fun (_ : S.outer.Tup Y.O.sort) (_ : Unit) => (1 : ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (wireBase Y l)) (Fine.wordTy (YB) (wireBase Y l)) ℂ)).submatrix
        (Equiv.prodCongr (tupO) (wireEquiv Y N R' X E l))
        ((wireEquiv Y N R' X E l).trans (Equiv.punitProd _).symm) := by
    ext ⟨x, w'⟩ w
    change mat (N.family.wordUnit (oldW)) x () * (1 : Matrix ((WI) (l.map (cl))) ((WI) (l.map (cl))) ℂ) w' w =
      1 * (1 : Matrix (Fine.wordTy (YB) (wireBase Y l)) (Fine.wordTy (YB) (wireBase Y l)) ℂ)
        (wireEquiv Y N R' X E l w') (wireEquiv Y N R' X E l w)
    rw [hw, Matrix.one_apply, Matrix.one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hc : lineOpenR R'.ι (.prod .ref (.word (l'.map (cl)))) =
      (R'.ιᴴ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (wireBase Y l')) (Fine.wordTy (YB) (wireBase Y l')) ℂ)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (wireEquiv Y N R' X E l'))
        (Equiv.prodCongr (Equiv.refl _) (wireEquiv Y N R' X E l')) :=
    kron_one_reindex R'.ιᴴ (wireEquiv Y N R' X E l')
  unfold realBankMember
  rw [ha, hb, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc]
  erw [Matrix.submatrix_mul_equiv]
  rw [kron_one_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The value at the unit of the realization of a member of the bank of the cell is realized at the member frame
placement of the datum with the wire** (Lemmas 13.19, 15.17 and 17.24), for a member commuting with the regular
projection of the old reference. -/
theorem uRealized_realBank {l l' : List Bool}
    {Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l'))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    (hMb : Mb ∈ (BBY).mem (wireBase Y l) (wireBase Y l')) (hreg : Fine.FrameBank.Regular (R := Y.O.res) Mb) :
    (WFP).URealized R'.ι (X.adjoinWireDatum_laws E false) (realBank Y N R' X E hK hO Mb hMb) := by
  refine ⟨realBankMember Y N R' X E Mb, shapeMem_realBankMember Y N R' X E Np xfer roots conj keep positive hMb, ?_⟩
  have hU := RecordDatum.unitRead_recordWordRealizeAtL (X.adjoinWireDatum_laws E false)
    (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R') (realize_hm N R' X E) (wireEquiv Y N R' X E l)
    (wireEquiv Y N R' X E l') hK (oldUnitCol_overL Y N R' X hO) (cmp_overL Y N R' X hO hMb) (realize_hη N R' X E)
  rw [realBank, realMat, hU]
  erw [chainK_cmp_unitCol S.outer N.G N.mixed Cd Y.O R' Mb hreg]
  exact lineOpenR_realBankMember Y N R' X E Mb

open scoped Notation.LObjY Notation.EActY

set_option hygiene false in
local notation "PFW" => (Cr).adjoinWirePhysFrame (fullC) (ewC) Cd R' X E false C positive

end RNatCell

end SymPlGH.Evaluation.Odd.Record
