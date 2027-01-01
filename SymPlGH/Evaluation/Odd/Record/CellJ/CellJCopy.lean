module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCopyCentral
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyField
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The copies of the comparison codes at the comparison sorts (Lemmas 15.17 and 13.19)

Lemma 15.17 (the comparison code on the physical pair), Lemma 15.17 (the copy
`√d_B (γ_i ⊗ 1)(m^* η)` at a slot), Lemma 15.17 (the sub-code on an isometry into the range),
Lemma 13.19 (opened points).

At the comparison sort `comp j` of the codes of the cell at their left letters with the comparison codes on their
sub-codes (`sortsLeftD`), the code is the sub-code `cellDiagCode (Dd j)` of the comparison code on the isometry
`Dm` of its data into the range, and its isometry into the opened word is `emb Dm` (`sortsLeftD_emb_comp`). So:

* `jCopy j i`: **the copy of the comparison code at the slot `i` of the sort `comp j`**, `sortCopy` at `ρ = Dm`: the
  state `√d_B Σ_{h,h'} (m_D^* η_D)(h,h') F(col h') ∘ r(γ_i(e_h))`, `col h'` the compressed vectors `Dm(·, h')`;
* `obimod_jCopy`: **the copy is an opened bimodule map** (the opened-points property of Lemma 15.17 at the comparison
  sorts), from `obimod_sortCopy_opened`: the sub-code is on its whole space, `emb Dm` is the isometry of the opened
  sub-code with its old-natural range, the old codes cross it by restriction, and the new codes slide along it by
  their crossings (`CrossLaws.keep_e`);
* `unitValC_jCopy_pinned`: **its value at the unit in pinned copy form** `Σ_(h,h') (Σ_t R(K p_t) ⊗ ζ_(t,h'))
  (κ_(h,h') R(γ_i(e_h)) ⊗ 1)`, `ζ_(t,h')(z) = Dm((t, z), h')`;
* `unitValC_ocut_otwist_sortCopy`: **the cut by `c₀` of the twist by `g` of a copy is
  `Σ_((t, h), h') (α_g R(K p_t) α_g⁻¹) (L_(c₀) α_g R(γ_i(e_h)) α_g⁻¹) ⊗ κ_(h,h') ζ_(t,h')`**, a sum of products of
  twisted pins and cut twisted images against columns; `obimod_ocut_otwist_jCopy`: the cut by a central element of a
  twist of the copy is an opened bimodule map;
* `centreCopy_eq_sortCopy`: the copy of the centre is `sortCopy` at its code on its range (`ρ = rangeIso`), and
  `obimod_centreCopy_sortsLeftD`: the copy of the centre is an opened bimodule map at the same codes of the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Cuts of twists of pinned copy forms -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cut of the twist of a map in pinned copy form**: if `U(f) = Σ_p (Σ_t B_t ⊗ ζ_(t,p)) (R_p ⊗ 1)`, then
`U(ocut z (otwist g f)) = Σ_(t,p) (L_z α_g (B_t R_p) α_g⁻¹) ⊗ ζ_(t,p)`. -/
theorem unitValC_ocut_otwist_pinned (g : R.Perms) (z : R.Reg → L.K) {u v : List (Fin R.letters)} (f : R.OMap u v)
    {T Pp : Type} [Fintype T] [Fintype Pp] (B : T → Matrix R.Reg R.Reg ℂ)
    (ζ : T → Pp → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) ℂ) (Rm : Pp → Matrix R.Reg R.Reg ℂ)
    (hU : R.unitValC laws f =
      ∑ p, (∑ t, B t ⊗ₖ ζ t p) * (Rm p ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ))) :
    R.unitValC laws (ocut R z (otwist laws g f)) =
      ∑ q : T × Pp, (R.leftMulC z * (R.slotAction g).map L.complexEmbedding * (B q.1 * Rm q.2) *
        (R.slotAction g⁻¹).map L.complexEmbedding) ⊗ₖ ζ q.1 q.2 := by
  have hk : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix R.Reg R.Reg L.K),
      (A ⊗ₖ (1 : Matrix Y Y L.K)).map L.complexEmbedding = A.map L.complexEmbedding ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intro Y _ _ A
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite L.complexEmbedding]
  have e : R.unitValC laws (otwist laws g f) = (slotTwist g (atUnit (R.regAlgebra laws) f)).map L.complexEmbedding :=
    congrArg (fun M => M.map L.complexEmbedding) (atUnit_otwist laws g f)
  have hU' : (atUnit (R.regAlgebra laws) f).map L.complexEmbedding =
      ∑ p, (∑ t, B t ⊗ₖ ζ t p) * (Rm p ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) := hU
  rw [unitValC_ocut, e, slotTwist, Matrix.map_mul, Matrix.map_mul, hk, hk, hU', Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

include laws in
/-- **Right multiplications in the complex coordinates commute with the left multiplications.** -/
theorem leftMulC_comm_frobRight {m' : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m' i (a, b)) (z : R.Reg → L.K) (b : Matrix R.Reg Unit ℂ) :
    R.leftMulC z * Fine.frobRight m' b = Fine.frobRight m' b * R.leftMulC z := by
  have key : ∀ s, (R.rightMul (Pi.single s 1)).map L.complexEmbedding * R.leftMulC z =
      R.leftMulC z * (R.rightMul (Pi.single s 1)).map L.complexEmbedding := fun s => by
    rw [leftMulC, ← Matrix.map_mul, ← Matrix.map_mul, rightMul_comm_leftMul laws]
  have hfr : Fine.frobRight m' b = ∑ s, b s () • (R.rightMul (Pi.single s 1)).map L.complexEmbedding := by
    ext i c
    simp only [Fine.frobRight, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      RecordDatum.rightMul, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hm]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [hfr, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, key]

/-- A product of a left multiplication, a conjugated right factor and a conjugated image splits into the conjugated
factor and the left multiplication of the conjugated image when they commute. -/
theorem conj_mul_split {n : Type} [Fintype n] [DecidableEq n] (Lz α αi B Rm : Matrix n n ℂ) (hα : αi * α = 1)
    (hc : Lz * (α * B * αi) = α * B * αi * Lz) : Lz * α * (B * Rm) * αi = α * B * αi * (Lz * (α * Rm * αi)) := by
  calc Lz * α * (B * Rm) * αi = Lz * (α * B * αi) * (α * Rm * αi) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc αi α, hα, Matrix.one_mul]
    _ = α * B * αi * Lz * (α * Rm * αi) := by rw [hc]
    _ = _ := by simp only [Matrix.mul_assoc]

end RecordDatum

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Notation.LObjY Notation.YB Notation.AlphY Notation.Rn Notation.RLaws Notation.Cfc

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

section Generic

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u} {Kc : FrobCode}
  (ρ : Matrix K.code.H Kc.H ℂ) (zs : N.τ) (hZ : N.G.code zs = Kc)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

include E hK hO in
/-- **The bundle columns of a code are over the field of the record** when `ρ` and the old reference are. -/
theorem sortCol_overL (hρ : MatOverL X.L ρ) (a : Kc.H) : MatOverL X.L (sortCol Y ρ a) := by
  have hm := oldMul_overL Y N R' X E hK
  have hv : ∀ z, MatOverL X.L (sortColVec Y ρ a z) := fun z =>
    (hO.conjTranspose X.conj X.hconj).mul fun τ _ => hρ _ a
  unfold sortCol
  refine MatOverL.sum _ fun y _ => MatOverL.sum _ fun z _ => MatOverL.kron ?_ (MatOverL.single _ _)
  intro i j
  simp only [frobRight, Matrix.of_apply]
  exact Subring.sum_mem _ fun t _ => Subring.mul_mem _ (hm i (j, t)) (hv z t ())

include E hK hO in
/-- **The entries of the copies lie in the field of the record** (`SortCopyField`) when the field contains the
entries of the product and the unit of the code, of `ρ`, of the coordinates of the resolution and of the slot
embeddings, and of the old reference. -/
theorem sortCopyField_of (hm : MatOverL X.L Kc.m) (hη : MatOverL X.L Kc.η) (hρ : MatOverL X.L ρ)
    (hR : MatOverL X.L R'.ι) (hg : ∀ s x, MatOverL X.L (Cd.gmat s x)) :
    SortCopyField Y N R' ρ zs hZ X where
  vec h h' := conjTranspose_mul_overL X.conj X.hconj hm hη (h, h') ()
  image i _ t := copyImage_overL X.conj X.hconj R' hR hg (Sum.inr zs) i _ t
  col a := sortCol_overL Y N R' ρ X E hK hO hρ a

set_option maxHeartbeats 1600000 in
/-- **The cut of the twist of a copy, in pinned factors** (Section 15): with `α_g` the slot action of `g`,
`U(ocut z (otwist g c_i)) = Σ_((t, h), h') (α_g R(K p_t) α_g⁻¹) (L_z α_g R(γ_i(e_h)) α_g⁻¹) ⊗ κ_(h,h') ζ_(t,h')`,
`κ_(h,h') = √d_B (m^* η)(h, h')`, `ζ_(t,h')(z) = ρ((t, z), h')`: a sum of products of a twisted pin and the cut of a
twisted image against the columns. -/
theorem unitValC_ocut_otwist_sortCopy (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (g : (Rn).Perms) (z : (Rn).Reg → X.L.K) :
    (Rn).unitValC (RLaws) (RecordDatum.ocut (Rn) z (RecordDatum.otwist (RLaws) g (sortCopy E hK hO hF root i))) =
      ∑ q : (S.outer.Tup (Fine.lastTwo Y.O.sort) × Kc.H) × Kc.H,
        (((Rn).slotAction g).map X.L.complexEmbedding *
            (show Matrix (Rn).Reg (Rn).Reg ℂ from
              frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res q.1.1)) *
            ((Rn).slotAction g⁻¹).map X.L.complexEmbedding *
          ((Rn).leftMulC z * (((Rn).slotAction g).map X.L.complexEmbedding *
            ((Rn).rightMul (fun t => (hF.image i q.1.2 t).choose)).map X.L.complexEmbedding *
            ((Rn).slotAction g⁻¹).map X.L.complexEmbedding))) ⊗ₖ
        (X.L.complexEmbedding (root * (hF.vec q.1.2 q.2).choose) •
          (Matrix.of fun z _ => ρ (q.1.1, wireEquiv Y N R' X E ((AlphY).rword U) z) q.2 :
            Matrix (WordIdx (Rn).letterDim (((AlphY).rword U).map (X.cellWireLetter R' E)))
              (WordIdx (Rn).letterDim []) ℂ)) := by
  have hU := unitValC_sortCopy_pinned Y N R' ρ zs hZ X E hK hO hF root i
  have h1 := RecordDatum.unitValC_ocut_otwist_pinned (RLaws) g z (sortCopy E hK hO hF root i)
    (fun t => (show Matrix (Rn).Reg (Rn).Reg ℂ from frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t)))
    (fun t (p : Kc.H × Kc.H) => (Matrix.of fun z _ => ρ (t, wireEquiv Y N R' X E ((AlphY).rword U) z) p.2 :
      Matrix (WordIdx (Rn).letterDim (((AlphY).rword U).map (X.cellWireLetter R' E)))
        (WordIdx (Rn).letterDim []) ℂ))
    (fun p => X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
      ((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding) hU
  rw [h1]
  refine (Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ fun q => ?_)
  obtain ⟨t, h, h'⟩ := q
  have hα : ((Rn).slotAction g⁻¹).map X.L.complexEmbedding * ((Rn).slotAction g).map X.L.complexEmbedding = 1 := by
    rw [← Matrix.map_mul, (Rn).slotAction_inv_mul (RLaws) g, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj := (Rn).slotAction_conj_frobRight (RLaws) g (realize_hm N R' X E)
    (show Matrix (Rn).Reg Unit ℂ from (Cfc).K * pairPinCol Y.O.res t)
  have hc := RecordDatum.leftMulC_comm_frobRight (RLaws) (realize_hm N R' X E) z
    (((Rn).slotAction g).map X.L.complexEmbedding * (show Matrix (Rn).Reg Unit ℂ from (Cfc).K * pairPinCol Y.O.res t))
  rw [← hconj] at hc
  have hs := RecordDatum.conj_mul_split ((Rn).leftMulC z) (((Rn).slotAction g).map X.L.complexEmbedding)
    (((Rn).slotAction g⁻¹).map X.L.complexEmbedding) (frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t))
    (((Rn).rightMul (fun t => (hF.image i h t).choose)).map X.L.complexEmbedding) hα hc
  simp only [Equiv.prodAssoc_symm_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker,
    Matrix.kronecker_smul]
  rw [hs]

variable {Y N R' X} in
/-- **The field data of the copies of the centre are those of its code on its range.** -/
theorem CentreCopyField.toSort {zc : N.τ} {hZc : N.G.code zc = K.codeR} (hF : CentreCopyField Y N R' K zc hZc X) :
    SortCopyField Y N R' K.rangeIso zc hZc X :=
  ⟨hF.vec, hF.image, hF.col⟩

end Generic

/-! ### The comparison sorts of the codes of the cell with the comparison codes on their sub-codes -/

open scoped Notation.DtD Notation.ND_cellJ

variable {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}

variable {Y} (sc Dd) in
/-- The compressed vectors of the sub-code at a comparison sort, read in the coordinates of the sub-code. -/
abbrev diagRho (j : Fin 2) : Matrix (sc (.comp j)).K.code.H (cellDiagCode (Dd j)).H ℂ := (Dd j).Dm

/-- **The code of the new codes at a comparison sort is the sub-code of the comparison code.** -/
theorem sortsLeftD_G_comp (L : CrossLaws (DtD)) (j : Fin 2) : (ND).G.code (RNatSort.comp j) = cellDiagCode (Dd j) :=
  rfl

/-- **The isometry of the sub-code at a comparison sort into the opened word is `emb Dm`.** -/
theorem sortsLeftD_emb_comp (j : Fin 2) :
    (sc (.comp j)).K.emb * diagRho sc Dd j = (DtD (RNatSort.comp j)).emb := by
  show _ = (sc (.comp j)).K.emb * (sc (.comp j)).K.rangeIso * (Dd j).v
  rw [Matrix.mul_assoc, (Dd j).w_v]
  rfl

/-- **Every code of the new codes with the comparison codes on their sub-codes is on its whole space.** -/
theorem sortsLeftD_family_P (L : CrossLaws (DtD)) : ∀ s, ((ND).family.code s).P = 1
  | Sum.inl b => family_outer_P _ b
  | Sum.inr .grade => codeR_P_eq_one Y (sc .grade).K
  | Sum.inr .centre => codeR_P_eq_one Y (sc .centre).K
  | Sum.inr (.comp _) => rfl

variable (L : CrossLaws (DtD)) {Cd : (ND).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((ND).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (ND).charged) (ND).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (j : Fin 2)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (ND).G (ND).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

variable {Y L R' X j} in
/-- **The copy of the comparison code at a slot of the comparison sort `comp j`** (Lemma 15.17): the copy of
the sub-code `cellDiagCode (Dd j)` on the compressed vectors `Dm`. -/
abbrev jCopy (hF : SortCopyField Y (ND) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X)
    (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j))))) :
    (Rn).OMap [] (cellWord Y (ND) R' X E (sc (.comp j)).U) :=
  sortCopy (Kc := cellDiagCode (Dd j)) E hK hO hF root i

/-- **The old codes cross the sub-code at a comparison sort by restriction to `emb Dm`.** -/
theorem sortsLeftD_mixOld :
    SortMixOld Y (ND) (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) := by
  intro s a b
  rw [sortsLeftD_emb_comp Y j]
  ext h₁ h₂
  simp only [Matrix.submatrix_apply, sortCast, Equiv.cast_apply]
  rfl

/-- **The new codes slide along `emb Dm` into their crossings with the sub-code at a comparison sort**
(`CrossLaws.keep_e`). -/
theorem sortsLeftD_slide (t : RNatSort) (a b : ((DtD) t).code.H) :
    passageBlock (((DtD) t).cable (keptWord Y (sc (.comp j)).U)) a b * ((sc (.comp j)).K.emb * diagRho sc Dd j) =
      ((sc (.comp j)).K.emb * diagRho sc Dd j) *
        (passageBlock ((ND).family.T (Sum.inr t) (Sum.inr (RNatSort.comp j))) a b).submatrix
        (sortCast (ND) (Kc := cellDiagCode (Dd j)) (RNatSort.comp j) (sortsLeftD_G_comp Y L j)).symm
        (sortCast (ND) (Kc := cellDiagCode (Dd j)) (RNatSort.comp j) (sortsLeftD_G_comp Y L j)).symm := by
  have hS := restrictProbePassage_block_slide_of_projection _ _ ((DtD) (RNatSort.comp j)).embIso
    (L.keep_e (DtD) t (RNatSort.comp j)) a b
  rw [sortsLeftD_emb_comp Y j]
  exact hS

/-- **The copy of the comparison code at every slot of a comparison sort is an opened bimodule map** (Lemma 15.17; the
opened-points property at the comparison sorts). -/
theorem obimod_jCopy (hF : SortCopyField Y (ND) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X)
    (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j))))) :
    (Rn).OBimod (RLaws) (jCopy E hK hO hF root i) := by
  have hiso : ((sc (.comp j)).K.emb * diagRho sc Dd j)ᴴ * ((sc (.comp j)).K.emb * diagRho sc Dd j) = 1 := by
    rw [sortsLeftD_emb_comp Y j]
    exact ((DtD) (RNatSort.comp j)).embIso
  have hE : CodeFamily.Carrier.Hom (oldCarrier S (keptWord Y (sc (.comp j)).U))
      (oldCarrier S (keptWord Y (sc (.comp j)).U))
      (((sc (.comp j)).K.emb * diagRho sc Dd j) * ((sc (.comp j)).K.emb * diagRho sc Dd j)ᴴ) := by
    rw [sortsLeftD_emb_comp Y j]
    exact ((DtD) (RNatSort.comp j)).oldE
  exact obimod_sortCopy_opened Y (DtD) L R' X E (Kc := cellDiagCode (Dd j)) (diagRho sc Dd j) (RNatSort.comp j)
    (sortsLeftD_G_comp Y L j) hK hO (sortsLeftD_family_P Y L) rfl hiso hE (sortsLeftD_mixOld Y L j)
    (sortsLeftD_slide Y L j) hF root i

/-- **The cut by a central element of a twist of the copy of the comparison code is an opened bimodule map.** -/
theorem obimod_ocut_otwist_jCopy
    (hF : SortCopyField Y (ND) R' (diagRho sc Dd j) (RNatSort.comp j) (sortsLeftD_G_comp Y L j) X)
    (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j))))) (g : (Rn).Perms)
    {z : (Rn).Reg → X.L.K} (hz : (Rn).IsCentral z) :
    (Rn).OBimod (RLaws) (RecordDatum.ocut (Rn) z (RecordDatum.otwist (RLaws) g (jCopy E hK hO hF root i))) :=
  RecordDatum.obimod_ocut hz (RecordDatum.obimod_otwist (RLaws) g (obimod_jCopy Y L R' X E j hK hO hF root i))

/-- **The copy of the centre at the codes of the cell with the comparison codes on their sub-codes is an opened
bimodule map** (Lemma 15.17), at every slot. -/
theorem obimod_centreCopy_sortsLeftD (hF : CentreCopyField Y (ND) R' (sc .centre).K RNatSort.centre rfl X)
    (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    (Rn).OBimod (RLaws) (centreCopy E hK hO hF root i) := by
  show (Rn).OBimod (RLaws) (sortCopy E hK hO hF.toSort root i)
  refine obimod_sortCopy_opened Y (DtD) L R' X E (Kc := (sc .centre).K.codeR) (sc .centre).K.rangeIso RNatSort.centre
    rfl hK hO
    (sortsLeftD_family_P Y L) (codeR_P_eq_one Y _) (sc .centre).K.embR_iso (sc .centre).Hd.oldE ?_ ?_ hF.toSort
    root i
  · intro s a b
    ext h₁ h₂
    simp only [Matrix.submatrix_apply, sortCast, Equiv.cast_apply]
    rfl
  · intro t a b
    exact restrictProbePassage_block_slide_of_projection _ _ ((DtD) RNatSort.centre).embIso
      (L.keep_e (DtD) t RNatSort.centre) a b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
