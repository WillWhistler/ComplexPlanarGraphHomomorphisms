module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Codes.FrameChainPins
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre of the cell at the slots of its sort (Lemma 15.17)

See Lemma 15.17.

At the cell of a support pair, with the code of the centre of the host on its range (`(zWordCode Y).codeR`) placed as
the new code of a sort `zs` (`N.G.code zs = (zWordCode Y).codeR`):

* `centreImage i a`: the image of the coordinate `a` of the range at the slot `i` of the sort of the centre, a vector of
  the regular frame (Lemma 13.19, `γ_i`);
* `centreCol a`: the column of the coordinate `a` of the range over the whole old reference (the bundle over every
  point pair): at each coordinate of the host word, the right multiplication by the compressed range vector at the
  labels of the last two slots; it commutes with the left multiplications of the old reference (`centreCol_leftLin`);
* `CentreCopyField`: the entries of the copies lie in the field of the record; `centreCopy i`: the copy of the centre
  at the slot `i`, the state `√d_B Σ_{h,h'} (m^* η)(h,h') F(col h') ∘ (right multiplication by γ_i(e_h))`;
* `cellLastRead_offDiag`: the reading at the cell is diagonal in the points of the last two slots;
* `cellTransport_mul_centreCol`, `realNat_ocomp_centreCol`: the transport (and its realization) of an actual
  endomorphism whose reading fixes the range vectors fixes the bundle columns, through the opening by the slots before
  the last two (`Fine.PairOpened`) and `Fine.compress_mul_fix`;
* `centreCopy_e`: **the copy lies on the projection of the host** (`CopyCutData.c_e`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Tuples and matrices opened by the slots before the last two -/

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **A tuple is determined by its labels before the last two slots and at the last two.** -/
theorem tup_eq_of_cellTup {n : ℕ} {sort : Fin (n + 2) → σ} {x x' : F.Tup sort}
    (hb : F.sectorEmb sort x ∘ Fin.castAdd 2 = F.sectorEmb sort x' ∘ Fin.castAdd 2)
    (hl : cellTup F sort x = cellTup F sort x') : x = x' := by
  funext i
  by_cases hi : i.val < n
  · have e := congrFun hb ⟨i.val, hi⟩
    have hi' : (Fin.castAdd 2 (⟨i.val, hi⟩ : Fin n)) = i := Fin.ext rfl
    simp only [Function.comp_apply, hi'] at e
    exact (sectorEmb_eq_iff F sort x x' i).1 e
  · have hj : i.val - n < 2 := by omega
    have hi' : Fin.natAdd n (⟨i.val - n, hj⟩ : Fin 2) = i := Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have e := congrArg (fun z => F.sectorEmb (lastTwo sort) z ⟨i.val - n, hj⟩) hl
    simp only [sectorEmb_cellTup, hi'] at e
    exact (sectorEmb_eq_iff F sort x x' i).1 e

open scoped Kronecker in
/-- **A compressed regular matrix fixing a column fixes the left-linear map whose values at the unit are the
compressed column.** -/
theorem compress_mul_fix {k : ℕ} {T W Y' : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    [Fintype Y'] [DecidableEq Y'] (ι : Matrix T (Fin k) ℂ) (hι : ιᴴ * ι = 1) {m : Matrix (Fin k) (Fin k × Fin k) ℂ}
    {η : Matrix (Fin k) Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix m η 1) (Mb : Matrix (T × W) (T × W) ℂ)
    (rMb : Mb * ((ι * ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * Mb)
    (d : Matrix (T × W) Unit ℂ) (hd : Mb * d = d) {f : Matrix (Fin k × W) (Fin k × Y') ℂ} (hf : LeftLin m f)
    (hT : LeftLin m (ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * Mb * (ι ⊗ₖ (1 : Matrix W W ℂ))))
    (hcol : ∀ z y, fcol η f z y = Matrix.of fun x _ => (ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * d) (x, z) ()) :
    ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * Mb * (ι ⊗ₖ (1 : Matrix W W ℂ)) * f = f := by
  set CT := ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * Mb * (ι ⊗ₖ (1 : Matrix W W ℂ)) with hCT
  have hV : CT * (ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * d) = ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * d := by
    have e1 : (ι ⊗ₖ (1 : Matrix W W ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) = (ι * ιᴴ) ⊗ₖ (1 : Matrix W W ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e2 : (ιᴴ ⊗ₖ (1 : Matrix W W ℂ)) * ((ι * ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) = ιᴴ ⊗ₖ (1 : Matrix W W ℂ) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hι, Matrix.one_mul, Matrix.one_mul]
    calc CT * (ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * d)
        = ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * (Mb * ((ι * ιᴴ) ⊗ₖ (1 : Matrix W W ℂ))) * d := by
          rw [hCT, ← e1]; simp only [Matrix.mul_assoc]
      _ = ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * (Mb * d) := by rw [rMb, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]
      _ = _ := by rw [hd]
  rw [eq_sum_frobRight laws (leftLin_mul hf hT)]
  conv_rhs => rw [eq_sum_frobRight laws hf]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  congr 2
  rw [hcol]
  ext x u
  have e := congrFun (congrFun hV (x, z)) ()
  rw [Matrix.of_apply, ← e]
  simp only [fcol, blockAt, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc := congrFun (congrFun (hcol p.2 y) p.1) u
  simp only [fcol, blockAt, Matrix.mul_apply, Matrix.of_apply] at hc
  rw [← hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  ring

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

open scoped Notation.ZY

include hZ in
/-- The coordinates of the code of the sort of the centre are those of the range of the code of the centre. -/
theorem centreH_eq : (N.family.code (Sum.inr zs)).H = (ZY).codeR.H :=
  congrArg (fun K' : Codes.FrobCode => K'.H) hZ

/-- **The image of a coordinate of the range of the centre at a slot of its sort** (Lemma 13.19, `γ_i`). -/
def centreImage (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (a : (ZY).codeR.H) : Fin k' → ℂ :=
  R'.copyImage (Sum.inr zs) i (cast (centreH_eq Y N K zs hZ).symm a)

open scoped Notation.YB Notation.HostY Notation.AlphY

/-- The value of the bundle column of a coordinate of the range at a coordinate of the host word, a column of the
old reference: the compression of the range vector at the labels of the last two slots. -/
def centreColVec (a : (ZY).codeR.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) : Matrix (Fin Y.O.k) Unit ℂ :=
  (Y.O.res.ι)ᴴ * Matrix.of fun τ (_ : Unit) => (ZY).rangeIso (Fine.cellTup S.outer Y.O.sort τ, z) a

/-- **The bundle column over the whole old reference** (Lemma 15.17): at each coordinate of the host word, the right
multiplication by the compressed range vector at the labels of the last two slots. -/
def centreCol (a : (ZY).codeR.H) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y []))
      ℂ :=
  ∑ y, ∑ z, frobRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) (centreColVec Y K a z) ⊗ₖ Matrix.single z y (1 : ℂ)

/-- **The bundle column commutes with the left multiplications of the old reference.** -/
theorem centreCol_leftLin (a : (ZY).codeR.H) : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (centreCol Y K a) :=
  leftLin_sum _ _ fun y _ => leftLin_sum _ _ fun z _ =>
    leftLin_frobRight_kron (by simpa [CodeFamily.compMul_eq_compMulOf] using Y.O.res.specialDaggerFrobenius) _ z y

variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws

/-- The coproduct of the unit of the code of the centre on its range, `m^* η`. -/
abbrev centreCopyVec : Matrix ((ZY).codeR.H × (ZY).codeR.H) Unit ℂ := ((ZY).codeR.m)ᴴ * (ZY).codeR.η

/-- **The entries of the copies of the centre lie in the field of the record**: the coproduct of the unit, the images
of the coordinates at the slots and the bundle columns. -/
structure CentreCopyField : Prop where
  vec : ∀ h h', centreCopyVec Y K (h, h') () ∈ X.L.complexEmbedding.range
  image : ∀ i h t, centreImage Y N R' K zs hZ i h t ∈ X.L.complexEmbedding.range
  col : ∀ a, MatOverL X.L (centreCol Y K a)

variable {Y N R' K zs hZ X} in
/-- **The copy of the centre at a slot of its sort** (Lemma 15.17: the lifted block unit `p̂_i`):
`√d_B (γ_i ⊗ 1)(m^* η)`
on the realized bundle, `√d_B Σ_{h,h'} (m^* η)(h,h') F(col h') ∘ (right multiplication by γ_i(e_h))`: the state
`y ↦ y c` with `c = √d_B Σ_{h,h'} (m^* η)(h,h') γ_i(e_h) K(col h')`. -/
def centreCopy (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : (Rn).OMap [] (cellWord Y N R' X E U) :=
  root • ∑ h, ∑ h', (hF.vec h h').choose • RecordDatum.ocomp (RLaws)
    (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h') (hF.col h'))
    (RecordDatum.rmulO (RLaws) (fun t => (hF.image i h t).choose))

/-! ### The reading at the cell is diagonal in the points of the last two slots -/

open scoped Notation.EActY Notation.CRY

set_option maxHeartbeats 370000 in
/-- **The reading at the cell of an actual map is diagonal in the points of the last two slots**: it commutes with
their COPY left multiplications (`cellLastRead_left`). -/
theorem cellLastRead_offDiag {U' W' : Detectors.Alpha.AWords (LObjY)} {g : U' ⟶ W'} (hg : g.hom ∈ (EActY).actual)
    {t t' : S.outer.Tup (Fine.lastTwo Y.O.sort)} (ht : t ≠ t') (y : Fine.wordTy (YB) (wireBase Y ((AlphY).rword W')))
    (y' : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U'))) : (CRY) g (t, y) (t', y') = 0 := by
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block (cellLastTwo_ne Y) e i
  have h := cellLastRead_left Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg (Matrix.of fun τ _ => if τ = t' then (1 : ℂ) else 0)
  rw [frobeniusLeftAction_frameMul_two _ hlit] at h
  have e := congrFun (congrFun h (t, y)) (t', y')
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply] at e
  simpa [ht] using e

/-- The range vector of a coordinate at the labels of the last two slots, as a column on the tuples of the opening. -/
def centreDCol (a : (ZY).codeR.H) :
    Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) Unit ℂ :=
  Matrix.of fun x _ => (ZY).rangeIso (Fine.cellTup S.outer Y.O.sort x.1, x.2) a

set_option maxHeartbeats 250000 in
/-- **A matrix opened by the slots before the last two, of a reading fixing the range of the code, fixes the range
columns.** -/
theorem pairOpened_mul_centreDCol {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual)
    {Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) ℂ}
    (hpo : Fine.PairOpened Y.O.sort Mb ((CRY) g))
    (hfix : ∀ t y a, ∑ t', ∑ z, (CRY) g (t, y) (t', z) * (ZY).rangeIso (t', z) a = (ZY).rangeIso (t, y) a)
    (a : (ZY).codeR.H) : Mb * centreDCol Y K a = centreDCol Y K a := by
  ext ⟨τ, y⟩ u
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [centreDCol, Matrix.of_apply]
  rw [Finset.sum_eq_single τ (fun τ' _ hτ => Finset.sum_eq_zero fun z _ => by
    rw [Fine.PairOpened.apply S.outer hpo]
    split_ifs with hb
    · have hl : Fine.cellTup S.outer Y.O.sort τ ≠ Fine.cellTup S.outer Y.O.sort τ' := fun hl =>
        hτ (Fine.tup_eq_of_cellTup S.outer hb hl).symm
      rw [cellLastRead_offDiag Y hg hl, zero_mul]
    · rw [zero_mul]) (by simp)]
  have hfix' := hfix (Fine.cellTup S.outer Y.O.sort τ) y a
  simp only [Fine.PairOpened.apply S.outer hpo, ite_true]
  rw [← hfix', Finset.sum_eq_single (Fine.cellTup S.outer Y.O.sort τ)
    (fun t _ ht => Finset.sum_eq_zero fun z _ => by rw [cellLastRead_offDiag Y hg (Ne.symm ht), zero_mul])
    (by simp)]

open scoped Notation.CTY

/-- The value of the bundle column at the unit is the stacked compressed range vectors. -/
theorem fcol_centreCol (a : (ZY).codeR.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
    (y : Fine.wordTy (YB) (wireBase Y [])) :
    fcol Y.O.res.unitCol (centreCol Y K a) z y = centreColVec Y K a z := by
  have hb : Fine.blockAt (centreCol Y K a) z y =
      frobRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) (centreColVec Y K a z) := by
    ext x x'
    simp only [Fine.blockAt, centreCol, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun z' _ => by simp [hb]) (by simp),
      Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [Fine.fcol, hb, frobRight_unitCol]

/-- The stacked compressed range vectors are the compression of the range column. -/
theorem centreColVec_eq (a : (ZY).codeR.H) (x : Fin Y.O.k) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) :
    centreColVec Y K a z x () =
      ((Y.O.res.ι)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
        (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) ℂ) * centreDCol Y K a) (x, z) () := by
  simp only [centreColVec, centreDCol, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

/-- **The transport of an actual endomorphism whose reading fixes the range of the code fixes its bundle columns.** -/
theorem cellTransport_mul_centreCol {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual)
    (hfix : ∀ t y a, ∑ t', ∑ z, (CRY) g (t, y) (t', z) * (ZY).rangeIso (t', z) a = (ZY).rangeIso (t, y) a)
    (a : (ZY).codeR.H) : (CTY) g * centreCol Y K a = centreCol Y K a := by
  obtain ⟨Mb, -, rMb, hpo, -, hCT⟩ := exists_cellTransport_whole Y hg
  have hLT := realNat_leftLin Y hg
  rw [hCT] at hLT ⊢
  exact Fine.compress_mul_fix Y.O.res.ι Y.O.res.iso Y.O.res.specialDaggerFrobenius Mb rMb (centreDCol Y K a)
    (pairOpened_mul_centreDCol Y K hg hpo hfix a) (centreCol_leftLin Y K a) hLT
    (fun z y => by ext x u; rw [fcol_centreCol, Matrix.of_apply, centreColVec_eq])

/-- **The realization of an actual endomorphism whose reading fixes the range of the code, composed with a bundle
column, is the bundle column.** -/
theorem realNat_ocomp_centreCol {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual)
    (hfix : ∀ t y a, ∑ t', ∑ z, (CRY) g (t, y) (t', z) * (ZY).rangeIso (t', z) a = (ZY).rangeIso (t, y) a)
    (a : (ZY).codeR.H) (hcol : MatOverL X.L (centreCol Y K a)) :
    RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO g hg)
        (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) hcol) =
      realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) hcol := by
  unfold realNat
  rw [ocomp_realMat Y N R' X E hK hO (centreCol_leftLin Y K a) (realNat_leftLin Y hg) hcol _
    (by rw [cellTransport_mul_centreCol Y K hg hfix a]; exact hcol)]
  exact realMat_congr Y N R' X E hK hO (cellTransport_mul_centreCol Y K hg hfix a) _ _

set_option maxHeartbeats 380000 in
/-- **The copy of the centre lies on the projection of the host** (`CopyCutData.c_e`): the host projection is the
realization of an actual endomorphism whose reading fixes the range vectors of the code of the centre. -/
theorem centreCopy_e (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) {g : U ⟶ U} (hg : g.hom ∈ (EActY).actual)
    (hfix : ∀ t y a, ∑ t', ∑ z, (CRY) g (t, y) (t', z) * (ZY).rangeIso (t', z) a = (ZY).rangeIso (t, y) a) :
    RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO g hg) (centreCopy E hK hO hF root i) =
      centreCopy E hK hO hF root i := by
  unfold centreCopy
  rw [ocomp_smul_right, RecordDatum.ocomp_sum_right]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [RecordDatum.ocomp_sum_right]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [ocomp_smul_right, RecordDatum.ocomp_assoc,
    realNat_ocomp_centreCol Y N R' K X E hK hO hg hfix h' (hF.col h')]

end SymPlGH.Evaluation.Odd.Record.RNatCell
