module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNatural
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of a code of the cell at the slots of its sort, for a code on any isometry into the coordinates
Lemmas 15.17 and 13.19

Lemma 15.17 (the copy `√d_B (γ_i ⊗ 1)(m^* η)` of the lifted
block unit), Lemma 13.19 (opened points).

The copy of the centre at a slot (`centreCopy`) reads the code of its sort only through the code `K` on its
coordinates (its product and unit) and the isometry `ρ` of those coordinates into the opened word of the code of the
cell (the range vectors). Both are kept free here: for a code `K` of the cell on the word `U`, any code `Kc` placed as
the code of a sort `zs` and any matrix `ρ` from the coordinates of the opened word of `U` to those of `Kc`,

* `sortImage i a`: the image of a coordinate `a` of `Kc` at the slot `i` of the sort (Lemma 13.19, `γ_i`);
* `sortCol a`: the bundle column of the coordinate `a` over the whole old reference, the right multiplication by the
  compressed range vector `ρ(·, a)` at the labels of the last two slots, left linear (`sortCol_leftLin`);
* `sortCopy i`: the copy at the slot `i`, `√d_B Σ_{h,h'} (m^* η)(h,h') F(col h') ∘ r(γ_i(e_h))`;
* `obimod_sortCopy_of_natural`, `obimod_sortCopy_of_sortCentral`: the copy is an opened bimodule map as soon as its
  matrix commutes with the opened right actions, or as soon as its word vector is central;
* `unitValC_sortCopy_pinned`: **the value at the unit of the copy at the slot `i` is
  `Σ_(h, h') (Σ_t R(K p_t) ⊗ ζ_(t, h')) (κ_(h, h') R(γ_i(e_h)) ⊗ 1)`**, `ζ_(t, h')(z) = ρ((t, z), h')`.

The copy of the centre is the instance at the code of the centre on its range (`ρ = rangeIso`,
`centreCopy_eq_sortCopy`); the copies of the comparison codes on their sub-codes are the instances at the
compressions `ρ = Dm` (`CellJCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

open scoped Notation.LObjY Notation.YB Notation.AlphY Notation.Rn Notation.RLaws Notation.Cfc Notation.cw Notation.NW

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u} {Kc : FrobCode}
  (ρ : Matrix K.code.H Kc.H ℂ) (zs : N.τ) (hZ : N.G.code zs = Kc)

/-! ### The images, the bundle columns and the copies -/

include hZ in
/-- The coordinates of the code of the sort are those of the code `Kc`. -/
theorem sortH_eq : (N.family.code (Sum.inr zs)).H = Kc.H :=
  congrArg (fun K' : Codes.FrobCode => K'.H) hZ

/-- **The image of a coordinate of the code at a slot of its sort** (Lemma 13.19, `γ_i`). -/
def sortImage (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (a : Kc.H) : Fin k' → ℂ :=
  R'.copyImage (Sum.inr zs) i (cast (sortH_eq N zs hZ).symm a)

/-- The value of the bundle column of a coordinate at a coordinate of the host word, a column of the old reference:
the compression of the vector `ρ(·, a)` at the labels of the last two slots. -/
def sortColVec (a : Kc.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) : Matrix (Fin Y.O.k) Unit ℂ :=
  (Y.O.res.ι)ᴴ * Matrix.of fun τ (_ : Unit) => ρ (Fine.cellTup S.outer Y.O.sort τ, z) a

/-- **The bundle column over the whole old reference** (Lemma 15.17): at each coordinate of the host word, the right
multiplication by the compressed vector `ρ(·, a)` at the labels of the last two slots. -/
def sortCol (a : Kc.H) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y []))
      ℂ :=
  ∑ y, ∑ z, frobRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) (sortColVec Y ρ a z) ⊗ₖ Matrix.single z y (1 : ℂ)

/-- **The bundle column commutes with the left multiplications of the old reference.** -/
theorem sortCol_leftLin (a : Kc.H) : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (sortCol Y ρ a) :=
  leftLin_sum _ _ fun y _ => leftLin_sum _ _ fun z _ =>
    leftLin_frobRight_kron (by simpa [CodeFamily.compMul_eq_compMulOf] using Y.O.res.specialDaggerFrobenius) _ z y

variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- The coproduct of the unit of a code, `m^* η`. -/
abbrev sortCopyVec (Kc : FrobCode) : Matrix (Kc.H × Kc.H) Unit ℂ := (Kc.m)ᴴ * Kc.η

/-- **The entries of the copies lie in the field of the record**: the coproduct of the unit, the images of the
coordinates at the slots and the bundle columns. -/
structure SortCopyField : Prop where
  vec : ∀ h h', sortCopyVec Kc (h, h') () ∈ X.L.complexEmbedding.range
  image : ∀ i h t, sortImage N R' zs hZ i h t ∈ X.L.complexEmbedding.range
  col : ∀ a, MatOverL X.L (sortCol Y ρ a)

variable {Y N R' ρ zs hZ X} in
/-- **The copy of a code at a slot of its sort** (Lemma 15.17: the lifted block unit `p̂_i`): `√d_B (γ_i ⊗ 1)(m^* η)` on
the realized bundle, `√d_B Σ_{h,h'} (m^* η)(h,h') F(col h') ∘ (right multiplication by γ_i(e_h))`. -/
def sortCopy (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : (Rn).OMap [] (cellWord Y N R' X E U) :=
  root • ∑ h, ∑ h', (hF.vec h h').choose • RecordDatum.ocomp (RLaws)
    (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (sortCol Y ρ h') (hF.col h'))
    (RecordDatum.rmulO (RLaws) (fun t => (hF.image i h t).choose))

/-! ### The copy as an opened bimodule map -/

/-- **The copy is left linear.** -/
theorem leftLinear_sortCopy (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : (Rn).LeftLinear (sortCopy E hK hO hF root i) := by
  unfold sortCopy
  exact RecordDatum.leftLinear_smul _ (RecordDatum.leftLinear_sum _ fun h _ => RecordDatum.leftLinear_sum _
    fun h' _ => RecordDatum.leftLinear_smul _ (RecordDatum.leftLinear_ocomp (leftLinear_realMat Y N R' X E hK hO _) _))

/-- **The copy commutes with the left multiplications.** -/
theorem leftComm_sortCopy (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : (Rn).LeftComm (RLaws) (sortCopy E hK hO hF root i) := by
  unfold sortCopy
  exact RecordDatum.leftComm_smul _ (RecordDatum.leftComm_sum _ fun h _ => RecordDatum.leftComm_sum _
    fun h' _ => RecordDatum.leftComm_smul _ (RecordDatum.leftComm_ocomp (leftComm_realMat Y N R' X E hK hO _)
      (RecordDatum.leftComm_rmulO _)))

/-- The frame column of the image of a coordinate at a slot. -/
abbrev sortImageCol (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : Kc.H) : Matrix (Fin k') Unit ℂ :=
  Matrix.of fun t (_ : Unit) => sortImage N R' zs hZ i h t

/-- A term of the matrix of the copy: the realized bundle column after the right multiplication by an image. -/
def sortCopyTerm (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h h' : Kc.H) :
    Matrix (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
      (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y [])) ℂ :=
  (Cfc).realizeMat (sortCol Y ρ h') * (frobRight (Cd.compMul R'.ι) (sortImageCol N R' zs hZ i h) ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) (wireBase Y [])) (Fine.wordTy (YB) (wireBase Y [])) ℂ))

/-- **The matrix of the copy** between the openings of the empty word and of the host word:
`√d_B Σ_{h,h'} (m^* η)(h,h') realize(col h') (R_{γ_i(e_h)} ⊗ 1)`. -/
def sortCopyMat (root : ℂ) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    Matrix (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
      (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y [])) ℂ :=
  root • ∑ h, ∑ h', sortCopyVec Kc (h, h') () • sortCopyTerm Y N R' ρ zs hZ X E i h h'

/-- The right multiplication by the lifted image, read in `ℂ`, is the right multiplication of the regular frame by the
image. -/
theorem rightMul_sortImage_map (hF : SortCopyField Y N R' ρ zs hZ X) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (h : Kc.H) :
    ((Rn).rightMul (fun t => (hF.image i h t).choose)).map X.L.complexEmbedding =
      frobRight (Cd.compMul R'.ι) (sortImageCol N R' zs hZ i h) := by
  ext a b
  simp only [Matrix.map_apply, RecordDatum.rightMul, Matrix.of_apply, map_sum, map_mul, realize_hm N R' X E,
    frobRight]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hF.image i h t).choose_spec]

set_option maxHeartbeats 2000000 in
/-- **The value at the unit of a term of the copy.** -/
theorem unitValC_sortCopyTerm (hF : SortCopyField Y N R' ρ zs hZ X) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (h h' : Kc.H) :
    (Rn).unitValC (RLaws) (RecordDatum.ocomp (RLaws)
        (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (sortCol Y ρ h') (hF.col h'))
        (RecordDatum.rmulO (RLaws) (fun t => (hF.image i h t).choose))) =
      RecordDatum.wordWire (wireEquiv Y N R' X E ((AlphY).rword U)) * sortCopyTerm Y N R' ρ zs hZ X E i h h' *
        (RecordDatum.wordWire (wireEquiv Y N R' X E []))ᴴ := by
  have e1 := RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (wireEquiv Y N R' X E [])
    (wireEquiv Y N R' X E ((AlphY).rword U)) hK (oldUnitCol_overL Y N R' X hO) (hF.col h')
  have e2 := rightMul_sortImage_map Y N R' ρ zs hZ X E hF i h
  ext p q
  rw [RecordDatum.wordWire_mul_mul_apply]
  unfold RecordDatum.unitValC
  rw [RecordDatum.atUnit_ocomp, Matrix.map_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  unfold sortCopyTerm
  erw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_equiv (wireEquiv Y N R' X E []) _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := congrFun (congrFun e1 p) (r, y)
  rw [Matrix.map_apply] at h1
  erw [RecordDatum.recordWordRealizeMatAt_apply] at h1
  rw [Matrix.map_apply]
  erw [h1]
  rw [RecordDatum.atUnit_rmulO]
  have h2 := congrFun (congrFun e2 r) q.1
  rw [Matrix.map_apply] at h2
  simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, map_mul, h2, Matrix.one_apply, apply_ite
    X.L.complexEmbedding, map_one, map_zero]
  obtain ⟨q₁, q₂⟩ := q
  cases y
  cases q₂
  rfl

set_option maxHeartbeats 1650000 in
/-- **The value of the copy at the unit is its matrix between the word wires.** -/
theorem unitValC_sortCopy (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (sortCopy E hK hO hF root i) =
      RecordDatum.wordWire (wireEquiv Y N R' X E ((AlphY).rword U)) *
        sortCopyMat Y N R' ρ zs hZ X E (X.L.complexEmbedding root) i *
          (RecordDatum.wordWire (wireEquiv Y N R' X E []))ᴴ := by
  ext p q
  have ht := fun h h' => congrFun (congrFun (unitValC_sortCopyTerm Y N R' ρ zs hZ X E hK hO hF i h h') p) q
  simp only [RecordDatum.unitValC, Matrix.map_apply] at ht
  rw [RecordDatum.wordWire_mul_mul_apply]
  unfold sortCopy sortCopyMat RecordDatum.unitValC
  simp only [Matrix.map_apply, atUnit_smul, RecordDatum.atUnit_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    map_mul, map_sum, ht, (hF.vec _ _).choose_spec]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_)
  refine congrArg (HMul.hMul _) ?_
  exact RecordDatum.wordWire_mul_mul_apply _ _ _ p q

/-- **The copy is an opened bimodule map as soon as its matrix commutes with the opened right actions of the left
multiplications through the passages of the extra words** (Lemma 15.17). -/
theorem obimod_sortCopy_of_natural (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hN : ∀ x : (Rn).Reg → X.L.K,
      sortCopyMat Y N R' ρ zs hZ X E (X.L.complexEmbedding root) i * wireRight Y N R' X E [] ((Rn).leftMulC x) =
        wireRight Y N R' X E ((AlphY).rword U) ((Rn).leftMulC x) *
          sortCopyMat Y N R' ρ zs hZ X E (X.L.complexEmbedding root) i) :
    (Rn).OBimod (RLaws) (sortCopy E hK hO hF root i) :=
  ⟨leftLinear_sortCopy Y N R' ρ zs hZ X E hK hO hF root i, leftComm_sortCopy Y N R' ρ zs hZ X E hK hO hF root i,
    RecordDatum.olin_of_natural (RLaws) (realize_hm N R' X E) (fun j => (realize_hη N R' X E j).symm) _
      (wireEquiv Y N R' X E []) (wireEquiv Y N R' X E ((AlphY).rword U)) (wordPassAt_wireWord Y N R' X E (RLaws) [])
      (wordPassAt_wireWord Y N R' X E (RLaws) ((AlphY).rword U))
      (unitValC_sortCopy Y N R' ρ zs hZ X E hK hO hF root i) hN⟩

/-- **The word vector of the copy**: `Σ_{h,h'} c (m^* η)(h,h') (n_h ⊗ ι) col_{h'}(u ⊗ 1)` on the frame word read along
the places, for the columns `n_h` of the new word carrying the images of the coordinates of the code. -/
abbrev sortWordVec (root : ℂ) (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) :=
  FrameChain.copyWordVec S.outer N.G N.mixed Y.O (Y := Fine.wordTy (YB) (wireBase Y []))
    (fun p : Kc.H × Kc.H => root * sortCopyVec Kc (p.1, p.2) ()) (fun p => nh p.1)
    (fun p => sortCol Y ρ p.2)

/-- **The word vector of the copy is central**: the left multiplication by every column of the frame word read along
the places agrees on it with the full right action of the column through the cable of the carrier of the host word. -/
def SortCentral (root : ℂ) (nh : Kc.H → Matrix ((N.family).word (NW)) Unit ℂ) : Prop :=
  ∀ u : Matrix ((N.family).word ((NW) ++ CopyFrame.oldWord N.τ Y.O.sort)) Unit ℂ,
    (frobeniusLeftAction (wordPairMul (FrobCodeFamily.mat
        ((N.family).wordMul ((NW) ++ CopyFrame.oldWord N.τ Y.O.sort)))) u ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
          (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) ℂ)) * sortWordVec Y N ρ root nh =
      ((hostCarrier Y N R' X E (U := U)).cable ((NW) ++ CopyFrame.oldWord N.τ Y.O.sort))ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
          (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) ℂ) ⊗ₖ
          rightMulM (wordPairMul (FrobCodeFamily.mat ((N.family).wordMul ((NW) ++ CopyFrame.oldWord N.τ Y.O.sort))))
            (fun q => u q ())) *
        (hostCarrier Y N R' X E (U := U)).cable ((NW) ++ CopyFrame.oldWord N.τ Y.O.sort) * sortWordVec Y N ρ root nh

/-- **The column of the new word carrying the image of a coordinate of the code at the slot `i`**: the coordinate at
the place of the point of the slot, the units of the other new codes. -/
abbrev sortSlotCol (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : Kc.H) :
    Matrix ((N.family).word (NW)) Unit ℂ :=
  FrameChain.newSlotCol S.outer N.G N.mixed Cd zs ((Fintype.equivFin (Cd.X (Sum.inr zs))).symm i)
    (cast (sortH_eq N zs hZ).symm h)

/-- **The image of a coordinate of the code at the slot `i` is the element of the new places at its column.** -/
theorem sortImageCol_eq_newElt (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : Kc.H) :
    sortImageCol N R' zs hZ i h =
      (FrameChain.newElt S.outer N.G N.mixed Cd Y.O (NW) (FrameChain.places S.outer N.G N.mixed Cd Y.O)
        (FrameChain.places_get S.outer N.G N.mixed Cd Y.O) R' (sortSlotCol N zs hZ i h) :
          Matrix (Fin k') (Fin k') ℂ) * Cd.compUnit R'.ι :=
  FrameChain.copyImage_newPlace S.outer N.G N.mixed Cd Y.O R' zs i _

/-- **The copy is an opened bimodule map as soon as its word vector is central** (Lemma 15.17;
`CopyCutData.obimod_c`). -/
theorem obimod_sortCopy_of_sortCentral (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (hcent : SortCentral Y N R' ρ X E (X.L.complexEmbedding root) (sortSlotCol N zs hZ i)) :
    (Rn).OBimod (RLaws) (sortCopy E hK hO hF root i) :=
  obimod_sortCopy_of_natural Y N R' ρ zs hZ X E hK hO hF root i fun x =>
    FrameChain.copyFormPair_natural S.outer N.G N.mixed Cd Y.O (FrameChain.places S.outer N.G N.mixed Cd Y.O)
      (FrameChain.places_get S.outer N.G N.mixed Cd Y.O) R' (FrameChain.newWord_disjoint S.outer N.G N.mixed Cd Y.O)
      (FrameChain.newWord_regular S.outer N.G N.mixed Cd) (X.L.complexEmbedding root)
      (fun h h' => sortCopyVec Kc (h, h') ()) (sortImageCol N R' zs hZ i) (sortCol Y ρ)
      (fun h => sortCol_leftLin Y ρ h) (sortSlotCol N zs hZ i) (sortImageCol_eq_newElt Y N R' zs hZ i)
      (hostCarrier Y N R' X E (U := U)) (wirePassOf_nil Y N R' X E) hcent
      ⟨(Rn).leftMulC x, RecordDatum.leftMulC_mem_regularAlg (RLaws) (Cfc).laws (realize_hm N R' X E) x⟩

/-! ### The copy in pinned copy form -/

set_option maxHeartbeats 830000 in
variable {Y N R' ρ zs hZ X} in
/-- **The value of a copy** (Lemma 15.17): `U(c_i) = Σ_(h,h') √d_B (m^* η)(h, h') U(F(col h')) (R(γ_i(e_h)) ⊗ 1)`. -/
theorem unitValC_sortCopy_rmul (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (sortCopy E hK hO hF root i) =
      ∑ p ∈ (Finset.univ : Finset (Kc.H × Kc.H)),
        X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
          ((show Matrix
              ((Rn).Reg × WordIdx (Rn).letterDim (((AlphY).rword U).map (ResolvedChargedData.cellWireLetter R' X E)))
              ((Rn).Reg × WordIdx (Rn).letterDim []) ℂ from
            (Rn).unitValC (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (sortCol Y ρ p.2)
              (hF.col p.2))) *
          (((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding ⊗ₖ
            (1 : Matrix (WordIdx (Rn).letterDim []) (WordIdx (Rn).letterDim []) ℂ))) := by
  have e : sortCopy E hK hO hF root i =
      ∑ p ∈ (Finset.univ : Finset (Kc.H × Kc.H)),
        (root * (hF.vec p.1 p.2).choose) • RecordDatum.ocomp (RLaws)
          (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (sortCol Y ρ p.2) (hF.col p.2))
          (RecordDatum.rmulO (RLaws) (fun t => (hF.image i p.1 t).choose)) := by
    unfold sortCopy
    rw [Finset.smul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [smul_smul]
  rw [e]
  exact RecordDatum.unitValC_sum_ocomp_rmulO _ _ _ _

/-- The value of the bundle column at the unit is the stacked compressed vectors. -/
theorem fcol_sortCol (a : Kc.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
    (y : Fine.wordTy (YB) (wireBase Y [])) :
    fcol Y.O.res.unitCol (sortCol Y ρ a) z y = sortColVec Y ρ a z := by
  have hb : Fine.blockAt (sortCol Y ρ a) z y =
      frobRight (S.outer.compMulOf Y.O.sort Y.O.res.ι) (sortColVec Y ρ a z) := by
    ext x x'
    simp only [Fine.blockAt, sortCol, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun z' _ => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [Fine.fcol, hb, frobRight_unitCol]

set_option maxHeartbeats 800000 in
/-- The value of the bundle column at the unit is the combination of the pins with the vectors `ρ` at the point pairs
as coefficients. -/
theorem fcol_sortCol_pins (a : Kc.H) (z : Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
    (y : Fine.wordTy (YB) (wireBase Y [])) :
    fcol Y.O.res.unitCol (sortCol Y ρ a) z y = ∑ t, ρ (t, z) a • pairPinCol Y.O.res t := by
  rw [fcol_sortCol]
  ext x w
  simp only [sortColVec, pairPinCol, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, frameUnit, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (Fine.cellTup S.outer Y.O.sort τ) (fun t _ ht => by simp [Ne.symm ht])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- **The realized bundle column is pinned** (Lemma 15.17): its value at the unit is
`Σ_t R(K p_t) ⊗ ζ_(t, a)`, `ζ_(t, a)(z) = ρ((t, z), a)` in the coordinates of the record word. -/
theorem unitValC_realMat_sortCol (a : Kc.H) (hcol : MatOverL X.L (sortCol Y ρ a)) :
    (Rn).unitValC (RLaws) (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (sortCol Y ρ a) hcol) =
      ∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
        Matrix.of fun z _ => ρ (t, wireEquiv Y N R' X E ((AlphY).rword U) z) a := by
  have hpin : (Cfc).realizeMat (sortCol Y ρ a) =
      ∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
        (Matrix.of fun z (_ : Fine.wordTy (YB) (wireBase Y [])) => ρ (t, z) a) :=
    indMat_eq_sum_pins (Cd.compMul R'.ι) Y.O.res.unitCol (Cfc).K (sortCol Y ρ a) (pairPinCol Y.O.res)
      (fun t => Matrix.of fun z _ => ρ (t, z) a) (fun z y => fcol_sortCol_pins Y ρ a z y)
  have h0 := RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
    (wireEquiv Y N R' X E []) (wireEquiv Y N R' X E ((AlphY).rword U)) hK (oldUnitCol_overL Y N R' X hO) hcol
  refine h0.trans ?_
  refine Matrix.ext fun p r => ?_
  have h1 := RecordDatum.recordWordRealizeMatAt_apply (Cfc) (wireEquiv Y N R' X E [])
    (wireEquiv Y N R' X E ((AlphY).rword U)) (sortCol Y ρ a) p r
  refine h1.trans ((congrFun (congrFun hpin (p.1, wireEquiv Y N R' X E ((AlphY).rword U) p.2))
    (r.1, wireEquiv Y N R' X E [] r.2)).trans ?_)
  exact sum_kron_submatrix_entry _ _ (wireEquiv Y N R' X E ((AlphY).rword U)) (wireEquiv Y N R' X E []) p r

set_option maxHeartbeats 3200000 in
/-- **The copy at a slot in pinned copy form** (Lemma 15.17): `U(c_i) = Σ_(h, h') (Σ_t R(K p_t) ⊗ ζ_(t, h'))
(κ_(h, h') R(γ_i(e_h)) ⊗ 1)`, `κ = √d_B (m^* η)(h, h')`. -/
theorem unitValC_sortCopy_pinned (hF : SortCopyField Y N R' ρ zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (sortCopy E hK hO hF root i) =
      ∑ p : Kc.H × Kc.H,
        (∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
          Matrix.of fun z _ => ρ (t, wireEquiv Y N R' X E ((AlphY).rword U) z) p.2 :
          Matrix ((Rn).Reg × WordIdx (Rn).letterDim (((AlphY).rword U).map (X.cellWireLetter R' E)))
            ((Rn).Reg × WordIdx (Rn).letterDim []) ℂ) *
        ((X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
            ((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding) ⊗ₖ
          (1 : Matrix (WordIdx (Rn).letterDim []) (WordIdx (Rn).letterDim []) ℂ)) := by
  rw [unitValC_sortCopy_rmul E hK hO hF root i]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [unitValC_realMat_sortCol Y N R' ρ X E hK hO p.2 (hF.col p.2), Matrix.smul_kronecker, Matrix.mul_smul]
  rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell
