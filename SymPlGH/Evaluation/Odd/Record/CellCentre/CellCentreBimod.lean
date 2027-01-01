module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreOrbit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeLeft
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodOfHom
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysRealize
public import SymPlGH.Evaluation.Odd.Fine.RefChainNaturalGen
public import SymPlGH.Evaluation.Odd.Codes.FrameChainGenerators
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy of the centre is a bimodule map when its realized matrix is natural (Lemma 15.17)

Lemma 15.17 (the lifted block unit `p̂_i` as an opened bimodule map), Lemma 13.19 and Section 15 (the opened right
action through a passage).

* `RecordDatum.olin_of_natural`: an opened map whose value at the unit is a matrix between the openings, conjugated
  by the word wires, passes the right multiplications as soon as the matrix commutes with the opened right actions of
  the left multiplications through the passages of the two words;
* `copyMat`: the matrix of the copy `c_i` between the openings of the empty word and of the host word,
  `√d_B Σ_{h,h'} (m^* η)(h,h') realize(col h') (R_{γ_i(e_h)} ⊗ 1)`; `unitValC_centreCopy`: the value of the copy at
  the unit is `copyMat` between the word wires;
* `obimod_centreCopy_of_natural`: the copy is an opened bimodule map as soon as `copyMat` commutes with the right
  actions of the regular frame through the passages of the extra words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {cY : Matrix (Y × X) (X × Y) ℂ} {cZ : Matrix (Z × X) (X × Z) ℂ}

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ} {η' : Matrix (Fin Rr.rdim) Unit ℂ}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (hη : ∀ i, η' i () = Rr.unitVecC i)

include hm hη in
/-- **An opened map whose value at the unit is a matrix natural for the opened right actions passes the right
multiplications.** -/
theorem olin_of_natural (f : Rr.OMap u v) (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
    {cY : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ} {cZ : Matrix (Z × Fin Rr.rdim) (Fin Rr.rdim × Z) ℂ}
    (hcY : WordPassAt laws cY u eu) (hcZ : WordPassAt laws cZ v ev) {M : Matrix (Fin Rr.rdim × Z) (Fin Rr.rdim × Y) ℂ}
    (hX : Rr.unitValC laws f = wordWire ev * M * (wordWire eu)ᴴ)
    (hM : ∀ x : Rr.Reg → L.K, M * Fine.openedRight m' η' cY (Rr.leftMulC x) =
      Fine.openedRight m' η' cZ (Rr.leftMulC x) * M) :
    Rr.OLin laws f := by
  intro x
  have h : Rr.unitValC laws f * Rr.openedRight laws u (Rr.leftMulC x) =
      Rr.openedRight laws v (Rr.leftMulC x) * Rr.unitValC laws f := by
    rw [openedRight_word_eq_at laws hm hη eu hcY, openedRight_word_eq_at laws hm hη ev hcZ, submatrix_eq_wordWire,
      submatrix_eq_wordWire, hX]
    calc wordWire ev * M * (wordWire eu)ᴴ * (wordWire eu * Fine.openedRight m' η' cY (Rr.leftMulC x) *
          (wordWire eu)ᴴ)
        = wordWire ev * (M * Fine.openedRight m' η' cY (Rr.leftMulC x)) * (wordWire eu)ᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (wordWire eu)ᴴ (wordWire eu), wordWire_iso, Matrix.one_mul]
      _ = wordWire ev * (Fine.openedRight m' η' cZ (Rr.leftMulC x) * M) * (wordWire eu)ᴴ := by rw [hM x]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (wordWire ev)ᴴ (wordWire ev), wordWire_iso, Matrix.one_mul]
  rw [openedRight_leftMulC, openedRight_leftMulC, unitValC, ← Matrix.map_mul, ← Matrix.map_mul] at h
  exact map_injective' h

omit hm hη in
/-- Entrywise formula for a matrix between two word wires. -/
theorem wordWire_mul_mul_apply (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
    (M : Matrix (Fin Rr.rdim × Z) (Fin Rr.rdim × Y) ℂ) (p : Rr.Reg × WordIdx Rr.letterDim v)
    (q : Rr.Reg × WordIdx Rr.letterDim u) :
    (wordWire ev * M * (wordWire eu)ᴴ) p q = M (p.1, ev p.2) (q.1, eu q.2) := by
  simp only [wordWire, Matrix.mul_apply, Matrix.submatrix_apply, conjTranspose_apply, Matrix.one_apply, id,
    apply_ite (Star.star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, wordOpenEquiv, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map]

end RecordDatum

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw

/-- The frame column of the image of a coordinate of the centre at a slot. -/
abbrev centreImageCol (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) : Matrix (Fin k') Unit ℂ :=
  Matrix.of fun t (_ : Unit) => centreImage Y N R' K zs hZ i h t

/-- A term of the matrix of the copy: the realized bundle column after the right multiplication by an image. -/
def copyTerm (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h h' : K.codeR.H) :
    Matrix (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
      (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y [])) ℂ :=
  (Cfc).realizeMat (centreCol Y K h') * (frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h) ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) (wireBase Y [])) (Fine.wordTy (YB) (wireBase Y [])) ℂ))

/-- **The matrix of the copy of the centre** between the openings of the empty word and of the host word:
`√d_B Σ_{h,h'} (m^* η)(h,h') realize(col h') (R_{γ_i(e_h)} ⊗ 1)`. -/
def copyMat (root : ℂ) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    Matrix (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)))
      (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y [])) ℂ :=
  root • ∑ h, ∑ h', centreCopyVec Y K (h, h') () • copyTerm Y N R' K zs hZ X E i h h'

/-- The right multiplication by the lifted image, read in `ℂ`, is the right multiplication of the regular frame by the
image. -/
theorem rightMul_centreImage_map (hF : CentreCopyField Y N R' K zs hZ X) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (h : K.codeR.H) :
    ((Rn).rightMul (fun t => (hF.image i h t).choose)).map X.L.complexEmbedding =
      frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h) := by
  ext a b
  simp only [Matrix.map_apply, RecordDatum.rightMul, Matrix.of_apply, map_sum, map_mul, realize_hm N R' X E,
    frobRight]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hF.image i h t).choose_spec]

set_option maxHeartbeats 2000000 in
/-- **The value at the unit of a term of the copy.** -/
theorem unitValC_copyTerm (hF : CentreCopyField Y N R' K zs hZ X) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (h h' : K.codeR.H) :
    (Rn).unitValC (RLaws) (RecordDatum.ocomp (RLaws)
        (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h') (hF.col h'))
        (RecordDatum.rmulO (RLaws) (fun t => (hF.image i h t).choose))) =
      RecordDatum.wordWire (wireEquiv Y N R' X E ((AlphY).rword U)) * copyTerm Y N R' K zs hZ X E i h h' *
        (RecordDatum.wordWire (wireEquiv Y N R' X E []))ᴴ := by
  have e1 := RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (wireEquiv Y N R' X E [])
    (wireEquiv Y N R' X E ((AlphY).rword U)) hK (oldUnitCol_overL Y N R' X hO) (hF.col h')
  have e2 := rightMul_centreImage_map Y N R' K zs hZ X E hF i h
  ext p q
  rw [RecordDatum.wordWire_mul_mul_apply]
  unfold RecordDatum.unitValC
  rw [RecordDatum.atUnit_ocomp, Matrix.map_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  unfold copyTerm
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
theorem unitValC_centreCopy (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (centreCopy E hK hO hF root i) =
      RecordDatum.wordWire (wireEquiv Y N R' X E ((AlphY).rword U)) *
        copyMat Y N R' K zs hZ X E (X.L.complexEmbedding root) i *
          (RecordDatum.wordWire (wireEquiv Y N R' X E []))ᴴ := by
  ext p q
  have ht := fun h h' => congrFun (congrFun (unitValC_copyTerm Y N R' K zs hZ X E hK hO hF i h h') p) q
  simp only [RecordDatum.unitValC, Matrix.map_apply] at ht
  rw [RecordDatum.wordWire_mul_mul_apply]
  unfold centreCopy copyMat RecordDatum.unitValC
  simp only [Matrix.map_apply, atUnit_smul, RecordDatum.atUnit_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    map_mul, map_sum, ht, (hF.vec _ _).choose_spec]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_)
  refine congrArg (HMul.hMul _) ?_
  exact RecordDatum.wordWire_mul_mul_apply _ _ _ p q

/-- The compressed passage of the regular frame through the carrier of the extra word of a list of letters of the
cell, on the coordinates of its base word. -/
abbrev wirePassOf (l : List Bool) :=
  R'.carrierPass ((X.adjoinWireWordCarrier R' E false (l.map (cw))).ofEquiv (wireEquiv Y N R' X E l).symm)

/-- The opened right action of an element of the regular frame through the passage of the extra word of a list of
letters of the cell. -/
abbrev wireRight (l : List Bool) (a : Matrix (Fin (Rn).rdim) (Fin (Rn).rdim) ℂ) :
    Matrix (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y l)) (Fin (Rn).rdim × Fine.wordTy (YB) (wireBase Y l)) ℂ :=
  Fine.openedRight (Cd.compMul R'.ι) (Cd.compUnit R'.ι) (wirePassOf Y N R' X E l) a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
