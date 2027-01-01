module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBimod
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.RecordChainWhisker
public import SymPlGH.Evaluation.Odd.Codes.FrobCoproductCarrier
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host of the cell through the wire letters pass the copies of the centre (Lemmas 15.16 and 15.17)

Lemma 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre, the lifted block unit `p̂_i`),
Lemma 15.17 (the half-passages through `V` and `Vᵛ`; the bundle columns), Lemmas 13.19 and 13.25 and Section 15.

At the cell, with the code of the centre on its range placed as the new code of the sort `zs`, and the copy
`c_i = √d_B ∑_{h,h'} (m^* η)(h,h') F(col h') ∘ R_{γ_i(e_h)}` of `CellCentreCopy`:

* `passPairMat`: the transport of the passage of the host through a letter of the wire, on the pairs of coordinates;
  `centreWirePass`: the passage of the code of the centre through the carrier of the record letter;
  `PassMovesColumns`: the transported passage moves the bundle columns of the centre past the letter by the blocks of
  that passage (`P (col a ⊗ 1) = ∑_{a'} (1 ⊗ col a') ∘ (1 ⊗ A_{a' a})`, the left tensor product through the old
  passage of the letter);
* `frobRight_centreImage_kron_one`: the right multiplication by `γ_i(e_h)` passes the record letter by the same
  passage of the code Lemma 13.19;
* `passPairMat_copyMatK`: so the realized passage passes the matrix of the copy, both legs of `m^* η` passing the
  letter (`sum_coproductUnit_smul_passageBlock`);
* `cellHostWirePass_centreCopy`: **the passage of the realized host through the letter passes the copy**,
  `P_c (c_i ⊗ 1_c) = 1_c ⊗ c_i`.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.lU

without_info_trees
open scoped Notation.lb

without_info_trees
open scoped Notation.Wb_3

without_info_trees
open scoped Notation.WU

without_info_trees
open scoped Notation.W0_4

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (b : Bool)

/-- **The transport of the passage of the host through a letter of the wire**, on the pairs of coordinates of the
base words of the host and of the letter. -/
def passPairMat : Matrix (Fin Y.O.k × (Wb × WU)) (Fin Y.O.k × (WU × Wb)) ℂ :=
  ((CTY) (cellPassMap Y Pp b)).submatrix (Prod.map id ((WAY) lb lU).symm) (Prod.map id ((WAY) lU lb).symm)

/-- The carrier of the record word of a letter of the wire, on the coordinates of its base word. -/
def wireCarrierOf : N.family.Carrier (Wb) :=
  (X.adjoinWireWordCarrier R' E false (List.map (cw) (lb))).ofEquiv (wireEquiv Y N R' X E lb).symm

/-- **The passage of the code of the centre through the record letter of the wire**, on the coordinates of the range of
the code. -/
def centreWirePass : Matrix (Wb × K.codeR.H) (K.codeR.H × Wb) ℂ :=
  ((wireCarrierOf Y N R' X E b).pass (Sum.inr zs)).submatrix
    (Prod.map id (cast (centreH_eq Y N K zs hZ).symm)) (Prod.map (cast (centreH_eq Y N K zs hZ).symm) id)

/-- **The transport of the passage moves the bundle columns of the centre as the code of the centre passes the record
letter** (Lemma 15.17). -/
def PassMovesColumns : Prop :=
  ∀ a, passPairMat Y Pp b * openWhiskerRight (Wb) (centreCol Y K a) =
    ∑ a', openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y lb)) Y.O.sort Y.O.res.ι)
      (centreCol Y K a') * besideSwap (Fin Y.O.k) (W0) (passageBlock (centreWirePass Y N R' K zs hZ X E b) a' a)

/-- The place of the slot `i` of the sort of the centre. -/
abbrev centrePlace (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : Cd.PlaceQ :=
  ⟨Sum.inr zs, (Fintype.equivFin (Cd.X (Sum.inr zs))).symm i⟩

/-- The image column of the centre at a copy is the image of the cast index at the centre place. -/
theorem centreImageCol_eq (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) :
    centreImageCol Y N R' K zs hZ i h =
      R'.image ⟨Sum.inr zs, cast (centreH_eq Y N K zs hZ).symm h⟩ (centrePlace N zs i) := by
  ext t u
  rfl

/-- The passage of the regular frame through the record word of a letter of the wire. -/
def wirePass : Matrix (Wb × Fin k') (Fin k' × Wb) ℂ := R'.carrierPass (wireCarrierOf Y N R' X E b)

/-- The passage of the wire is unitary. -/
theorem wirePass_unitary :
    (wirePass Y N R' X E b)ᴴ * wirePass Y N R' X E b = 1 ∧ wirePass Y N R' X E b * (wirePass Y N R' X E b)ᴴ = 1 :=
  R'.carrierPass_unitary (wireCarrierOf Y N R' X E b)

/-- The opened right multiplication by the image of a coordinate of the centre through the letter of the wire. -/
def centreOpenedRight (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) :
    Matrix (Fin k' × Wb) (Fin k' × Wb) ℂ :=
  (wirePass Y N R' X E b)ᴴ * ((1 : Matrix (Wb) (Wb) ℂ) ⊗ₖ
    frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h)) * wirePass Y N R' X E b

set_option maxHeartbeats 3600000 in
/-- **The right multiplication by the image of a coordinate of the centre passes the letter of the wire** as the code
of the centre passes it. -/
theorem frobRight_centreImage_kron_one (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h : K.codeR.H) :
    frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h) ⊗ₖ (1 : Matrix (Wb) (Wb) ℂ) =
      ∑ h', centreOpenedRight Y N R' K zs hZ X E b i h' *
        ((1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ passageBlock (centreWirePass Y N R' K zs hZ X E b) h' h) := by
  have hR := R'.frobRight_image_kron_one (wireCarrierOf Y N R' X E b) (Sum.inr zs)
    (cast (centreH_eq Y N K zs hZ).symm h) (centrePlace N zs i)
  refine (congrArg (fun w => frobRight (Cd.compMul R'.ι) w ⊗ₖ (1 : Matrix Wb Wb ℂ))
    (centreImageCol_eq Y N R' K zs hZ i h)).trans (hR.trans ?_)
  rw [← (Equiv.cast (centreH_eq Y N K zs hZ)).sum_comp]
  refine Finset.sum_congr rfl fun h' _ => ?_
  have e1 : centreImageCol Y N R' K zs hZ i (Equiv.cast (centreH_eq Y N K zs hZ) h') =
      R'.image ⟨Sum.inr zs, h'⟩ (centrePlace N zs i) := by
    rw [centreImageCol_eq, Equiv.cast_apply, cast_cast, cast_eq]
  have e2 : passageBlock (centreWirePass Y N R' K zs hZ X E b) (Equiv.cast (centreH_eq Y N K zs hZ) h') h =
      passageBlock ((wireCarrierOf Y N R' X E b).pass (Sum.inr zs)) h' (cast (centreH_eq Y N K zs hZ).symm h) := by
    ext y y'
    simp only [passageBlock, centreWirePass, Matrix.submatrix_apply, Prod.map, id, Equiv.cast_apply, cast_cast,
      cast_eq]
  rw [centreOpenedRight, e1, e2]
  rfl

/-- The passage laws of the code of the centre through the record letter of the wire. -/
theorem centreWirePass_laws : FrobPassLaws K.codeR (centreWirePass Y N R' K zs hZ X E b) :=
  FrobPassLaws.cast hZ ((wireCarrierOf Y N R' X E b).laws (Sum.inr zs))

/-- A term of the matrix of the copy, in the coordinates of the regular frame. -/
def copyTermK (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (h h' : K.codeR.H) :
    Matrix (Fin k' × WU) (Fin k' × W0) ℂ :=
  (Cfc).realizeMat (centreCol Y K h') * (frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h) ⊗ₖ
    (1 : Matrix W0 W0 ℂ))

/-- The matrix of the copy, in the coordinates of the regular frame. -/
def copyMatK (root : ℂ) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) : Matrix (Fin k' × WU) (Fin k' × W0) ℂ :=
  root • ∑ h, ∑ h', centreCopyVec Y K (h, h') () • copyTermK Y N R' K zs hZ i h h'

/-- The old passage of the reference through the base word of a letter of the wire. -/
abbrev oldWirePass : Matrix (Wb × Fin Y.O.k) (Fin Y.O.k × Wb) ℂ :=
  S.outer.compPass (Fine.wordCar (PcY) (wireBase Y (lb))) Y.O.sort Y.O.res.ι

include hK in
/-- The passage of the wire intertwines the tie `K` beside the strand. -/
theorem wirePass_tie : wirePass Y N R' X E b * ((Cfc).K ⊗ₖ (1 : Matrix Wb Wb ℂ)) =
    ((1 : Matrix Wb Wb ℂ) ⊗ₖ (Cfc).K) * oldWirePass Y b :=
  chainK_pass_wireWord Y N R' X E (lb)

/-- The passage of the wire times the multiplication, entrywise. -/
theorem wirePass_mul (y' : Wb) (v x : Fin k') (y : Wb) (y'' : Fin k') :
    ∑ t, wirePass Y N R' X E b (y', v) (t, y) * Cd.compMul R'.ι t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, wirePass Y N R' X E b (y₁, s) (y'', y) * wirePass Y N R' X E b (y', t) (x, y₁) *
        Cd.compMul R'.ι v (t, s) :=
  R'.carrierPass_mul (wireCarrierOf Y N R' X E b) y' v x y y''

include K in
/-- The pair passage matrix is left linear. -/
theorem passPairMat_leftLin : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (passPairMat Y Pp b) :=
  leftLin_submatrix_prodMap (realNat_leftLin Y (cellPassMap_actual Y K Pp b)) _ _

include hK in
/-- **The transported passage of the host through a letter of the wire passes the copy of the centre**, in the
coordinates of the regular frame: the realized passage after the copy tensored with the letter is the copy tensored
on the left with the letter through the passage of the regular frame (Lemma 15.17). -/
theorem passPairMat_copyMatK (hT : PassMovesColumns Y N R' K zs hZ X E Pp b) (root : ℂ)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Cfc).realizeMat (passPairMat Y Pp b) * openWhiskerRight Wb (copyMatK Y N R' K zs hZ root i) =
      openWhiskerLeft (wirePass Y N R' X E b) (copyMatK Y N R' K zs hZ root i) *
        besideSwap (Fin k') W0 (1 : Matrix Wb Wb ℂ) := by
  have hcT := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y (lb)))
  have hw := wirePass_unitary Y N R' X E b
  have hR : ∀ h, frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h) ⊗ₖ (1 : Matrix Wb Wb ℂ) =
      ∑ h', (wirePass Y N R' X E b)ᴴ * ((1 : Matrix Wb Wb ℂ) ⊗ₖ
        frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h')) * wirePass Y N R' X E b *
          ((1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ passageBlock (centreWirePass Y N R' K zs hZ X E b) h' h) :=
    fun h => frobRight_centreImage_kron_one Y N R' K zs hZ X E b i h
  unfold copyMatK copyTermK
  exact (Cfc).realizeMat_mul_whiskerRight_copy (passPairMat Y Pp b) (passPairMat_leftLin Y K Pp b) (centreCol Y K)
    (centreCol_leftLin Y K) (wirePass_tie Y N R' X E hK b) hcT.2 hw.1 hw.2
    (fun a => leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcT.1 hcT.2 (Y.O.res.compPass_mul' _)
      (centreCol_leftLin Y K a))
    (fun a => leftLin_openWhiskerLeft (Cfc).laws hw.1 hw.2 (fun y' v x y'' y => wirePass_mul Y N R' X E b y' v x y y'')
      ((Cfc).leftLin_realizeMat _))
    (passageBlock (centreWirePass Y N R' K zs hZ X E b)) hT
    (fun h => frobRight (Cd.compMul R'.ι) (centreImageCol Y N R' K zs hZ i h)) hR
    (fun h h' => centreCopyVec Y K (h, h') ())
    (fun h₁ h₂ => sum_coproductUnit_smul_passageBlock K.codeR (centreWirePass_laws Y N R' K zs hZ X E b) h₁ h₂) root

include N R' X E in
/-- The coordinates of the record word of the empty list of letters of the cell form a single point. -/
theorem wordTy_nil_subsingleton : Subsingleton W0 :=
  @Equiv.subsingleton _ _ (wireEquiv Y N R' X E []).symm (inferInstanceAs (Subsingleton Unit))

/-- The passage of the host of the cell through the wire is left linear. -/
theorem cellHostWirePass_leftLinear :
    (Rn).LeftLinear (cellHostWirePass Y N R' X E hK hO K Pp b) :=
  (Rn).leftLinear_leftExtend (RLaws) _

set_option maxHeartbeats 600000 in
/-- **The realized passage at the unit is the realized transport on the pairs of coordinates.** -/
theorem map_atUnit_cellHostWirePass (p : (Rn).Reg × WordIdx (Rn).letterDim
      (cellWord Y N R' X E (wireLetterWord Y b) ++ cellHostWord Y N R' X E U))
    (q : (Rn).Reg × WordIdx (Rn).letterDim (cellHostWord Y N R' X E U ++ cellWord Y N R' X E (wireLetterWord Y b))) :
    X.L.complexEmbedding (atUnit ((Rn).regAlgebra (RLaws)) (cellHostWirePass Y N R' X E hK hO K Pp b) p q) =
      (Cfc).realizeMat (passPairMat Y Pp b)
        (p.1, RecordDatum.appendIdx (wireEquiv Y N R' X E (lb)) (cellWordEquiv Y N R' X E U) p.2)
        (q.1, RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (wireEquiv Y N R' X E (lb)) q.2) := by
  have h := congrFun (congrFun (RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
    (passSrcIdx Y N R' X E U b) (passTgtIdx Y N R' X E U b) hK (oldUnitCol_overL Y N R' X hO)
    (realNat_overL Y N R' X hO (cellPassMap_actual Y K Pp b))) p) q
  rw [Matrix.map_apply] at h
  have h2 := RecordDatum.recordWordRealizeMatAt_apply (Cfc) (passSrcIdx Y N R' X E U b) (passTgtIdx Y N R' X E U b)
    ((CTY) (cellPassMap Y Pp b)) p q
  have e := (Cfc).realizeMat_submatrix_prodMap ((CTY) (cellPassMap Y Pp b)) ((WAY) (lb) (lU)).symm
    ((WAY) (lU) (lb)).symm
  unfold cellHostWirePass realNatAt passPairMat
  rw [e]
  exact h.trans h2

include hK hO in
/-- **The passage of the host of the cell through a letter of the wire passes the copies of the centre**
(Lemma 15.17): `P_c (c_i ⊗ 1_c) = 1_c ⊗ c_i`,
when the transported passage moves the bundle columns of the centre as the code of the centre passes the letter. -/
theorem cellHostWirePass_centreCopy (hT : PassMovesColumns Y N R' K zs hZ X E Pp b)
    (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (RLaws) (cellHostWirePass Y N R' X E hK hO K Pp b)
        (RecordDatum.otensor (RLaws) (centreCopy E hK hO hF root i)
          (RecordDatum.oid (RLaws) [X.cellWireLetter R' E b])) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [X.cellWireLetter R' E b])
        (centreCopy E hK hO hF root i) := by
  have := wordTy_nil_subsingleton Y N R' X E
  have hA : ∀ p q, X.L.complexEmbedding (atUnit ((Rn).regAlgebra (RLaws)) (centreCopy E hK hO hF root i) p q) =
      copyMatK Y N R' K zs hZ (X.L.complexEmbedding root) i
        (p.1, cellWordEquiv Y N R' X E U p.2) (q.1, wireEquiv Y N R' X E [] q.2) := by
    intro p q
    have h := congrFun (congrFun (unitValC_centreCopy Y N R' K zs hZ X E hK hO hF root i) p) q
    rw [RecordDatum.wordWire_mul_mul_apply] at h
    exact h
  exact RecordDatum.ocomp_otensor_oid_single (RLaws) (cellWordEquiv Y N R' X E U) (wireEquiv Y N R' X E (lb))
    (wireEquiv Y N R' X E []) (cellHostWirePass_leftLinear Y N R' K X E hK hO Pp b)
    (map_atUnit_cellHostWirePass Y N R' K X E hK hO Pp b) hA (wordPassAt_wireWord Y N R' X E (RLaws) (lb))
    (passPairMat_copyMatK Y N R' K zs hZ X E hK Pp b hT (X.L.complexEmbedding root) i)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
