module

public import SymPlGH.Evaluation.Frames.FrameAmbient
public import SymPlGH.Decision.Spaces.Pair.RangeFrobenius
public import SymPlGH.Decision.Spaces.Pair.EnvelopeEmbedding
public import SymPlGH.Decision.Spaces.Pair.ComponentStrand
public import SymPlGH.Decision.Spaces.Pair.CornerPair

/-!
# The strand of the frame ambient: its COPY algebra and the pair data of the detector

See Section 43 and Lemma 43.6: the pair criterion is applied in detector form over the **entire pointed
regular frame**.
Here `P=F(A)` and `Z_P` is the range of `1_K ⊗ P_zero` in `F(AA)`, using the free product comparisons;
the map `J = 1_K ⊗ √s (P_zero ⊗ 1)(1 ⊗ μ^*)` is isometric by the graded coisometry law in the physical grade
coordinates (Section 17); and (Lemma 43.6) one works on a connected component of the unit, joining two simple units
when there is a nonzero object between
them. This restriction is monoidal, and each self-dual object is self-dual by its
Frobenius pairing (Section 44).

When COPY and its unit are generated on the strand, they open to a special dagger Frobenius algebra of the frame
category (`frameStrandFrobenius`), carried to the envelope and to the frame ambient on the strand
(`ambientStrand`); its product and unit satisfy the naturality equation for the detector of the pair. A generated map
`J : A A → (A A) A` whose image lies in the range of `P ⊗ 1` and with `J* J = 1` opens to an isometry from the
product of two strands to the product of the detector `Z` with the strand (`zJ`). At a central unit component
`o` of `Tc`, with the identity as reordering and the half-braiding of `Z` with the strand, these compress to the
pair data of the strand and `Z` in the corner of `o` (`zPairData`), and the strand is self-dual there by its
Frobenius pairing (`zSelfDual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.ComplexDagger Idempotents
  SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Structure
  SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Words SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

namespace FrameCat

variable {U : FrameCat.Input}

local notation "E" => Mat_.embedding (FrameCat U)

/-! ### The COPY algebra of the strand -/

variable (copy_mem : copyMatrix (Fin (U.F₁.dim ())) ∈ U.F₁.homSpan strand (.tensor strand strand))
  (unit_mem : (Matrix.of fun (_ : Fin (U.F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ U.F₁.homSpan .empty strand)

/-- **The COPY algebra of the strand in the frame category**: product `COPY†`, unit `η`, opened. -/
def frameStrandFrobenius : FrobeniusAlgebra (dagger U) where
  obj := ofWord U strand
  mul := oldHom (U.F₁.adjoint_mem copy_mem)
  unit := oldHom unit_mem
  mul_assoc := (((isOld_oldHom (U.F₁.adjoint_mem copy_mem)).whiskerRight (ofWord U strand)).comp
      (isOld_oldHom (U.F₁.adjoint_mem copy_mem))).eq
    ((isOld_associator_hom (ofWord U strand) (ofWord U strand) (ofWord U strand)).comp (((isOld_oldHom (U.F₁.adjoint_mem copy_mem)).whiskerLeft
      (ofWord U strand)).comp (isOld_oldHom (U.F₁.adjoint_mem copy_mem)))) (by
      have h := copy_assoc_matrix (U.F₁.dim ())
      have e : ofEquiv (Equiv.prodAssoc (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ()))).symm *
          ofEquiv (Equiv.prodAssoc (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ()))) = 1 := by
        rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
      have h2 : (copyMatrix (Fin (U.F₁.dim ())))ᴴ * ((copyMatrix (Fin (U.F₁.dim ())))ᴴ ⊗ₖ
            (1 : Matrix (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) ℂ)) =
          (copyMatrix (Fin (U.F₁.dim ())))ᴴ * ((1 : Matrix (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) ℂ) ⊗ₖ
            (copyMatrix (Fin (U.F₁.dim ())))ᴴ) *
            ofEquiv (Equiv.prodAssoc (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ()))) := by
        rw [← h, Matrix.mul_assoc _ (ofEquiv _), e, Matrix.mul_one]
      exact h2)
  unit_mul := ((isOld_leftUnitor_inv (ofWord U strand)).comp (((isOld_oldHom unit_mem).whiskerRight (ofWord U strand)).comp
      (isOld_oldHom (U.F₁.adjoint_mem copy_mem)))).eq (isOld_id (ofWord U strand)) (by
      have h := copy_unit_left_matrix (U.F₁.dim ())
      rw [Matrix.mul_one] at h
      exact h)
  mul_unit := ((isOld_rightUnitor_inv (ofWord U strand)).comp (((isOld_oldHom unit_mem).whiskerLeft (ofWord U strand)).comp
      (isOld_oldHom (U.F₁.adjoint_mem copy_mem)))).eq (isOld_id (ofWord U strand)) (by
      have h := copy_unit_matrix (U.F₁.dim ())
      rw [Matrix.mul_one] at h
      exact h)
  special := ((isOld_oldHom (U.F₁.adjoint_mem copy_mem)).adjoint.comp
      (isOld_oldHom (U.F₁.adjoint_mem copy_mem))).eq (isOld_id (ofWord U strand)) (by
      exact (congrArg (fun M => (copyMatrix (Fin (U.F₁.dim ())))ᴴ * M)
        (conjTranspose_conjTranspose (copyMatrix (Fin (U.F₁.dim ()))))).trans
        (copy_special_matrix (U.F₁.dim ())))
  frobenius := ((((isOld_oldHom (U.F₁.adjoint_mem copy_mem)).adjoint.whiskerLeft (ofWord U strand)).comp
      ((isOld_associator_inv (ofWord U strand) (ofWord U strand) (ofWord U strand)).comp
        ((isOld_oldHom (U.F₁.adjoint_mem copy_mem)).whiskerRight (ofWord U strand))))).eq
    ((isOld_oldHom (U.F₁.adjoint_mem copy_mem)).comp (isOld_oldHom (U.F₁.adjoint_mem copy_mem)).adjoint) (by
      have h := copy_frobenius_matrix (U.F₁.dim ())
      have h2 : (((copyMatrix (Fin (U.F₁.dim ())))ᴴ ⊗ₖ (1 : Matrix (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) ℂ)) *
            ofEquiv (Equiv.prodAssoc (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ()))).symm) *
            ((1 : Matrix (Fin (U.F₁.dim ())) (Fin (U.F₁.dim ())) ℂ) ⊗ₖ (copyMatrix (Fin (U.F₁.dim ())))ᴴᴴ) =
          (copyMatrix (Fin (U.F₁.dim ())))ᴴᴴ * (copyMatrix (Fin (U.F₁.dim ())))ᴴ := by
        rw [conjTranspose_conjTranspose, Matrix.mul_assoc]
        exact h
      exact h2)

/-- **The COPY algebra of the strand in the frame ambient**: the opened COPY algebra in the envelope, on the
range of the identity of the strand. -/
def ambientStrand (S : Word Unit) : FrobeniusAlgebra (ambientDagger U S) :=
  natRangeFrobenius (X := envDetector U S)
    (mapFrobenius (Envelope.embedding_dagger (dagger U)) (frameStrandFrobenius copy_mem unit_mem))

/-- The multiplication of the ambient strand is natural for the detector. -/
theorem ambientStrand_mul_natural (S : Word Unit) :
    (envDetector U S).Natural (natRangeUnd (ambientStrand copy_mem unit_mem S).mul) :=
  DetectorPassage.natural_comp
    ((wordDetector U S).envelope_natural_route
      (U := (E).obj (ofWord U strand) ⊗ (E).obj (ofWord U strand))
      (V := (E).obj (ofWord U strand ⊗ ofWord U strand))
      (Equiv.prodUnique Unit Unit) (fun _ => 𝟙 (ofWord U strand ⊗ ofWord U strand))
      (fun _ => DetectorPassage.natural_id _))
    ((wordDetector U S).envelope_natural_map _
      (wordDetector_natural S (isOld_oldHom (U.F₁.adjoint_mem copy_mem))))

/-- The unit of the ambient strand is natural for the detector. -/
theorem ambientStrand_unit_natural (S : Word Unit) :
    (envDetector U S).Natural (natRangeUnd (ambientStrand copy_mem unit_mem S).unit) :=
  DetectorPassage.natural_comp (DetectorPassage.natural_id _)
    ((wordDetector U S).envelope_natural_map _ (wordDetector_natural S (isOld_oldHom unit_mem)))


/-! ### The pair isometry -/

section Isometry

variable {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair) (hPP : P ⬝ P = P)
  (hPs : Pᴴ = P) {JM : Word.Mat U.F₁.dim (.tensor strand strand) (.tensor pair strand)}
  (hJ : JM ∈ U.F₁.homSpan (.tensor strand strand) (.tensor pair strand))

/-- The opening of `JM`. -/
def zJF : ofWord U strand ⊗ ofWord U strand ⟶ (wordDetector U pair).obj ⊗ ofWord U strand :=
  oldHom hJ

/-- The one-block map of the envelope with the block `zJF`. -/
def zJE : (E).obj (ofWord U strand) ⊗ (E).obj (ofWord U strand) ⟶
    (envDetector U pair).obj ⊗ (E).obj (ofWord U strand) :=
  route (X := (E).obj (ofWord U strand) ⊗ (E).obj (ofWord U strand))
    (Y := (envDetector U pair).obj ⊗ (E).obj (ofWord U strand)) (Equiv.refl _) (fun _ => zJF hJ)

/-- The embedding `zJE` is natural for the detector of the pair. -/
theorem zJE_natural : (envDetector U pair).Natural (zJE hJ) :=
  (wordDetector U pair).envelope_natural_route _ _ (fun _ => wordDetector_natural pair (isOld_oldHom hJ))

/-- The embedding `zJE` factors through the projected range tensored with the strand. -/
theorem zJE_cut (hJP : (P ⊗ₖ (1 : Word.Mat U.F₁.dim strand strand)) ⬝ JM = JM) :
    zJE hJ ≫ (zProj hP ⊗ₘ 𝟙 ((E).obj (ofWord U strand))) = zJE hJ := by
  have e1 : (zProj hP ⊗ₘ 𝟙 ((E).obj (ofWord U strand))) =
      route (X := (envDetector U pair).obj ⊗ (E).obj (ofWord U strand))
        (Y := (envDetector U pair).obj ⊗ (E).obj (ofWord U strand))
        ((Equiv.refl _).prodCongr (Equiv.refl _)) (fun _ => objOld hP ⊗ₘ 𝟙 (ofWord U strand)) := by
    change MatrixEnvelope.tensorHom ((E).map (objOld hP)) (𝟙 ((E).obj (ofWord U strand))) = _
    rw [embedding_map_route, ← route_refl ((E).obj (ofWord U strand)), tensorHom_route]
    rfl
  rw [e1]
  unfold zJE
  rw [route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    exact ((isOld_oldHom hJ).comp ((isOld_objOld hP).tensor (isOld_id (ofWord U strand)))).eq
      (isOld_oldHom hJ) hJP

/-- For an isometric `JM`, the embedding `zJE` is an isometry. -/
theorem zJE_isometry (hJiso : JMᴴ ⬝ JM = 1) :
    zJE hJ ≫ (Envelope.monoidalDagger (dagger U)).adjoint (zJE hJ) = 𝟙 _ :=
  blockMap_isometry (zJF hJ) (((isOld_oldHom hJ).comp (isOld_oldHom hJ).adjoint).eq (isOld_id _) hJiso)

/-- **The pair isometry in the frame ambient**: the opening of `JM`, from the product of two strands to the
product of the detector `Z` with the strand. -/
def zJ (hJP : (P ⊗ₖ (1 : Word.Mat U.F₁.dim strand strand)) ⬝ JM = JM) :
    wordRange U pair strand ⊗ wordRange U pair strand ⟶ (zDetector hP hPP hPs).obj ⊗ wordRange U pair strand :=
  ObjectProperty.homMk (ObjectProperty.homMk ⟨zJE hJ, by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ zJE hJ ≫ (zProj hP ⊗ₘ 𝟙 _) = zJE hJ
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact zJE_cut hP hJ hJP⟩)

/-- The embedding `zJ` into the projected detector is natural. -/
theorem zJ_natural (hJP : (P ⊗ₖ (1 : Word.Mat U.F₁.dim strand strand)) ⬝ JM = JM) :
    (zDetector hP hPP hPs).Natural (zJ hP hPP hPs hJ hJP) :=
  natRangeDetector_natural_of _ (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP) (zProj_natural hP) _
    (zJE_natural hJ)

/-- For an isometric `JM`, the embedding `zJ` is an isometry. -/
theorem zJ_isometry (hJP : (P ⊗ₖ (1 : Word.Mat U.F₁.dim strand strand)) ⬝ JM = JM) (hJiso : JMᴴ ⬝ JM = 1) :
    zJ hP hPP hPs hJ hJP ≫ (ambientDagger U pair).adjoint (zJ hP hPP hPs hJ hJP) = 𝟙 _ := by
  apply natRangeUnd_injective
  change zJE hJ ≫ (Envelope.monoidalDagger (dagger U)).adjoint (zJE hJ) = 𝟙 _ ⊗ₘ 𝟙 _
  rw [MonoidalCategory.id_tensorHom_id]
  exact zJE_isometry hJ hJiso

end Isometry


/-! ### The pair data of the strand and the detector -/

section PairData

variable {P : Word.Mat U.F₁.dim pair pair} (hP : P ∈ U.F₁.homSpan pair pair) (hPP : P ⬝ P = P)
  (hPs : Pᴴ = P) (gens : Set (NaturalCat (zXs hP hPP hPs)))
  (hA : (⟨wordRange U pair strand⟩ : NaturalCat (zXs hP hPP hPs)) ∈ gens)
  (hmem : TcProp (zXs hP hPP hPs) gens ⟨(zDetector hP hPP hPs).obj⟩)
  (hsymm : (U.Φ.passage.c pair pair ⬝ U.Φ.passage.c pair pair) ⬝ (P ⊗ₖ P) = P ⊗ₖ P)
  {JM : Word.Mat U.F₁.dim (.tensor strand strand) (.tensor pair strand)}
  (hJ : JM ∈ U.F₁.homSpan (.tensor strand strand) (.tensor pair strand))
  (hJP : (P ⊗ₖ (1 : Word.Mat U.F₁.dim strand strand)) ⬝ JM = JM) (hJiso : JMᴴ ⬝ JM = 1)

/-- The strand as an object of `Tc`. -/
abbrev frameStrandTc : NaturalComponent (zXs hP hPP hPs) gens := ⟨⟨wordRange U pair strand⟩, TcProp.gen hA⟩

variable {o : 𝟙_ (NaturalComponent (zXs hP hPP hPs) gens) ⟶ 𝟙_ (NaturalComponent (zXs hP hPP hPs) gens)}
  [Fact (UnitProj (tcDagger (zXs hP hPP hPs) gens) o)]

include hJ hJP hJiso in
/-- **The pair data of the strand and the detector in the corner of a central unit component** (Lemma 43.6): the
isometry `J`, the identity as reordering and the half-braiding of the detector. -/
theorem zPairData (hc : CentralUnit (tcDagger (zXs hP hPP hPs) gens) o) :
    PairData (Ltr := Unit) (Corner.dagger (d := tcDagger (zXs hP hPP hPs) gens) (o := o))
      (fun _ => cmp o (incl (tcDagger (zXs hP hPP hPs) gens) (frameStrandTc hP hPP hPs gens hA)))
      (fun _ => cmp o ((zRanges hP hPP hPs gens hmem hsymm).letter ())) :=
  cornerPairData_of_isometry (zRanges hP hPP hPs gens hmem hsymm) hc ()
    (natRangeDetectorRanges_proj _ _ _ _ _ gens hmem _ _ ()) (frameStrandTc hP hPP hPs gens hA)
    (zJ hP hPP hPs hJ hJP) (fun _ => zJ_natural hP hPP hPs hJ hJP) (zJ_isometry hP hPP hPs hJ hJP hJiso)

/-- **The strand is self-dual in the corner** (Section 44), by the Frobenius pairing of its COPY algebra. -/
@[instance_reducible]
def zSelfDual :
    ExactPairing (cmp o (incl (tcDagger (zXs hP hPP hPs) gens) (frameStrandTc hP hPP hPs gens hA)))
      (cmp o (incl (tcDagger (zXs hP hPP hPs) gens) (frameStrandTc hP hPP hPs gens hA))) :=
  componentSelfDual (Xs := zXs hP hPP hPs) (gens := gens) (o := o) (ambientStrand copy_mem unit_mem pair)
    (fun _ => natRangeDetector_natural_of _ (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP)
      (zProj_natural hP) _ (ambientStrand_mul_natural copy_mem unit_mem pair))
    (fun _ => natRangeDetector_natural_of _ (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP)
      (zProj_natural hP) _ (ambientStrand_unit_natural copy_mem unit_mem pair))
    (TcProp.gen hA)

end PairData

end FrameCat

end SymPlGH.Evaluation.Frames
