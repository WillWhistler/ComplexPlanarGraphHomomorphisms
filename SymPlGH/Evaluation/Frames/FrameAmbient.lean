module

public import SymPlGH.Evaluation.Frames.FrameDetector
public import SymPlGH.Decision.Spaces.Pair.EnvelopeRealization
public import SymPlGH.Decision.Spaces.Pair.EnvelopeOrdinary
public import SymPlGH.Evaluation.Odd.Detectors.AmbientStates
public import SymPlGH.Core.Matrix.MatrixEnvelopeEmbedding

/-!
# The ambient of the frame category

See Section 43 (in the concrete category on `F(A)` take the structural maps with adjoints, sums and ranges;
the detector `Z` is the range of `1_K ⊗ P_zero` in `F(A A)`), Section 44 and Lemma 43.6.

Let `S` be a word and `P` a generated self-adjoint idempotent of `S` (for the ordinary branch, `S = A A`
and `P = P_zero`). The crossing of `S` is a detector of the frame category (`wordDetector`), hence of its
matrix envelope (`envDetector`). The **frame ambient** `Ambient U S` is the category of the self-adjoint
ranges of formal sums of words whose projection satisfies the naturality equation for the crossing of `S`
(`NatRanges`): it contains every word (`wordRange`), has orthogonal sums, row states and finite Hom
spaces (`ambient_sums`, `ambientRows`, `ambient_finiteDimensional`), a nonzero unit when the realized frame is
nonzero (`frameUnit_ne_zero`, `ambient_unit_ne_zero`), and is realized in the bimodules
over the realized frame by the ranges of the realization of the envelope (`ambientRealization`).

The range of the opening of `P` is a detector of the frame ambient (`zDetector`): its passage is the
crossing of `S` cut by `P`. Its arrows satisfying the naturality equation are those commuting with the cut crossing.
Its detector ranges are the range itself with the identity projection (`zRanges`), from the double
crossing of `S` on `P ⊗ P`; for `S = A A` it is a summand of the product of two copies of the word `A`
(`zDetector_mem_pair`).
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
  SymPlGH.Tensor.Symmetry
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

namespace FrameCat

variable (U : FrameCat.Input) (S : Word Unit)

local notation "E" => Mat_.embedding (FrameCat U)

/-- **The detector of a word in the matrix envelope of the frame category.** -/
abbrev envDetector : DetectorPassage (Envelope.monoidalDagger (dagger U)) :=
  (wordDetector U S).envelope

/-- **The frame ambient**: the self-adjoint ranges of formal sums of words whose projection satisfies
(8.2.1) for the crossing of `S`. -/
abbrev Ambient : Type 1 := NatRanges (envDetector U S)

/-- The adjoint of the frame ambient. -/
abbrev ambientDagger : MonoidalDagger (Ambient U S) := natRangeDagger (envDetector U S)

/-- A word as an object of the frame ambient. -/
def wordRange (T : Word Unit) : Ambient U S :=
  ⟨⟨⟨(E).obj (ofWord U T), 𝟙 _, Category.comp_id _⟩,
    (Envelope.monoidalDagger (dagger U)).adjoint_id _⟩, DetectorPassage.natural_id _⟩

/-- **The realization of the frame ambient**: the ranges of the realization of the envelope. -/
def ambientRealization : BimFunctor (ambientDagger U S) (refFrobenius U) :=
  ((realization U).envelope.ranges).restrictFull (natRange (envDetector U S))

/-- The row states of the frame ambient. -/
def ambientRows : ∀ Y : Ambient U S, (ambientDagger U S).toComplexDagger.RowState Y :=
  natRangeRowState (Envelope.rowState (dagger U) (WordBims.Spaces.rowState U.spaces))

/-- The morphism spaces of the ambient of the frame category are finite-dimensional over `ℂ`. -/
theorem ambient_finiteDimensional (Y Y' : Ambient U S) : FiniteDimensional ℂ (Y ⟶ Y') :=
  natRange_finiteDimensional (Envelope.finiteDimensional (WordBims.Spaces.finiteDimensional U.spaces))
    Y Y'

/-- The passage of the envelope detector through any object is natural. -/
theorem envDetector_pass_natural (T : Mat_ (FrameCat U)) :
    (envDetector U S).Natural ((envDetector U S).pass T) :=
  (wordDetector U S).envelope_pass_natural (wordDetector U S)
    (fun T => wordDetector_natural S (isOld_wordPass S T)) T

/-- The envelope detector has finite direct sums. -/
theorem envDetector_sums (n : ℕ) (A : Fin n → Mat_ (FrameCat U)) :
    ∃ (Y : Mat_ (FrameCat U)) (O : OrthDecomp (Envelope.monoidalDagger (dagger U)) Y n A),
      ∀ j, (envDetector U S).Natural (O.ι j) := by
  obtain ⟨Y, O, hO⟩ := envelopeDetectors_sums (fun _ : Unit => wordDetector U S) n A
  exact ⟨Y, O, fun j => hO j ()⟩

/-! ### The detector of the ambient -/

variable {U S} {P : Word.Mat U.F₁.dim S S} (hP : P ∈ U.F₁.homSpan S S)

/-- The opening of `P` as an endomorphism of the object of the detector of `S`. -/
def objOld : (wordDetector U S).obj ⟶ (wordDetector U S).obj := oldHom hP

/-- The morphism `objOld hP` realizes the old morphism `P`. -/
theorem isOld_objOld : IsOld (objOld hP) P := isOld_oldHom hP

/-- The projection of the detector: the opening of `P`, as a one-summand arrow. -/
def zProj : (envDetector U S).obj ⟶ (envDetector U S).obj := (E).map (objOld hP)

/-- The projection `zProj hP` is natural for the detector passage. -/
theorem zProj_natural : (envDetector U S).Natural (zProj hP) :=
  (wordDetector U S).envelope_natural_map _ (wordDetector_natural S (isOld_objOld hP))

/-- The projection `zProj hP` commutes with the detector passage through every object. -/
theorem zProj_comm (T : Mat_ (FrameCat U)) :
    zProj hP ▷ T ≫ (envDetector U S).pass T = (envDetector U S).pass T ≫ T ◁ zProj hP :=
  (wordDetector U S).envelope_pass_comm (fun T => wordDetector_pass_comm S (isOld_objOld hP) T) T

/-- If `P` is idempotent then so is `zProj hP`. -/
theorem zProj_idem (hPP : P ⬝ P = P) : zProj hP ≫ zProj hP = zProj hP :=
  ((E).map_comp (objOld hP) (objOld hP)).symm.trans (congrArg (E).map
    (((isOld_objOld hP).comp (isOld_objOld hP)).eq (isOld_objOld hP) hPP))

/-- If `P` is self-adjoint then so is `zProj hP`. -/
theorem zProj_sa (hPs : Pᴴ = P) :
    (Envelope.monoidalDagger (dagger U)).adjoint (zProj hP) = zProj hP :=
  (embedding_map_adjoint (objOld hP)).trans (congrArg (E).map
    ((isOld_objOld hP).adjoint.eq (isOld_objOld hP) hPs))

/-- If `P ⊗ₖ P` is fixed by the double passage, then the double detector passage fixes `zProj hP ⊗ₘ
    zProj hP`. -/
theorem zProj_symm (hsymm : (U.Φ.passage.c S S ⬝ U.Φ.passage.c S S) ⬝ (P ⊗ₖ P) = P ⊗ₖ P) :
    (zProj hP ⊗ₘ zProj hP) ≫ (envDetector U S).pass (envDetector U S).obj ≫
      (envDetector U S).pass (envDetector U S).obj = zProj hP ⊗ₘ zProj hP :=
  (wordDetector U S).envelope_pass_symm (wordDetector U S)
    (wordDetector_symm S (isOld_objOld hP) hsymm)

variable (hPP : P ⬝ P = P) (hPs : Pᴴ = P)

/-- **The detector of the frame ambient** (for Lemma 14.9): the range of the opening of `P`, passing every
object by the crossing of `S` cut by `P`. -/
def zDetector : DetectorPassage (ambientDagger U S) :=
  natRangeDetector (zProj hP) (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP) (zProj_natural hP)

/-- The detectors of the frame ambient: the single detector `Z`. -/
abbrev zXs : Unit → DetectorPassage (ambientDagger U S) := fun _ => zDetector hP hPP hPs

/-- **Orthogonal sums of the frame ambient** whose inclusions satisfy the naturality equation for `Z`. -/
theorem ambient_sums (n : ℕ) (A : Fin n → Ambient U S) :
    ∃ (Y : Ambient U S) (O : OrthDecomp (ambientDagger U S) Y n A),
      ∀ j x, (zXs hP hPP hPs x).Natural (O.ι j) := by
  obtain ⟨Y, O, hO⟩ := natRange_sums (zProj hP) (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP)
    (zProj_natural hP) (envDetector_sums U S) n A
  exact ⟨Y, O, fun j _ => hO j⟩

/-- **The detector ranges of the frame ambient**: `Z` with the identity projection, when the double
crossing of `S` is trivial on `P ⊗ P`. -/
def zRanges (gens : Set (NaturalCat (zXs hP hPP hPs)))
    (hmem : TcProp (zXs hP hPP hPs) gens ⟨(zDetector hP hPP hPs).obj⟩)
    (hsymm : (U.Φ.passage.c S S ⬝ U.Φ.passage.c S S) ⬝ (P ⊗ₖ P) = P ⊗ₖ P) :
    DetectorRanges (zXs hP hPP hPs) gens :=
  natRangeDetectorRanges (zProj hP) (zProj_idem hP hPP) (zProj_sa hP hPs) (zProj_comm hP)
    (zProj_natural hP) gens hmem (envDetector_pass_natural U S) (zProj_symm hP hsymm)

/-! ### The detector is a summand of a product of words -/

section Pair

variable {A : Word Unit} {Q : Word.Mat U.F₁.dim (.tensor A A) (.tensor A A)}
  (hQ : Q ∈ U.F₁.homSpan (.tensor A A) (.tensor A A)) (hQQ : Q ⬝ Q = Q) (hQs : Qᴴ = Q)

variable (U A) in
/-- The splitting of the one-summand pair word into two one-summand words. -/
def pairIso : (envDetector U (.tensor A A)).obj ≅ (E).obj (ofWord U A) ⊗ (E).obj (ofWord U A) :=
  (embeddingTensorIso (ofWord U A) (ofWord U A)).symm

/-- The inverse pair isomorphism is natural for the detector. -/
theorem pairIso_inv_natural : (envDetector U (.tensor A A)).Natural (pairIso U A).inv :=
  (wordDetector U (.tensor A A)).envelope_natural_route
    (U := (E).obj (ofWord U A) ⊗ (E).obj (ofWord U A)) (V := (E).obj (ofWord U A ⊗ ofWord U A))
    (Equiv.prodUnique Unit Unit) (fun _ => 𝟙 (ofWord U A ⊗ ofWord U A))
    (fun _ => DetectorPassage.natural_id _)

/-- The adjoint of the inverse pair isomorphism is the isomorphism. -/
theorem adjoint_pairIso_inv :
    (Envelope.monoidalDagger (dagger U)).adjoint (pairIso U A).inv = (pairIso U A).hom :=
  Envelope.adjoint_routeIso (dagger U)
    (X := (E).obj (ofWord U A) ⊗ (E).obj (ofWord U A)) (Y := (E).obj (ofWord U A ⊗ ofWord U A))
    (Equiv.prodUnique Unit Unit) (fun _ => Iso.refl _) (fun _ => (dagger U).adjoint_id _)

/-- The adjoint of the pair isomorphism is its inverse. -/
theorem adjoint_pairIso_hom :
    (Envelope.monoidalDagger (dagger U)).adjoint (pairIso U A).hom = (pairIso U A).inv := by
  rw [← adjoint_pairIso_inv, (Envelope.monoidalDagger (dagger U)).adjoint_adjoint]

/-- The pair isomorphism is natural for the detector. -/
theorem pairIso_hom_natural : (envDetector U (.tensor A A)).Natural (pairIso U A).hom := by
  rw [← adjoint_pairIso_inv]
  exact DetectorPassage.natural_adjoint pairIso_inv_natural

/-- The inclusion of the detector range into the product of two copies of the word `A`. -/
def zIncl : (zDetector hQ hQQ hQs).obj ⟶ wordRange U (.tensor A A) A ⊗ wordRange U (.tensor A A) A :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ⟨zProj hQ ≫ (pairIso U A).hom, by
      show zProj hQ ≫ (zProj hQ ≫ (pairIso U A).hom) ≫
        (𝟙 ((E).obj (ofWord U A)) ⊗ₘ 𝟙 ((E).obj (ofWord U A))) = zProj hQ ≫ (pairIso U A).hom
      rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, ← Category.assoc,
        zProj_idem hQ hQQ]⟩)

/-- The inclusion of the projected range is an isometry. -/
theorem zIncl_iso : zIncl hQ hQQ hQs ≫ (ambientDagger U (.tensor A A)).adjoint (zIncl hQ hQQ hQs) =
    𝟙 _ := by
  apply natRangeUnd_injective
  change (zProj hQ ≫ (pairIso U A).hom) ≫
      (Envelope.monoidalDagger (dagger U)).adjoint (zProj hQ ≫ (pairIso U A).hom) = zProj hQ
  rw [(Envelope.monoidalDagger (dagger U)).adjoint_comp, adjoint_pairIso_hom, zProj_sa hQ hQs,
    Category.assoc, Iso.hom_inv_id_assoc, zProj_idem hQ hQQ]

/-- The inclusion of the projected range is natural for the detector. -/
theorem zIncl_natural :
    (zDetector hQ hQQ hQs).Natural (zIncl hQ hQQ hQs) :=
  natRangeDetector_natural_of _ (zProj_idem hQ hQQ) (zProj_sa hQ hQs) (zProj_comm hQ)
    (zProj_natural hQ) _ (DetectorPassage.natural_comp (zProj_natural hQ) pairIso_hom_natural)

/-- **The detector range is generated by the word `A`** (Section 44): a summand of the product of two copies of `A`. -/
theorem zDetector_mem_pair (gens : Set (NaturalCat (zXs hQ hQQ hQs)))
    (hA : (⟨wordRange U (.tensor A A) A⟩ : NaturalCat (zXs hQ hQQ hQs)) ∈ gens) :
    TcProp (zXs hQ hQQ hQs) gens ⟨(zDetector hQ hQQ hQs).obj⟩ := by
  refine TcProp.summand (Y := ⟨wordRange U (.tensor A A) A⟩ ⊗ ⟨wordRange U (.tensor A A) A⟩)
    ⟨zIncl hQ hQQ hQs, fun _ => zIncl_natural hQ hQQ hQs⟩ ?_
    (TcProp.tensor (TcProp.gen hA) (TcProp.gen hA))
  exact WideSubcategory.hom_ext _ (zIncl_iso hQ hQQ hQs)

end Pair

/-! ### The unit -/

/-- The realized frame has positive dimension when the frame has length at most `k - 1`. -/
theorem frameN_pos {U : FrameCat.Input} (hm : U.m ≤ U.k - 1) : 0 < U.N := by
  change 0 < U.B.frameDim U.D U.m
  rw [U.B.frameDim_eq U.D U.m U.hD]
  exact Nat.descFactorial_pos.mpr hm

/-- **The unit of the frame category is nonzero** when the realized frame is: the identity of the unit is
realized by the identity matrix of the frame. -/
theorem frameUnit_ne_zero {U : FrameCat.Input} (hN : 0 < U.N) : 𝟙 (𝟙_ (FrameCat U)) ≠ 0 := by
  intro h
  have e1 : U.B.frameMat U.D U.m U.hD ((𝟙 (𝟙_ (FrameCat U)) : 𝟙_ (FrameCat U) ⟶ 𝟙_ (FrameCat U))).hom =
      (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ
        (1 : Word.Mat U.F₁.dim (word (𝟙_ (FrameCat U))) (word (𝟙_ (FrameCat U)))) :=
    (isOld_id _).2
  rw [h] at e1
  have e2 : U.B.frameMat U.D U.m U.hD (0 : 𝟙_ (FrameCat U) ⟶ 𝟙_ (FrameCat U)).hom = 0 :=
    BimCat.mat_zero
  rw [e2] at e1
  have e3 := congrFun (congrFun e1 (⟨0, hN⟩, ())) (⟨0, hN⟩, ())
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at e3
  exact zero_ne_one e3

/-- The identity of the unit of the ambient is nonzero when that of the frame category is. -/
theorem ambient_unit_ne_zero (hne : 𝟙 (𝟙_ (FrameCat U)) ≠ 0) : 𝟙 (𝟙_ (Ambient U S)) ≠ 0 := by
  intro h
  apply Envelope.unit_ne_zero hne
  have := congrArg natRangeUnd h
  exact this

end FrameCat

end SymPlGH.Evaluation.Frames
