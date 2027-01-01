module

public import SymPlGH.Evaluation.Odd.Record.VerificationInstance
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.PassageAdjoint
public import SymPlGH.Evaluation.Odd.Record.PassNaturalTensor
public import SymPlGH.Evaluation.Odd.Record.RootPasses
public import SymPlGH.Evaluation.Odd.Record.FibreWval
public import SymPlGH.Evaluation.Odd.Record.LiveDiagrams
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaders

@[expose] public section

attribute [local simp] Function.swap

/-!
# The verification data of the odd record

Theorem 13.32 and Lemma 15.17 and Theorem 15.20 and Lemma 15.24.

* `VerificationInput.shared`: the shared data of the verification (`VerShared`) from the uncut input; the
  neutral maps are the compressed bimodule maps passing the physical letters by the uncut passages, closed
  under composition, tensor product (`passNatural_otensor`) and adjoint (`passNatural_oadj_neutral`).
* `VerificationInput.exists_verComp`: at a verification support `e` with the facts `ComponentFacts`, a
  verification datum at `e` (`VerComp`): the actual maps are the span of the diagrams cut by `e`, the fibre is
  the descent of the coordinate reading; the densities of the tree states and cup systems are the actions of
  their generators cut by `e`.
* `VerificationInput.phys_letterNatural`: the diagrams cut by a support pass the letter algebras
  (`LetterNatural`) when their atoms do, by composition and by the two closure statements `LetterTensorClosed`,
  `LetterAdjClosed`.
* `exists_verificationData`: the component of the reading is the idempotent of `ζ_α` on the closed diagrams
  cut by the root (`VerificationInput.rootComponent`, from `exists_verificationComponent`), given that the closed
  diagrams cut by the root pass the ranges of the letter algebras (`hclosed`); the availability and the facts are
  asked at that component only. At a root minimal in the centre it is the root (`rootComponent_eq_root`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

namespace VerificationInput

/-- `PassNatural` holds for the zero map. -/
theorem passNatural_zero {p : ℕ} {base : Fin p → Fin R.letters} (pass : R.Passages base)
    {U V : List (Fin p)} : R.PassNatural laws pass (0 : R.OMap (R.jflat base U) (R.jflat base V)) := by
  intro b
  have h1 : otensor laws (0 : R.OMap (R.jflat base U) (R.jflat base V)) (oid laws [b]) = 0 :=
    LinearMap.map_zero₂ (otensorL laws) _
  have h2 : otensor laws (oid laws [b]) (0 : R.OMap (R.jflat base U) (R.jflat base V)) = 0 :=
    (otensorL laws (oid laws [b])).map_zero
  rw [h1, h2]
  exact ((ocompL laws _).map_zero).trans (LinearMap.map_zero₂ (ocompL laws) _).symm

end VerificationInput

open VerificationInput

/-! ## Passing the letter algebras -/

namespace VerificationInput

variable {I}

end VerificationInput

/-! ## Finite type at a component -/

/-- The cut by `z`, on complex readings. -/
def ocutC {u v : List (Fin R.letters)} (z : R.Reg → L.K) : R.OMapC u v →ₗ[ℂ] R.OMapC u v where
  toFun X := Matrix.of fun p q => ∑ t, L.complexEmbedding (R.leftMul z p.1 t) * X (t, p.2) q
  map_add' X Y := by ext p q; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by ext p q; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring

/-- The complex image of a cut is the complex cut of the complex image. -/
theorem cplx_ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) :
    cplx (ocut R z f) = ocutC z (cplx f) := by
  ext p q
  simp [ocutC, ocut, cplx, map_sum, map_mul]

/-- **Cutting keeps finitely many rays.** -/
theorem rays_finite_ocut {u v : List (Fin R.letters)} {S : Set (R.OMap u v)}
    (hS : (projectiveRay ℂ '' (cplx '' S)).Finite) (z : R.Reg → L.K) :
    (projectiveRay ℂ '' (cplx '' (ocut R z '' S))).Finite := by
  refine (hS.image (Submodule.map (ocutC z))).subset ?_
  rintro _ ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
  refine ⟨projectiveRay ℂ (cplx f), ⟨cplx f, ⟨f, hf, rfl⟩, rfl⟩, ?_⟩
  rw [cplx_ocut]
  simp only [projectiveRay, Submodule.map_span, Set.image_singleton]

/-! ## The fields at a component -/

section Fields

variable {e : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e) (hes : R.star e = e)

section Generic

variable {G : VGens R} (hG : G.Laws laws) (hep : PassesWords (laws := laws) G e)
include hG he hee hes hep

end Generic

end Fields

section Fibre

section Generic

variable {G : VGens R} {e : R.Reg → L.K} {ω : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ]
      SiteMatrix ℂ (pieceSites G.spin G.parity) U V}
  (hω : ∀ U V (d : VDiag G U V), ω U V (cplx (d.phys laws e)) = d.omega)
  (hsame : SameRelations laws (G := G) e)
include hω hsame

end Generic

section GenericOn

variable {G : VGens R} {e : R.Reg → L.K} {live : Fin G.pieces → Prop} {ω : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ]
      SiteMatrix ℂ (pieceSites G.spin G.parity) U V}
  (hω : ∀ U V (d : VDiag G U V), ω U V (cplx (d.phys laws e)) = d.omegaOn live)
  (hdead : ∀ U V (d : VDiag G U V), ¬ d.LiveIn live → d.phys laws e = 0)
  (hsame : SameRelationsOn laws (G := G) e live)
include hω hdead hsame

end GenericOn

end Fibre

/-! ## The densities of the tree states and cup systems -/

section Densities

end Densities

/-! ## The shared data -/

namespace VerificationInput

/-- **The neutral maps** of the input (Section 15): compressed bimodule maps passing the physical letters by
the uncut passages. -/
def neutralSpace (U V : List (Fin I.pieces)) : Submodule L.K (R.OMap (R.jflat I.base U) (R.jflat I.base V)) where
  carrier := {f | R.OBimod laws f ∧ R.Compressed laws I.proj f ∧ R.PassNatural laws I.pass f}
  zero_mem' := by
    refine ⟨obimod_zero, ?_, passNatural_zero _⟩
    unfold Compressed compress
    rw [show ocomp laws (0 : R.OMap (R.jflat I.base U) (R.jflat I.base V)) (projWord laws I.proj U) = 0
      from LinearMap.map_zero₂ (ocompL laws) _]
    exact (ocompL laws _).map_zero
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    refine ⟨obimod_add hf1 hg1, ?_, passNatural_add _ hf3 hg3⟩
    unfold Compressed at *
    rw [compress_add, hf2, hg2]
  smul_mem' := by
    rintro k f ⟨hf1, hf2, hf3⟩
    refine ⟨obimod_smul k hf1, ?_, passNatural_smul _ k hf3⟩
    unfold Compressed at *
    rw [compress_smul, hf2]

/-- **The shared data of the verification** (Section 15) from the uncut input. -/
def shared : VerLetters R laws where
  pieces := I.pieces
  base := I.base
  slotOf := RecordDatum.slotOfPieceAt I.base_pieceAt I.pieceAt_bijective
  slot_injective := RecordDatum.slotOfPieceAt_injective I.base_pieceAt I.pieceAt_bijective
  reader_slotOf := RecordDatum.reader_slotOfPieceAt I.base_pieceAt I.pieceAt_bijective laws I.reader_pieceAt
  base_onto := I.base_onto
  pieceAt := I.pieceAt
  base_pieceAt := I.base_pieceAt
  spin := I.spin
  spin_pos := I.spin_pos
  parity := I.parity
  proj := I.proj
  proj_idem := I.proj_idem
  proj_adj := I.proj_adj
  proj_mul := I.proj_mul
  proj_copair := I.proj_copair
  proj_unit := I.proj_unit
  pass := I.pass
  pass_unitary_left := I.pass_unitary_left
  pass_unitary_right := I.pass_unitary_right
  pass_proj := I.pass_proj
  pass_bimodule := I.pass_bimod
  pass_cup := I.pass_cup
  pass_projSlot := I.pass_projSlot
  neutral := I.neutralSpace
  neutral_proj := fun _ hf => hf.2.1
  neutral_bimodule := fun _ hf => hf.1
  neutral_id := fun U => ⟨obimod_projWord laws _ I.proj_bimod U,
    compressed_projWord laws _ I.proj_bimod I.proj_idem U, I.natural_id U⟩
  neutral_mul := fun a => ⟨obimod_compress I.gens_laws (obimod_letterMul (G := I.gens) a),
    compressed_compress laws _ I.proj_bimod I.proj_idem _, I.natural_mul a⟩
  neutral_unit := fun a => ⟨obimod_compress I.gens_laws (obimod_letterUnit (G := I.gens) a),
    compressed_compress laws _ I.proj_bimod I.proj_idem _, I.natural_unit a⟩
  neutral_symm := fun a c => ⟨obimod_compress I.gens_laws (obimod_symm I.gens_laws (G := I.gens) a c),
    compressed_compress laws _ I.proj_bimod I.proj_idem _, I.natural_symm a c⟩
  neutral_comp := fun _ _ hf hg => ⟨obimod_ocomp hg.1 hf.1,
    compressed_ocomp laws _ I.proj_bimod I.proj_idem hg.2.1 hf.2.1,
    passNatural_ocomp laws _ hg.1 hf.1 hg.2.2 hf.2.2⟩
  neutral_tensor := fun f g hf hg => ⟨obimod_ocast _ _ (obimod_otensor hf.1 hg.1),
    compressed_otensor laws _ I.proj_bimod hf.1 hg.1 hf.2.1 hg.2.1,
    passNatural_otensor (laws := laws) I.pass I.pass_bimod f g hf.1 hg.1 hf.2.2 hg.2.2⟩
  neutral_adj := fun _ hf => ⟨obimod_oadj laws hf.1,
    compressed_oadj laws _ I.proj_bimod I.proj_idem I.proj_adj hf.2.1,
    passNatural_oadj_neutral I _ hf.1 hf.2.1 hf.2.2⟩
  pass_natural := fun _ b hf => hf.2.2 b
  pieceAt_bijective := I.pieceAt_bijective
  reader := I.reader
  reader_pieceAt := I.reader_pieceAt
  pieceAt_slotOf := RecordDatum.pieceAt_slotOfPieceAt_val I.base_pieceAt I.pieceAt_bijective
  avail := I.avail
  avail_central := I.avail_central
  avail_ne_zero := I.avail_ne_zero
  avail_finite := I.avail_finite
  blockCount := I.blockCount
  blockSites := I.blockSites
  blockCoeff := I.blockCoeff
  blockTree := I.blockTree
  blockCap := I.blockCap

variable {I}

variable (I)

/-! ## The fresh states of a component -/

variable {I}

variable (I)

/-- **The diagrams of the generators lie on finitely many rays at a support** (Theorem 13.30 at a
central character): for
all words `U, V` the physical readings at `z` of the diagrams from `U` to `V` span finitely many complex lines. -/
abbrev FiniteTypeAt (z : R.Reg → L.K) : Prop :=
  ∀ U V : List (Fin I.pieces),
    (projectiveRay ℂ '' (cplx '' Set.range (VDiag.phys laws (G := I.gens) z (U := U) (V := V)))).Finite

variable (hclosed : ∀ (d : VDiag I.gens [] []) (U : List (Fin I.pieces)),
  PassesOn (toReg (atUnit (R.regAlgebra laws) (d.phys laws R.root)))
    (wordPassage (R.refPassage laws) (R.jflat I.base U)) (atUnit (R.regAlgebra laws) (projWord laws I.proj U)))

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
