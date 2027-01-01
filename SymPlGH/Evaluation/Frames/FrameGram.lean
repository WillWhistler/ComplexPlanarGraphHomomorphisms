module

public import SymPlGH.Decision.Compile.Bal.TowerGram
public import SymPlGH.Evaluation.Frames.FrameEncode

/-!
# The decoding of the tested word at the frame

See Section 43.

On the realization of every word of the frame category, left multiplication by the projection `p = V Vᴴ` of a corner
of the reference of the frame is `p ⊗ 1` (`realization_leftP`), so the encoder `η ⊗ 1` at the unit of the frame
reads it as the scalar `η* p η` (`frameEncoder_conj_kron`). At the unit of the frame category the encoder is the
realized unit at the unit of the reference, so this scalar is the trace `τ(p)` (`frameUnitCol_sigma`,
`frameEncoder_leftP`), which is not zero when `p` is the projection of the link of a nonzero unit projection
(`frame_tau_ne_zero`).

At a central unit component of the component of the frame ambient, for a range `L` of the corner whose realized
projection is left multiplication by `p` and acts in the same way on both sides, the Gram of the encoder of the tested
word `L L` is `τ(p)` (`frame_towerWordEnc_gram_two`), and the adjoint of that encoder divided by `τ(p)` is a left
inverse of the encoding `encV` of two copies of the code of the letter (`frame_dec_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.FrameCat

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

section Encoder

variable {U : FrameCat.Input} {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ}
  {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V} {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)}

/-- **Left multiplication by the projection on the realization of a word is `p ⊗ 1`.** -/
theorem realization_leftP (X : FrameCat U) :
    mat (CornerBim.leftP ((realization U).obj X) hp hV) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ) := by
  change (U.B.frameCarrier U.D U.m (word X) U.hD).letter.bim.left (Supported.pA hp) = _
  rw [OpenedCarrierData.letter_left]
  congr 1
  exact Supported.pre_spec (Supported.pA hp)

/-- A Kronecker product with the identity read by an encoding at a vector, reindexed by a permutation. -/
theorem enc_conj_step {Λ Y Y' : Type} [Fintype Λ] [Fintype Y] [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    (η : Matrix Λ Unit ℂ) (T : Matrix Λ Λ ℂ) (e : Unit × Y ≃ Y') :
    ((η ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝ (ofEquiv e)ᴴ)ᴴ ⬝ (T ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝
        ((η ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝ (ofEquiv e)ᴴ) =
      (ηᴴ ⬝ T ⬝ η) () () • (1 : Matrix Y' Y' ℂ) := by
  have h1 : (η ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⬝ (T ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝ (η ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (ηᴴ ⬝ T ⬝ η) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
  obtain ⟨s, hs⟩ : ∃ s, s = (ηᴴ ⬝ T ⬝ η) () () := ⟨_, rfl⟩
  have h2 : ηᴴ ⬝ T ⬝ η = s • (1 : Matrix Unit Unit ℂ) := by
    ext a b
    cases a
    cases b
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hs]
  rw [← hs, conjTranspose_mul, conjTranspose_conjTranspose]
  calc ofEquiv e ⬝ (η ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⬝ (T ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝
        ((η ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝ (ofEquiv e)ᴴ)
      = ofEquiv e ⬝ ((η ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⬝ (T ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝ (η ⊗ₖ (1 : Matrix Y Y ℂ))) ⬝
          (ofEquiv e)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h1, h2, smul_kronecker, one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]

/-- **The encoder at the unit of the frame reads `T ⊗ 1` as the scalar `η* T η`.** -/
theorem frameEncoder_conj_kron (X : FrameCat U) (T : Matrix (Fin U.N) (Fin U.N) ℂ) :
    (frameEncoder X)ᴴ ⬝ (T ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ)) ⬝
        frameEncoder X =
      ((frameUnitCol U)ᴴ ⬝ T ⬝ frameUnitCol U) () () •
        (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ) :=
  enc_conj_step (frameUnitCol U) T (Equiv.uniqueProd (Word.Index U.F₁.dim (word X)) Unit)

include hV in
/-- **The unit of the frame reads the projection as its trace**: the encoder of the unit of the frame category is
the realized unit at the unit of the reference, on which left multiplication by `p` reads `τ(p)`. -/
theorem frameUnitCol_sigma :
    ((frameUnitCol U)ᴴ ⬝ (V * Vᴴ) ⬝ frameUnitCol U) () () = (refFrobenius U).τ (Supported.pA hp) := by
  have hX := (congrArg (fun M => (frameEncoder (𝟙_ (FrameCat U)))ᴴ ⬝ M ⬝ frameEncoder (𝟙_ (FrameCat U)))
    (realization_leftP (hV := hV) (hp := hp) (𝟙_ (FrameCat U)))).trans
    (frameEncoder_conj_kron (𝟙_ (FrameCat U)) (V * Vᴴ))
  have hU : frameEncoder (𝟙_ (FrameCat U)) = mat ((realization U).ε.hom) ⬝ refOne (refFrobenius U) :=
    (frameEncoder_unit (U := U)).symm
  have hε : (mat ((realization U).ε.hom))ᴴ ⬝ mat ((realization U).ε.hom) = 1 := by
    rw [← mat_adj, (realization U).ε_unitary, ← mat_comp, Iso.hom_inv_id, mat_id]
  have hc := leftP_mat_comm (hV := hV) (hp := hp) ((realization U).ε.hom)
  have hmain : (frameEncoder (𝟙_ (FrameCat U)))ᴴ ⬝
      mat (CornerBim.leftP ((realization U).obj (𝟙_ (FrameCat U))) hp hV) ⬝ frameEncoder (𝟙_ (FrameCat U)) =
      (refOne (refFrobenius U))ᴴ ⬝ (refFrobenius U).leftMat (Supported.pA hp) ⬝ refOne (refFrobenius U) := by
    rw [hU, conjTranspose_mul]
    calc (refOne (refFrobenius U))ᴴ ⬝ (mat ((realization U).ε.hom))ᴴ ⬝
          mat (CornerBim.leftP ((realization U).obj (𝟙_ (FrameCat U))) hp hV) ⬝
          (mat ((realization U).ε.hom) ⬝ refOne (refFrobenius U))
        = (refOne (refFrobenius U))ᴴ ⬝ ((mat ((realization U).ε.hom))ᴴ ⬝
            (mat (CornerBim.leftP ((realization U).obj (𝟙_ (FrameCat U))) hp hV) ⬝
              mat ((realization U).ε.hom))) ⬝ refOne (refFrobenius U) := by simp only [Matrix.mul_assoc]
      _ = (refOne (refFrobenius U))ᴴ ⬝ (((mat ((realization U).ε.hom))ᴴ ⬝ mat ((realization U).ε.hom)) ⬝
            mat (CornerBim.leftP (𝟙_ (BimCat (refFrobenius U))) hp hV)) ⬝ refOne (refFrobenius U) := by
          rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hε, Matrix.one_mul]; rfl
  have e := congrFun (congrFun hX ()) ()
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  rw [← e, hmain]
  exact RefFrobenius.refOne_leftMat _ _

/-- **The encoders at the unit of the frame read left multiplication by the projection as its trace.** -/
theorem frameEncoder_leftP (X : FrameCat U) :
    (frameEncoder X)ᴴ ⬝ mat (CornerBim.leftP ((realization U).obj X) hp hV) ⬝ frameEncoder X =
      (refFrobenius U).τ (Supported.pA hp) •
        (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ) := by
  refine (congrArg (fun M => (frameEncoder X)ᴴ ⬝ M ⬝ frameEncoder X)
    (realization_leftP (hV := hV) (hp := hp) X)).trans ((frameEncoder_conj_kron X (V * Vᴴ)).trans ?_)
  rw [frameUnitCol_sigma (hV := hV)]

end Encoder

section Tower

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp)

include hV in
/-- **The trace of the projection of the link of a nonzero unit projection is not zero.** -/
theorem frame_tau_ne_zero (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp) (ho : o ≠ 0) :
    (refFrobenius U).τ (Supported.pA hp) ≠ 0 :=
  RefFrobenius.tau_ne_zero_of_proj _ (pA_idem hV hp) (pA_star hp) (pA_ne_zero_of_link hl ho)

variable (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)

/-- **The Gram of the encoder of the tested word at the frame is the trace of the projection of the
link** (Theorem 43.9): for a unitary identification `w` of `L` with a realized letter, at a range
`L` of the corner whose realized
projection is left multiplication by the projection and acts in the same way on both sides. -/
theorem frame_towerWordEnc_gram_two (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV))
    (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _) :
    (towerWordEnc (realization U) Fo hl L idxL D w (fun X => frameEncoder X) z 2)ᴴ ⬝
        towerWordEnc (realization U) Fo hl L idxL D w (fun X => frameEncoder X) z 2 =
      (refFrobenius U).τ (Supported.pA hp) • 1 :=
  (towerWordEnc_gram_two (realization U) Fo hl L idxL D w (fun X => frameEncoder X) z hw hLπ hLR hLB).trans
    (frameEncoder_leftP (hV := hV) _)

/-- **The decoding of the tested word at the frame is a left inverse of its encoding** (Rows (T), Theorem 43.4): at a
central unit component, with the encoders at the unit of the frame, the adjoint of the encoder of `L L` divided by
the trace of the projection of the link is a left inverse of the encoding `encV` of two copies of the code of the
letter. -/
theorem frame_dec_inv {q : ℕ} (e1 : Word.Index U.F₁.dim (word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin q)
    (hc : CentralUnit (tcDagger Xs gens) o) {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    (hz : 𝟙 z = 0)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV))
    (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _) :
    fmul (q * q) (fsz (cornerFunctor Fo hl).ranges Rm D hz
        [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) (q * q)
      (towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
        (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz
        ((refFrobenius U).τ (Supported.pA hp)))
      (encV (cornerFunctor Fo hl).ranges Rm D hz
        (fun _ => towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
        (fun _ => q) [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
          lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) = fid (q * q) :=
  towerWord_dec_inv (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
    (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) (fun X Y => frameEncoder_tensor X Y)
    frameEncoder_unit hz
    (frame_tau_ne_zero (hV := hV) hl hc.ne_zero)
    (frame_towerWordEnc_gram_two Fo hl L idxL D w z hw hLπ hLR hLB)

end Tower

end SymPlGH.Evaluation.Frames.FrameCat
