module

public import SymPlGH.Evaluation.Frames.FrameGram
public import SymPlGH.Decision.Compile.Bal.TowerDecode

/-!
# The decoding of a reading at the tested word at the frame

See Section 43, on the read-back: under these charts the ambient matrix of `f : U → V` is
`I_V f I_U^*`, and the frame is closed with its normalized unit and its adjoint; see also
Section 43 for the decoding by `η^*/‖η‖²` and for the left inverse `M_Y` applied to the encoded input columns
`J_X u`.

The decoder `η* ⊗ 1` at the unit of the frame is the adjoint of the encoder `η ⊗ 1` (`frameDecoder_eq`). The
normalization `‖η‖⁻²` of the read at the point of the frame is not zero when the projection of the link has nonzero
trace (`frameNorm_ne_zero`): the unit of the frame is then not zero, and a column of zero norm is zero
(`col_eq_zero_of_norm`).

The generated columns of an object of the frame category are the generated maps from the empty word to its word
(`genCols`); the read at the point of the frame of a map carries generated columns to generated columns
(`close_mul_mem`). At a nonzero unit component, with the encoders at the unit of the frame, the decoding
`towerWordDec` of a reading `M` of a map from a word `L^n` to the tested word `L L`, after the encoding of a
generated column `v` of `A^n`, is the flat matrix of a generated column of `A A` (`frame_decode`): the decoding
identity of the frame (`decode_mat`) is the hypothesis of the decoding into a space of closed columns
(`towerWord_decode_mem`), with `t = ‖η‖⁻²`.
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

local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The adjoint of an encoding at a vector, reindexed by a permutation. -/
theorem enc_adj_step {Λ Y Y' : Type} [Fintype Λ] [Fintype Y] [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    (η : Matrix Λ Unit ℂ) (e : Unit × Y ≃ Y') :
    ofEquiv e ⬝ (ηᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((η ⊗ₖ (1 : Matrix Y Y ℂ)) ⬝ (ofEquiv e)ᴴ)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- The decoder at the unit of the frame is the adjoint of the encoder. -/
theorem frameDecoder_eq {U : FrameCat.Input} (Y : FrameCat U) : frameDecoder Y = (frameEncoder Y)ᴴ :=
  enc_adj_step (frameUnitCol U) (Equiv.uniqueProd (Word.Index U.F₁.dim (word Y)) Unit)

/-- A column with zero squared norm is zero. -/
theorem col_eq_zero_of_norm {Λ : Type} [Fintype Λ] (η : Matrix Λ Unit ℂ) (h : (ηᴴ ⬝ η) () () = 0) : η = 0 := by
  have hs : ∑ i, Complex.normSq (η i ()) = 0 := by
    have e : ((∑ i, Complex.normSq (η i ()) : ℝ) : ℂ) = 0 := by
      rw [← h, Complex.ofReal_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, conjTranspose_apply]
      rfl
    exact_mod_cast e
  ext i u
  cases u
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hs i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

section Encoder

variable {U : FrameCat.Input} {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ}
  {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V} {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)}

include hV in
/-- **The normalization of the read at the point of the frame is not zero** when the projection of a corner of
the reference has nonzero trace: the unit of the frame is then not zero. -/
theorem frameNorm_ne_zero (hσ : (refFrobenius U).τ (Supported.pA hp) ≠ 0) : frameNorm U ≠ 0 := by
  intro h0
  apply hσ
  rw [← frameUnitCol_sigma (hV := hV)]
  have hd : (((U.k - 1).descFactorial U.m : ℕ) : ℂ) = 0 := inv_eq_zero.mp h0
  have hn : ((U.B.frameUnitCo U.D U.m)ᴴ ⬝ U.B.frameUnitCo U.D U.m) () () = 0 :=
    (U.B.frameUnitCo_norm U.D U.m U.hD).trans hd
  rw [frameUnitCol_eq, col_eq_zero_of_norm _ hn, Matrix.mul_zero, Matrix.zero_apply]

end Encoder

/-- **The generated columns of an object of the frame category**, in the coordinates of the base alphabet: the
generated maps from the empty word to its word. -/
def genCols {U : FrameCat.Input} (Y : FrameCat U) : Submodule ℂ (Matrix (Word.Index U.F₁.dim (word Y)) Unit ℂ) :=
  U.alph.homSpan .empty (word Y)

/-- **The read at the point of the frame of a map, applied to a generated column, is generated.** -/
theorem close_mul_mem {U : FrameCat.Input} {Y Z : FrameCat U} (F : Y ⟶ Z)
    {v : Matrix (Word.Index U.F₁.dim (word Y)) Unit ℂ} (hv : v ∈ genCols Y) : close F ⬝ v ∈ genCols Z :=
  U.alph.comp_mem hv (close_mem F)

section Tower

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)

/-- **The decoding at the frame of a map read from a word `L^n` to the tested word `L L`** (Section 43, the
read-back and the decoding): at a nonzero unit component, with the encoders at the unit of the frame, the decoding
after a reading `M` of a map after the encoding of a generated column `v` of `A^n` is the flat matrix of a generated
column of `A A` (`τ(p)⁻¹ ‖η‖² · close F · v` for the map `F` of the frame category under the map read by `M`). -/
theorem frame_decode {q : ℕ} (e1 : Word.Index U.F₁.dim (word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin q)
    (ho : o ≠ 0) {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) (n : ℕ)
    {v : Matrix (Word.Index U.F₁.dim (word (towerWordSum Xs gens o L idxL (.inr iA) n))) Unit ℂ}
    (hv : v ∈ genCols (towerWordSum Xs gens o L idxL (.inr iA) n)) {M : FM}
    (hM : CornerRd (cornerFunctor Fo hl).ranges Rm D hz
      (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
      [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
        lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1] M) :
    ∃ ψ ∈ genCols (towerWordSum Xs gens o L idxL (.inr iA) 2),
      fmul (q * q) (fsz (cornerFunctor Fo hl).ranges Rm D hz
          [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
            lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1]) 1
        (towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz
          ((refFrobenius U).τ (Supported.pA hp)))
        (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
            [lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1,
              lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1])
          (fsz (cornerFunctor Fo hl).ranges Rm D hz
            (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) 1 M
          (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz
              (olc (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))) (q ^ n) 1
            (encV (cornerFunctor Fo hl).ranges Rm D hz
              (fun _ => towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L
                idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
              (fun _ => q) (List.replicate n (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)))
            (matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) L idxL
                (fun _ _ => Equiv.refl _) (Equiv.refl Unit)
                (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
                e1 n).trans (finCongr (repSz_pow q n _))) finOneEquiv.symm v))) =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) L idxL
            (fun _ _ => Equiv.refl _) (Equiv.refl Unit) (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
            e1 2).trans (finCongr (repSz_two q _))) finOneEquiv.symm ψ :=
  towerWord_decode_mem (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
    (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) (fun X Y => frameEncoder_tensor X Y)
    frameEncoder_unit hz _ n v hM (frameNorm_ne_zero (hV := hV) (frame_tau_ne_zero (hV := hV) hl ho))
    (frameDecoder_eq _) (fun f => close (towerWordHom L idxL w f)) (fun f => decode_mat Fo hl L idxL w z f)
    (genCols _) (fun f => close_mul_mem (towerWordHom L idxL w f) hv)

end Tower

end SymPlGH.Evaluation.Frames.FrameCat
