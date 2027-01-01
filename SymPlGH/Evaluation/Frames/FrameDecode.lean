module

public import SymPlGH.Evaluation.Frames.FrameAmbient
public import SymPlGH.Decision.Compile.Bal.TowerChart

/-!
# The decoding of the frame ambient at the words in `A`

See Theorem 43.4 (the containment test runs on the replica with sole self-dual carrier `A`, encoding
`A` identically and `X` isometrically in `A A`; the tested `A A` is a carrier word, decoded as in Section 43),
Theorem 43.9 (reading back at the frame unit uses a native map and its adjoint; for free images use
`J_W = η' ⊗ 1_W` in merged coordinates, with the normalized counit for the left inverse) and Section 43.

A map of the realized category of the frame ambient (the self-adjoint ranges of the corner of a unit
projection of `Tc`, realized over the corner of the frame) is carried down to the frame bimodules by the
inclusions of its realized ranges, one layer at a time (`towerChart`, for the realization `towerR` of the
component at the realization of the frame category): in these charts the realized matrix of a map is the frame
matrix of an entry of its underlying matrix of maps of the frame category (`frameChart_map`, from
`towerChart_map`).

On the words in a range `L` of the corner whose chosen summand is the letter `A` of the frame category, the
summand under `L^n` is the frame word `A^n` (`word_towerWordSum`). Written through a unitary identification `w`
of `L` with a realized letter, the reading of a map `f` from a word `L^n` to a word `L^m` (the tested word `L L`
at `m = 2`) is, in the charts of the two words (`towerWordChart`), the frame matrix of a map `F = towerWordHom f`
of the frame category (`towerWordChart_map`). Reading at the unit `η` of the frame on both sides gives the read of
`F` at the point of the frame (`FrameCat.close`): with the decoder `η*/‖η‖² ⊗ 1` on `L^m` and the encoder
`η ⊗ 1` on `L^n`,

    decoder · reading of f · encoder = close F                                  (`decode_mat`)

for every map `f` between the right-nested words; for every flat reading between words with the codes of `L^n`
and `L^m` the same follows by `fmul_read_chart` (the flat product is the matrix product in the charts of the
words), `towerWordChart_map` and `close_eq_decoder`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.FrameCat

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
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

/-! ### The read at the point of the frame in the frame coordinates -/

section Close

variable {U : FrameCat.Input}

/-- The coordinates of the unit of the frame. -/
abbrev frameUnitCol (U : FrameCat.Input) : Matrix (Fin U.N) Unit ℂ :=
  (U.iota)ᴴ ⬝ CodeOpeningCoordinates.frameUnitMat U.D U.m

/-- The normalization of the read at the point of the frame. -/
abbrev frameNorm (U : FrameCat.Input) : ℂ := (((U.k - 1).descFactorial U.m : ℕ) : ℂ)⁻¹

/-- **The read at the point of the frame is the frame matrix read at the coordinates of the unit.** -/
theorem close_eq_frameMat {X Y : FrameCat U} (h : X ⟶ Y) :
    close h = frameNorm U •
      (ofEquiv (Equiv.uniqueProd (Word.Index U.F₁.dim (word Y)) Unit) ⬝
        (((frameUnitCol U)ᴴ ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word Y)) ℂ)) ⬝
          U.B.frameMat U.D U.m U.hD h.hom ⬝
          (frameUnitCol U ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ))) ⬝
        (ofEquiv (Equiv.uniqueProd (Word.Index U.F₁.dim (word X)) Unit))ᴴ) := by
  have hl : ((CodeOpeningCoordinates.frameUnitMat U.D U.m)ᴴ ⊗ₖ
      (1 : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word Y)) ℂ)) ⬝
      ((U.iota) ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word Y)) ℂ)) =
      (frameUnitCol U)ᴴ ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word Y)) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hr : ((U.iota)ᴴ ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ)) ⬝
      (CodeOpeningCoordinates.frameUnitMat U.D U.m ⊗ₖ
        (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ)) =
      frameUnitCol U ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hread : read h = (U.iota ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word Y)) ℂ)) ⬝
      U.B.frameMat U.D U.m U.hD h.hom ⬝
      ((U.iota)ᴴ ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ)) := rfl
  unfold close
  rw [hread, ← hl, ← hr]
  simp only [Matrix.mul_assoc]

/-- Five products of matrices, regrouped. -/
theorem mul_five_assoc {p q b c t r : Type*} [Fintype q] [Fintype b] [Fintype c] [Fintype t]
    (E : Matrix p q ℂ) (A : Matrix q b ℂ) (F : Matrix b c ℂ) (B : Matrix c t ℂ) (E' : Matrix t r ℂ) :
    E ⬝ (A ⬝ F ⬝ B) ⬝ E' = (E ⬝ A) ⬝ F ⬝ (B ⬝ E') := by
  simp only [Matrix.mul_assoc]

/-- **The decoder at the unit of the frame** on a word: `η* ⊗ 1` on the coordinates of its realization. -/
def frameDecoder (Y : FrameCat U) : Matrix (Word.Index U.F₁.dim (word Y)) ((realization U).obj Y).bim.ι ℂ :=
  ofEquiv (Equiv.uniqueProd (Word.Index U.F₁.dim (word Y)) Unit) ⬝
    ((frameUnitCol U)ᴴ ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word Y)) ℂ))

/-- **The encoder at the unit of the frame** on a word: `η ⊗ 1` on the coordinates of its realization. -/
def frameEncoder (X : FrameCat U) : Matrix ((realization U).obj X).bim.ι (Word.Index U.F₁.dim (word X)) ℂ :=
  (frameUnitCol U ⊗ₖ (1 : Matrix (Word.Index U.F₁.dim (word X)) (Word.Index U.F₁.dim (word X)) ℂ)) ⬝
    (ofEquiv (Equiv.uniqueProd (Word.Index U.F₁.dim (word X)) Unit))ᴴ

/-- **The read at the point of the frame is the normalized realized matrix between the decoder and the
encoder**: `close h = ‖η‖⁻² (η* ⊗ 1) h (η ⊗ 1)`. -/
theorem close_eq_decoder {X Y : FrameCat U} (h : X ⟶ Y) :
    close h = frameNorm U • (frameDecoder Y ⬝ mat ((realization U).map h) ⬝ frameEncoder X) :=
  (close_eq_frameMat h).trans (congrArg (frameNorm U • ·) (mul_five_assoc _ _ _ _ _))

end Close

/-! ### The charts of the realized ranges -/

section Chain

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))}
  {gens : Set (NaturalCat Xs)}

variable {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]

variable {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp)

/-! ### The words in a letter of the corner -/

/-- The right-nested frame words in the letter `A`. -/
abbrev wordA (n : ℕ) : Word Unit := canonL (List.replicate n ())

variable (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)

variable {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  {D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} {iA : κ} (w : L ⟶ Rm iA)
  (z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))

/-- **The decoding identity** (Theorems 43.4 and 43.9): for a map `f` from the realized word `L^n` to the realized
word `L^m` (the tested word `L L` at `m = 2`), the decoder `η* ⊗ 1` on the chart of `L^m`, the reading of `f`
(`towerWordRead`) and the encoder `η ⊗ 1` on the chart of `L^n`, normalized by `‖η‖⁻²`, give the read at the point
of the frame of a map of the frame category (`towerWordHom`). For the flat readings between words with the codes
of `L^n` and `L^m` the same follows by `fmul_read_chart`, `towerWordChart_map` and `close_eq_decoder`. -/
theorem decode_mat {n m : ℕ} (f : real (gl Rm D) (lwA (.inr iA) n) ⟶ real (gl Rm D) (lwA (.inr iA) m)) :
    frameNorm U • ((frameDecoder (towerWordSum Xs gens o L idxL (.inr iA) m) ⬝
        (towerWordChart (realization U) Fo hl L idxL w z m)ᴴ) ⬝ towerWordRead (realization U) Fo hl z f ⬝
        (towerWordChart (realization U) Fo hl L idxL w z n ⬝
          frameEncoder (towerWordSum Xs gens o L idxL (.inr iA) n))) =
      close (towerWordHom L idxL w f) :=
  Eq.trans (congrArg (frameNorm U • ·)
      (mul_sandwich_assoc _ _ _ _ _ (towerWordChart_map (realization U) Fo hl L idxL w z f)))
    (close_eq_decoder _).symm

end Chain

end SymPlGH.Evaluation.Frames.FrameCat
