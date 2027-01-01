module

public import SymPlGH.Decision.Compile.Bal.TowerLift
public import SymPlGH.Evaluation.Frames.FrameGram

/-!
# The read-back of lifted maps of the component at the frame

See Theorem 43.9, on opening after the rows: every generated map `f` has free image `1_{K'} ⊗ f`
(Lemma 13.19); for free images use `J_W = η' ⊗ 1_W` in merged coordinates. For free images use
`J_W = η' ⊗ 1_W` in merged coordinates ... Natural maps and their adjoints give both
intertwining equations (Lemma 13.19, Theorem 43.4 and Section 43).

At the frame ambient the encoder `η ⊗ 1` at the unit of the frame reads an opened map `1 ⊗ f` as `f`
(`one_kron_mul_frameEncoder`, from `one_kron_mul_enc`). Left multiplication by the projection `p = V V^*` of the link
is `p ⊗ 1` on the realization of every word (`realization_leftP`) and commutes with `1 ⊗ f`, so an opened map followed
by `p ⊗ 1`, read in a chart that absorbs `p ⊗ 1`, carries the encoder of its source to the encoder of its target times
`f`, and its adjoint carries the encoder of its target to the encoder of its source times `f^*` (`frame_enc_leftP`,
`frame_enc_leftP_adj`, from `frame_absorb_step` and `frame_absorb_step_adj`, over abstract objects of the frame
category).

For a map `φ` of `Tc` between the objects under two ranges of the corner whose projections, and those of the ranges of
`Tc` under them, are realized as left multiplication by `p`, and whose entry is realized as `1 ⊗ f`, the realized entry
of the lift of `φ` is the entry followed by `p ⊗ 1` (`mat_towerHom_cornerLift`), and the chart of the target absorbs
`p ⊗ 1` (`towerChart_mul_leftP`): the realized entry carries the encoder of the source at the unit of the frame to the
encoder of the target times `f`, and its adjoint the other way times `f^*` (`frame_towerChart_cornerLift`,
`frame_towerChart_cornerLift_adj`). These are the hypotheses of the read-back of the generators on the words in one
range of the corner (`towerWordEnc_towerGen`, `bimRead_encV_towerGen` and their adjoint forms, Rows (I)).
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

section Steps

/-- The encoder `η ⊗ 1` reads an opened map `1 ⊗ f` as `f`. -/
theorem one_kron_mul_enc {Λ I J : Type} [Fintype Λ] [Fintype I] [Fintype J] [DecidableEq Λ] [DecidableEq I]
    [DecidableEq J]
    (η : Matrix Λ Unit ℂ) (f : Matrix J I ℂ) :
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ f) ⬝ ((η ⊗ₖ (1 : Matrix I I ℂ)) ⬝ (ofEquiv (Equiv.uniqueProd I Unit))ᴴ) =
      ((η ⊗ₖ (1 : Matrix J J ℂ)) ⬝ (ofEquiv (Equiv.uniqueProd J Unit))ᴴ) ⬝ f := by
  have h1 : (ofEquiv (Equiv.uniqueProd J Unit))ᴴ ⬝ f =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ f) ⬝ (ofEquiv (Equiv.uniqueProd I Unit))ᴴ := by
    rw [ofEquiv_adj, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
    ext ⟨u, j⟩ i
    simp [Matrix.kroneckerMap_apply]
  rw [Matrix.mul_assoc _ _ f, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- **An opened map after a projection on the frame factor, read in a chart absorbing the projection, against the
encoders.** -/
theorem frame_absorb_step {a N I J : Type*} [Fintype N] [Fintype I] [Fintype J] [DecidableEq N] [DecidableEq I]
    [DecidableEq J] {T : Matrix a (N × J) ℂ} {H : Matrix (N × J) (N × I) ℂ} {p : Matrix N N ℂ}
    {f : Matrix J I ℂ} {Ei : Matrix (N × I) I ℂ} {Ej : Matrix (N × J) J ℂ}
    (hH : H = ((1 : Matrix N N ℂ) ⊗ₖ f) ⬝ (p ⊗ₖ (1 : Matrix I I ℂ)))
    (hT : T ⬝ (p ⊗ₖ (1 : Matrix J J ℂ)) = T) (hE : ((1 : Matrix N N ℂ) ⊗ₖ f) ⬝ Ei = Ej ⬝ f) :
    T ⬝ H ⬝ Ei = T ⬝ Ej ⬝ f := by
  have hcomm : ((1 : Matrix N N ℂ) ⊗ₖ f) ⬝ (p ⊗ₖ (1 : Matrix I I ℂ)) =
      (p ⊗ₖ (1 : Matrix J J ℂ)) ⬝ ((1 : Matrix N N ℂ) ⊗ₖ f) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [hH, hcomm, ← Matrix.mul_assoc, hT, Matrix.mul_assoc, hE, Matrix.mul_assoc]

/-- **The adjoint of an opened map after a self-adjoint projection on the frame factor**, read in a chart absorbing
the projection, against the encoders. -/
theorem frame_absorb_step_adj {a N I J : Type*} [Fintype N] [Fintype I] [Fintype J] [DecidableEq N]
    [DecidableEq I] [DecidableEq J] {T : Matrix a (N × I) ℂ} {H : Matrix (N × J) (N × I) ℂ} {p : Matrix N N ℂ}
    {f : Matrix J I ℂ} {Ei : Matrix (N × I) I ℂ} {Ej : Matrix (N × J) J ℂ}
    (hH : H = ((1 : Matrix N N ℂ) ⊗ₖ f) ⬝ (p ⊗ₖ (1 : Matrix I I ℂ))) (hps : pᴴ = p)
    (hT : T ⬝ (p ⊗ₖ (1 : Matrix I I ℂ)) = T) (hE : ((1 : Matrix N N ℂ) ⊗ₖ fᴴ) ⬝ Ej = Ei ⬝ fᴴ) :
    T ⬝ Hᴴ ⬝ Ej = T ⬝ Ei ⬝ fᴴ := by
  have hHa : Hᴴ = (p ⊗ₖ (1 : Matrix I I ℂ)) ⬝ ((1 : Matrix N N ℂ) ⊗ₖ fᴴ) := by
    rw [hH, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, hps]
  rw [hHa, ← Matrix.mul_assoc, hT, Matrix.mul_assoc, hE, Matrix.mul_assoc]

end Steps

section Encoder

variable {U : FrameCat.Input}

/-- **The encoder at the unit of the frame reads an opened map `1 ⊗ f` as `f`.** -/
theorem one_kron_mul_frameEncoder {X Y : FrameCat U}
    (f : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word X)) ℂ) :
    ((1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ f) ⬝ frameEncoder X = frameEncoder Y ⬝ f :=
  one_kron_mul_enc (frameUnitCol U) f

variable {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)}

/-- **An opened map followed by left multiplication by the projection, read against the encoders in a chart absorbing
the projection**, is the chart against the encoder times the opened matrix. -/
theorem frame_enc_leftP {X Y : FrameCat U} {a : Type*} (T : Matrix a ((realization U).obj Y).bim.ι ℂ) (h : X ⟶ Y)
    (f : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word X)) ℂ)
    (hf : U.B.frameMat U.D U.m U.hD h.hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ f)
    (hT : T ⬝ mat (CornerBim.leftP ((realization U).obj Y) hp hV) = T) :
    T ⬝ (mat ((realization U).map h) ⬝ mat (CornerBim.leftP ((realization U).obj X) hp hV)) ⬝ frameEncoder X =
      T ⬝ frameEncoder Y ⬝ f :=
  frame_absorb_step (congrArg₂ (· ⬝ ·) hf (realization_leftP (hV := hV) (hp := hp) X))
    ((congrArg (T ⬝ ·) (realization_leftP (hV := hV) (hp := hp) Y)).symm.trans hT) (one_kron_mul_frameEncoder f)

/-- **The adjoint of an opened map followed by left multiplication by the projection, read against the encoders in a
chart absorbing the projection.** -/
theorem frame_enc_leftP_adj {X Y : FrameCat U} {a : Type*} (T : Matrix a ((realization U).obj X).bim.ι ℂ)
    (h : X ⟶ Y) (f : Matrix (Word.Index U.F₁.dim (word Y)) (Word.Index U.F₁.dim (word X)) ℂ)
    (hf : U.B.frameMat U.D U.m U.hD h.hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ f)
    (hT : T ⬝ mat (CornerBim.leftP ((realization U).obj X) hp hV) = T) :
    T ⬝ (mat ((realization U).map h) ⬝ mat (CornerBim.leftP ((realization U).obj X) hp hV))ᴴ ⬝ frameEncoder Y =
      T ⬝ frameEncoder X ⬝ fᴴ := by
  have hps : (V * Vᴴ)ᴴ = V * Vᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact frame_absorb_step_adj (congrArg₂ (· ⬝ ·) hf (realization_leftP (hV := hV) (hp := hp) X)) hps
    ((congrArg (T ⬝ ·) (realization_leftP (hV := hV) (hp := hp) X)).symm.trans hT) (one_kron_mul_frameEncoder fᴴ)

end Encoder

section Tower

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp)

/-- **The realized entry of a lifted map of `Tc` with an opened entry intertwines the encoders at the unit of the
frame** in the chart of the target (Theorems 43.9 and 43.4): for a map `φ` of `Tc` between the objects under two
ranges of the corner whose projections, and the projections of the ranges of `Tc` under them, are realized as left
multiplication by the projection of the link, and whose entry is realized as `1 ⊗ f`. -/
theorem frame_towerChart_cornerLift {P Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    (φ : (cornerUnder P).obj.X ⟶ (cornerUnder Q).obj.X)
    (hPp : (towerR (realization U) (envDetector U S) Xs gens).map (cornerProjT P) =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (hP : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnder P).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (hQ : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnder Q).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (hQp : (towerR (realization U) (envDetector U S) Xs gens).map (cornerProjT Q) =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (i : (towerSum Xs gens o P).ι) (j : (towerSum Xs gens o Q).ι)
    {f : Matrix (Word.Index U.F₁.dim (word ((towerSum Xs gens o Q).X j)))
      (Word.Index U.F₁.dim (word ((towerSum Xs gens o P).X i))) ℂ}
    (hf : U.B.frameMat U.D U.m U.hD (natRangeUnd φ.hom.hom i j).hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ f) :
    towerChart (realization U) Fo hl Q j ⬝
        mat ((realization U).map (towerHom (Xs := Xs) (gens := gens) (o := o) (cornerLift φ) i j)) ⬝
        frameEncoder ((towerSum Xs gens o P).X i) =
      towerChart (realization U) Fo hl Q j ⬝ frameEncoder ((towerSum Xs gens o Q).X j) ⬝ f :=
  (congrArg (fun H : Matrix ((realization U).obj ((towerSum Xs gens o Q).X j)).bim.ι
      ((realization U).obj ((towerSum Xs gens o P).X i)).bim.ι ℂ =>
        towerChart (realization U) Fo hl Q j ⬝ H ⬝ frameEncoder ((towerSum Xs gens o P).X i))
      (mat_towerHom_cornerLift (realization U) φ hPp hP hQ hQp i j)).trans
    (frame_enc_leftP _ _ f hf (towerChart_mul_leftP (realization U) Fo hl Q hQ j))

/-- **The adjoint of the realized entry of a lifted map of `Tc` with an opened entry intertwines the encoders at the
unit of the frame** in the chart of the source. -/
theorem frame_towerChart_cornerLift_adj {P Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    (φ : (cornerUnder P).obj.X ⟶ (cornerUnder Q).obj.X)
    (hPp : (towerR (realization U) (envDetector U S) Xs gens).map (cornerProjT P) =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (hP : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnder P).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (hQ : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnder Q).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (hQp : (towerR (realization U) (envDetector U S) Xs gens).map (cornerProjT Q) =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (i : (towerSum Xs gens o P).ι) (j : (towerSum Xs gens o Q).ι)
    {f : Matrix (Word.Index U.F₁.dim (word ((towerSum Xs gens o Q).X j)))
      (Word.Index U.F₁.dim (word ((towerSum Xs gens o P).X i))) ℂ}
    (hf : U.B.frameMat U.D U.m U.hD (natRangeUnd φ.hom.hom i j).hom = (1 : Matrix (Fin U.N) (Fin U.N) ℂ) ⊗ₖ f) :
    towerChart (realization U) Fo hl P i ⬝
        (mat ((realization U).map (towerHom (Xs := Xs) (gens := gens) (o := o) (cornerLift φ) i j)))ᴴ ⬝
        frameEncoder ((towerSum Xs gens o Q).X j) =
      towerChart (realization U) Fo hl P i ⬝ frameEncoder ((towerSum Xs gens o P).X i) ⬝ fᴴ :=
  (congrArg (fun H : Matrix ((realization U).obj ((towerSum Xs gens o Q).X j)).bim.ι
      ((realization U).obj ((towerSum Xs gens o P).X i)).bim.ι ℂ =>
        towerChart (realization U) Fo hl P i ⬝ Hᴴ ⬝ frameEncoder ((towerSum Xs gens o Q).X j))
      (mat_towerHom_cornerLift (realization U) φ hPp hP hQ hQp i j)).trans
    (frame_enc_leftP_adj _ _ f hf (towerChart_mul_leftP (realization U) Fo hl P hP i))

end Tower

end SymPlGH.Evaluation.Frames.FrameCat
