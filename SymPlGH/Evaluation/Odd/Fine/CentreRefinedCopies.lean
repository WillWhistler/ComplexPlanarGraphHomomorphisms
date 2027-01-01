module

public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCut
public import SymPlGH.Evaluation.Odd.Fine.CopyCentreSpan

/-!
# The copies of the centre at the refined reference: central in the vacuum, spanning the centre (Lemma 15.17)

See Lemma 15.17.

At a reference refined by the centre code the copies of the centre are images `l(x_i) η` of elements `x_i` of the
corner (the points of the centre code are copies of the refined reference).

* `hostFlat_image_central`: the image `l(x) η` of an element of the reference commutes, as a left multiplication, with
  the left multiplication by every vector `b` on which `x` acts equally on both sides (`l(x) b = r(x) b`): both
  composites are the left multiplication by `l(x) b`. So the copies are central in the vacuum once the vacuum is
  neutral at them (`CentreRefinedCut.copy_central`, the input `S_central` of `CentralBlocks`).
* `hostFlat_image_fixed`, `hostFlat_image_orth`: the images of the copies are fixed by every bimodule endomorphism
  fixing the unit (the centre projection), and orthogonal for orthogonal self-adjoint idempotents.
* `CentreRefinedCut.loopVacuum_span`: the vacuum vectors fixed by the loop projection are combinations of the copies,
  given the trace of the centre projection is their number (the input `hzero` of `LoopSystem.ofLoopAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ) (laws : Hs.FrobeniusLaws)

include laws in
/-- **The image of an element of the reference is central against the vectors where it acts equally on both sides**:
`L(l(x) η) L(b) = L(b) L(l(x) η)` when `l(x) b = r(x) b`. -/
theorem hostFlat_image_central (x : K) {p : Matrix Hs.H.bo.bim.ι Unit ℂ} (hp : p = Hs.H.bo.bim.left x * hostFlatUnit Hs)
    {b : Matrix Hs.H.bo.bim.ι Unit ℂ} (hb : Hs.H.bo.bim.left x * b = Hs.H.bo.bim.right (op x) * b) :
    frobeniusLeftAction (hostFlatMul Hs) p * frobeniusLeftAction (hostFlatMul Hs) b =
      frobeniusLeftAction (hostFlatMul Hs) b * frobeniusLeftAction (hostFlatMul Hs) p := by
  subst hp
  have lw := hostFlat_laws Hs laws
  have hL : frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) = Hs.H.bo.bim.left x :=
    hostFlat_mulLeft Hs laws x
  have hR : frobeniusLeftAction (hostFlatMul Hs) b * (Hs.H.bo.bim.left x * hostFlatUnit Hs) =
      Hs.H.bo.bim.right (op x) * b := by
    have hr := hostFlat_mulRight Hs laws x
    rw [← frobRight_eq_mul_insertRightUnit] at hr
    rw [hostFlat_left_eq_right Hs laws x, leftAction_mul_eq_frobRight_mul, hr]
  have hLb : frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * b) =
      Hs.H.bo.bim.left x * frobeniusLeftAction (hostFlatMul Hs) b := by
    change hostFlatMul Hs * insertLeftUnit (Hs.H.bo.bim.left x * b) =
      Hs.H.bo.bim.left x * (hostFlatMul Hs * insertLeftUnit b)
    rw [← kron_one_insertLeftUnit, ← Matrix.mul_assoc, hostFlat_left_kron_one Hs laws x, Matrix.mul_assoc]
  calc frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) *
        frobeniusLeftAction (hostFlatMul Hs) b
      = frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * b) := by rw [hL, hLb]
    _ = frobeniusLeftAction (hostFlatMul Hs)
          (frobeniusLeftAction (hostFlatMul Hs) b * (Hs.H.bo.bim.left x * hostFlatUnit Hs)) := by rw [hR, hb]
    _ = _ := leftAction_leftAction lw b _

/-- **A bimodule endomorphism fixing the unit fixes the images of the reference**: `Z (l(x) η) = l(x) η`. -/
theorem hostFlat_image_fixed (Z : Hs.H ⟶ Hs.H) (hZη : mat (BalObj.hom Z) * hostFlatUnit Hs = hostFlatUnit Hs)
    (x : K) {p : Matrix Hs.H.bo.bim.ι Unit ℂ} (hp : p = Hs.H.bo.bim.left x * hostFlatUnit Hs) :
    mat (BalObj.hom Z) * p = p := by
  subst hp
  rw [← Matrix.mul_assoc, (BalObj.hom Z).left_comm x, Matrix.mul_assoc, hZη]

/-- **The images of orthogonal self-adjoint elements are orthogonal**: `(l(x) η)ᴴ (l(y) η) = 0` when `x y = 0`,
`x* = x`. -/
theorem hostFlat_image_orth {x y : K} (hx : star x = x) (hxy : x * y = 0) :
    (Hs.H.bo.bim.left x * hostFlatUnit Hs)ᴴ * (Hs.H.bo.bim.left y * hostFlatUnit Hs) = 0 := by
  rw [conjTranspose_mul, ← Hs.H.bo.bim.left_star, hx, Matrix.mul_assoc, ← Matrix.mul_assoc (Hs.H.bo.bim.left x),
    ← map_mul, hxy, map_zero, Matrix.zero_mul, Matrix.mul_zero]

/-- **The vectors fixed by a projection of the rank of the images of orthogonal elements are their combinations.** -/
theorem hostFlat_images_span (Z : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) (hZh : Zᴴ = Z) (hZ2 : Z * Z = Z) {n : ℕ}
    (x : Fin n → K) (hxs : ∀ i, star (x i) = x i) (hxx : ∀ i j, i ≠ j → x i * x j = 0)
    (hne : ∀ i, Hs.H.bo.bim.left (x i) * hostFlatUnit Hs ≠ 0)
    (hfix : ∀ i, Z * (Hs.H.bo.bim.left (x i) * hostFlatUnit Hs) = Hs.H.bo.bim.left (x i) * hostFlatUnit Hs)
    (htr : Z.trace = n) {w : Matrix Hs.H.bo.bim.ι Unit ℂ} (hw : Z * w = w) :
    ∃ t : Fin n → ℂ, w = ∑ i, t i • (Hs.H.bo.bim.left (x i) * hostFlatUnit Hs) :=
  span_of_trace hZh hZ2 (fun i => Hs.H.bo.bim.left (x i) * hostFlatUnit Hs) hfix
    (fun i j hij => hostFlat_image_orth Hs (hxs i) (hxx i j hij)) hne htr w hw

/-- The same for a family `p` given as the images. -/
theorem hostFlat_images_span' (Z : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) (hZh : Zᴴ = Z) (hZ2 : Z * Z = Z) {n : ℕ}
    (x : Fin n → K) (p : Fin n → Matrix Hs.H.bo.bim.ι Unit ℂ) (hp : ∀ i, p i = Hs.H.bo.bim.left (x i) * hostFlatUnit Hs)
    (hxs : ∀ i, star (x i) = x i) (hxx : ∀ i j, i ≠ j → x i * x j = 0) (hne : ∀ i, p i ≠ 0)
    (hfix : ∀ i, Z * p i = p i) (htr : Z.trace = n) {w : Matrix Hs.H.bo.bim.ι Unit ℂ} (hw : Z * w = w) :
    ∃ t : Fin n → ℂ, w = ∑ i, t i • p i := by
  have e : p = fun i => Hs.H.bo.bim.left (x i) * hostFlatUnit Hs := funext hp
  subst e
  exact hostFlat_images_span Hs Z hZh hZ2 x hxs hxx hne hfix htr hw

end HostFlat

section Refined

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} (A : CentreRefinedCut R)

namespace CentreRefinedCut

/-- The flat vacuum projection, in the coordinates of the host. -/
def vacFlat : Matrix A.Ks.host.H.bo.bim.ι A.Ks.host.H.bo.bim.ι ℂ := mat (BalObj.hom A.W.V.e)

/-- The flat loop projection of the whole host, in the coordinates of the host. -/
def loopFlat : Matrix A.Ks.host.H.bo.bim.ι A.Ks.host.H.bo.bim.ι ℂ := mat (BalObj.hom A.W.whole.loopProjH)

/-- **The copies of the centre are central in the vacuum** (Lemma 15.17; `CentralBlocks.S_central`): if the
copy `i` is the image `l(x_i) η` of an element of the corner and the vacuum is neutral at `x_i`
(Lemma 15.17; `l(x_i) b = r(x_i) b` on the vacuum), its left multiplication commutes with that of every
vacuum vector. -/
theorem copy_central {x : Fin A.nc → cornerAlg A.hV}
    (hcopy : ∀ i, A.copyVec i = A.Ks.host.H.bo.bim.left (x i) * hostFlatUnit A.Ks.host)
    (hneut : ∀ i (b : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ), A.vacFlat * b = b →
      A.Ks.host.H.bo.bim.left (x i) * b = A.Ks.host.H.bo.bim.right (op (x i)) * b)
    (i : Fin A.nc) {b : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ} (hb : A.vacFlat * b = b) :
    frobeniusLeftAction (hostFlatMul A.Ks.host) (A.copyVec i) * frobeniusLeftAction (hostFlatMul A.Ks.host) b =
      frobeniusLeftAction (hostFlatMul A.Ks.host) b * frobeniusLeftAction (hostFlatMul A.Ks.host) (A.copyVec i) := by
  exact hostFlat_image_central A.Ks.host A.hostLaws (x i) (hcopy i) (hneut i b hb)

/-- The centre projection fixes the copies (Lemma 15.17). -/
theorem centreFlat_copy {x : Fin A.nc → cornerAlg A.hV}
    (hcopy : ∀ i, A.copyVec i = A.Ks.host.H.bo.bim.left (x i) * hostFlatUnit A.Ks.host)
    (hZη : A.centreFlat * hostFlatUnit A.Ks.host = hostFlatUnit A.Ks.host) (i : Fin A.nc) :
    A.centreFlat * A.copyVec i = A.copyVec i := by
  exact hostFlat_image_fixed A.Ks.host (A.W.V.e ≫ sepMorW (BalObj.monoidalDagger (openedLetters A.Dl))
    A.W.V.mul A.W.V.unit A.W.V.self) hZη (x i) (hcopy i)

/-- **The vacuum part of the loop range is spanned by the copies** (Lemma 15.17; the input `hzero`): with
the copies images of orthogonal self-adjoint idempotents, the centre projection a projection fixing the copies and
every vacuum vector fixed by the loop projection, and its trace the number of copies. -/
theorem loopVacuum_span {x : Fin A.nc → cornerAlg A.hV}
    (hcopy : ∀ i, A.copyVec i = A.Ks.host.H.bo.bim.left (x i) * hostFlatUnit A.Ks.host)
    (hxs : ∀ i, star (x i) = x i) (hxx : ∀ i j, i ≠ j → x i * x j = 0) (hne : ∀ i, A.copyVec i ≠ 0)
    (hZh : A.centreFlatᴴ = A.centreFlat) (hZ2 : A.centreFlat * A.centreFlat = A.centreFlat)
    (hfix : ∀ i, A.centreFlat * A.copyVec i = A.copyVec i)
    (hZΛ : ∀ w : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ, A.vacFlat * w = w → A.loopFlat * w = w →
      A.centreFlat * w = w)
    (htr : A.centreFlat.trace = A.nc)
    {w : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ} (hw : A.vacFlat * w = w) (hΛ : A.loopFlat * w = w) :
    ∃ t : Fin A.nc → ℂ, w = ∑ i, t i • A.copyVec i := by
  exact hostFlat_images_span' A.Ks.host A.centreFlat hZh hZ2 x A.copyVec hcopy hxs hxx hne hfix htr (hZΛ w hw hΛ)

end CentreRefinedCut

end Refined

end SymPlGH.Evaluation.Odd.Fine
