module

public import SymPlGH.Paper.Section15PiecesChartRegularPairMul
public import SymPlGH.Paper.Section15PiecesChartSignedSummand
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsHex

/-!
# Multiplication of two split pairs on the words

Removing the terminal unit of a word gives the multiplication on the
underlying bundle. In these coordinates the crossing moves the third
letter past the first two, with the fourth letter fixed.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace ChartRegularPair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => zeroAlgU M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => bundleCross M xfer roots conj keep positive d (BA) (BA)
set_option quotPrecheck false in
set_option hygiene false in
local notation "m₀" => ((zeroAlgScale M d)⁻¹ • (zeroAlgCode M xfer roots conj keep positive d hpc).m)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => wordCrossB M xfer roots conj keep positive d hpc

private def e1 (B : LO) : WL [B] ≃ B.L where
  toFun x := x.1
  invFun x := (x, ())
  left_inv := fun ⟨_, ⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

private def e2 (B : LO) : WL [B,B] ≃ B.L × B.L where
  toFun x := (x.1,x.2.1)
  invFun x := (x.1,x.2,())
  left_inv := fun ⟨_,_,⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

private def e4 (B : LO) : WL [B,B,B,B] ≃ (B.L × B.L) × (B.L × B.L) where
  toFun x := ((x.1,x.2.1), (x.2.2.1, x.2.2.2.1))
  invFun x := (x.1.1,x.1.2,x.2.1,x.2.2,())
  left_inv := fun ⟨_,_,_,_,⟨⟩⟩ => rfl
  right_inv := fun _ => rfl

local notation "E₁" => e1 M xfer roots conj keep positive d hpc
local notation "E₂" => e2 M xfer roots conj keep positive d hpc
local notation "E₄" => e4 M xfer roots conj keep positive d hpc

private theorem reindex_prod (B : LO) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)
    (ml : Matrix B.L (B.juxt B).L ℂ) :
    prodWord M xfer roots conj keep positive d hpc B U ml =
      (ml * Uᴴ).submatrix (E₁ B) (E₂ B) := by
  ext ⟨x,⟨⟩⟩ ⟨a,b,⟨⟩⟩
  exact prodWord_apply M xfer roots conj keep positive d hpc B U ml x a b

private theorem reindex_juxt (B : LO) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ) :
    juxtWordMapAdj M xfer roots conj keep positive d hpc B B U =
      Uᴴ.submatrix (E₁ (B.juxt B)) (E₂ B) := by
  ext ⟨x,⟨⟩⟩ ⟨a,b,⟨⟩⟩
  change (Uᴴ ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) (x, ()) ((a,b),()) = Uᴴ x (a,b)
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

private theorem reindex_double (A B : LO)
    {f : Matrix (WL [B]) (WL [A,A]) ℂ} {m : Matrix B.L (A.L × A.L) ℂ}
    (hf : f = m.submatrix (E₁ B) (E₂ A)) :
    WT f f = (m ⊗ₖ m).submatrix (E₂ B) (E₄ A) := by
  rw [hf]
  ext ⟨b,b',⟨⟩⟩ ⟨a,a',c,c',⟨⟩⟩
  rfl

private theorem reindex_cross (B : LO) :
    WT (WC [B,B] [B]) (1 : Matrix (WL [B]) (WL [B]) ℂ) =
      ((successivePass (bundleCross M xfer roots conj keep positive d B B)
        (bundleCross M xfer roots conj keep positive d B B) ⊗ₖ
          (1 : Matrix B.L B.L ℂ)).submatrix (pairRegroupOut B.L) (pairRegroupIn B.L)).submatrix
            (E₄ B) (E₄ B) := by
  ext ⟨z,a,b,c,⟨⟩⟩ ⟨x,y,w,e,⟨⟩⟩
  change wordCross M xfer roots conj keep positive d hpc [B,B] [B] ((z,()),(a,b,())) ((x,y,()),(w,())) *
    (1 : Matrix (WL [B]) (WL [B]) ℂ) (c,()) (e,()) =
    successivePass (bundleCross M xfer roots conj keep positive d B B)
      (bundleCross M xfer roots conj keep positive d B B) (z,(a,b)) ((x,y),w) *
        (1 : Matrix B.L B.L ℂ) c e
  rw [wordCross_pair_entry]
  simp [Matrix.one_apply]

/-- The map joining the two separate letters to a single pair. -/
abbrev joinWord : Matrix (WL [Z₀]) (WL [BA, BA]) ℂ :=
  juxtWordMapAdj M xfer roots conj keep positive d hpc (BA) (BA) W₀

/-- The original product of the grade-zero wire, before normalisation. -/
abbrev scalarLegWord : Matrix (WL [BA]) (WL [BA, BA]) ℂ :=
  (zeroAlgScale M d)⁻¹ • zeroMulWord M xfer roots conj keep positive d hpc

local notation "J₀" => joinWord M xfer roots conj keep positive d hpc
local notation "Aₘ" => scalarLegWord M xfer roots conj keep positive d hpc

private theorem reindex_scaled (B : LO) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)
    (ml : Matrix B.L (B.juxt B).L ℂ) (s : ℂ) :
    s • prodWord M xfer roots conj keep positive d hpc B U ml =
      (s • bundleProductMap M xfer roots conj keep positive d hpc B U ml).submatrix (E₁ B) (E₂ B) := by
  rw [reindex_prod]
  rfl

private theorem reindex_leg :
    Aₘ = (m₀).submatrix (E₁ BA) (E₂ BA) :=
  reindex_scaled M xfer roots conj keep positive d hpc (BA) W₀
    (zeroAlgMl M xfer roots conj keep positive d hpc) (zeroAlgScale M d)⁻¹

end ChartRegularPair

open ChartRegularPair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "W₀" => zeroAlgU M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => bundleCross M xfer roots conj keep positive d (BA) (BA)
set_option quotPrecheck false in
set_option hygiene false in
local notation "m₀" => ((zeroAlgScale M d)⁻¹ • (zeroAlgCode M xfer roots conj keep positive d hpc).m)

local notation "J₀" => joinWord M xfer roots conj keep positive d hpc
local notation "Aₘ" => scalarLegWord M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
local notation "WC" => wordCrossB M xfer roots conj keep positive d hpc

set_option maxHeartbeats 550000 in
include lxfer in
/-- Multiplication of two joined pairs is the joined product of the separate
legs after the passage of the first pair past the next first leg. -/
theorem chart_regular_pair_word
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml) :
    prodWord M xfer roots conj keep positive d hpc (Z₀) U ml *
      (show Matrix (WL [Z₀,Z₀]) (WL [BA,BA,BA,BA]) ℂ from WT J₀ J₀) =
      J₀ * ((show Matrix (WL [BA,BA]) (WL [BA,BA,BA,BA]) ℂ from WT Aₘ Aₘ) *
        (show Matrix (WL [BA,BA,BA,BA]) (WL [BA,BA,BA,BA]) ℂ from
          WT (WC [BA, BA] [BA]) (1 : Matrix (WL [BA]) (WL [BA]) ℂ))) := by
  have he := (chart_regular_pair_mul M xfer roots conj keep positive d lxfer hpc hU hml).eq
  rw [loopPairCompose_eq] at he
  have hj := reindex_juxt M xfer roots conj keep positive d hpc (BA) W₀
  have hm := reindex_leg M xfer roots conj keep positive d hpc
  rw [reindex_double M xfer roots conj keep positive d hpc (BA) (Z₀) hj,
    reindex_double M xfer roots conj keep positive d hpc (BA) (BA) hm,
    reindex_cross M xfer roots conj keep positive d hpc (BA), reindex_prod]
  unfold joinWord
  rw [hj, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, he]


set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)
local notation "IK" => (1 : Matrix (Fin k) (Fin k) ℂ)
local notation "Jₗ" => (IK ⊗ₖ J₀)
local notation "Aₗ" => (IK ⊗ₖ Aₘ)

private theorem pair_lwc_eq (U V : List (LiftObj M xfer roots conj keep positive d hpc)) :
    LWC U V = IK ⊗ₖ WC U V := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rfl

set_option maxHeartbeats 320000 in
/-- The same product diagram as a composition of products and crossings
of the lifts. The numbering has no effect on the terminal unit. -/
theorem chart_regular_pair_lift
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml) :
    (IK ⊗ₖ prodWord M xfer roots conj keep positive d hpc (Z₀) U ml) *
      (show Matrix (LL [Z₀,Z₀]) (LL [BA,BA,BA,BA]) ℂ from LWP Jₗ Jₗ) =
      Jₗ * ((show Matrix (LL [BA,BA]) (LL [BA,BA,BA,BA]) ℂ from LWP Aₗ Aₗ) *
        (show Matrix (LL [BA,BA,BA,BA]) (LL [BA,BA,BA,BA]) ℂ from
          LWP (LWC [BA, BA] [BA]) (1 : Matrix (LL [BA]) (LL [BA]) ℂ))) := by
  have he := chart_regular_pair_word M xfer roots conj keep positive d lxfer hpc hU hml
  rw [pair_lwc_eq, liftWordProd_one_kron_both, liftWordProd_one_kron_both, liftWordProd_one_kron_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, he]
  simp only [Matrix.one_mul, wordTensor]

end SymPlGH.Paper.Section15Steps

