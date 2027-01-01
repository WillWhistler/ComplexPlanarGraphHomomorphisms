module

public import SymPlGH.Problem.Actual.ActualBinaryProjectivePowers
public import SymPlGH.Problem.GridMixturePositiveSandwich
public import SymPlGH.Problem.Paid.PaidActualGridGadget
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Exact normalized graph words for the moment sandwich

The positive real sandwich is evaluated by its literal series and
parallel compositions over the original exact field. Dividing by
its known positive diagonal uses only a projective representative.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube tensor tensor_diag)
open scoped Classical Matrix

variable {d n : ℕ} {A : Type}

private theorem map_gridHadamard {J K L : Type} [Semiring K] [Semiring L]
    (f : K →+* L) (X Y : Matrix J J K) :
    (X ⊙ Y).map f = X.map f ⊙ Y.map f := by
  ext i j
  exact map_mul f _ _

private theorem normalize_actualGridDiagonal
    (F : ExactFieldPresentation) (Y : Fin n → Matrix (Cube d) (Cube d) F.K)
    (Z : Matrix (Cube d) (Cube d) F.K) (actual : PlanarBinaryGraphValue (Set.range Y) Z)
    (S : Matrix (Cube d) (Cube d) ℝ) (read : ∀ x y, F.complexEmbedding (Z x y) = (S x y : ℂ))
    (c : ℝ) (positive : 0 < c) (atZero : S (fun _ => false) (fun _ => false) = c) :
    ∃ W : Matrix (Cube d) (Cube d) F.K, PlanarBinaryGraphValue (Set.range Y) W ∧
      ∀ x y, F.complexEmbedding (W x y) = (S x y / c : ℝ) := by
  let zero : Cube d := fun _ => false
  let factor := Z zero zero
  have image : F.complexEmbedding factor = (c : ℂ) := (read _ _).trans (congrArg Complex.ofReal atZero)
  have nonzero : factor ≠ 0 := (map_ne_zero F.complexEmbedding).mp
    (image.trans_ne (Complex.ofReal_ne_zero.mpr positive.ne'))
  refine ⟨factor⁻¹ • Z,actual.scale _ (inv_ne_zero nonzero),fun x y => ?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀,image,read,Complex.ofReal_div,div_eq_mul_inv,mul_comm]

/-- Existence of a grid moment series sandwich. -/
theorem exists_actualGridMomentSeriesSandwich
    (F : ExactFieldPresentation) (Y : Fin n → Matrix (Cube d) (Cube d) F.K)
    (Pr S : Matrix (Cube d) (Cube d) F.K)
    (actualProbe : PlanarBinaryGraphValue (Set.range Y) Pr)
    (actualMoment : PlanarBinaryGraphValue (Set.range Y) S)
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (scale : ℝ) (scalePositive : 0 < scale)
    (probeRead : ∀ x y, F.complexEmbedding (Pr x y) = (scale * tensor ρ x y : ℝ))
    (active : Finset A) (nonempty : active.Nonempty) (mass : A → ℝ)
    (massPositive : ∀ a ∈ active, 0 < mass a) (h : A → Cube d)
    (momentRead : ∀ x y, F.complexEmbedding (S x y) = (realGridCharacterMixture active mass h x y : ℂ)) :
    ∃ (R Z : Matrix (Cube d) (Cube d) F.K) (m : ℕ) (diagonal : ℝ),
      PlanarBinaryGraphValue (Set.range Y) R ∧ PlanarBinaryGraphValue (Set.range Y) Z ∧
      (∀ x y, F.complexEmbedding (R x y) = (tensor ρ x y : ℂ)) ∧
      0 < m ∧ 0 < diagonal ∧
      (∀ x, gridMomentSeriesSandwich ρ active mass h m x x = diagonal) ∧
      (∀ x y, 0 < gridMomentSeriesSandwich ρ active mass h m x y) ∧
      (∀ x y, F.complexEmbedding (Z x y) = (gridMomentSeriesSandwich ρ active mass h m x y / diagonal : ℝ)) := by
  obtain ⟨R,actualR,Rread⟩ := normalize_actualGridDiagonal F Y Pr actualProbe
    (fun x y => scale * tensor ρ x y) probeRead scale scalePositive (by simp [tensor_diag])
  have probe (x y : Cube d) : F.complexEmbedding (R x y) = (tensor ρ x y : ℂ) := by
    simpa only [mul_div_cancel_left₀ _ scalePositive.ne'] using Rread x y
  obtain ⟨m,positiveM,positive⟩ := exists_positiveGridMomentSeriesSandwich ρ strict active nonempty mass
    massPositive h
  let raw := R ^ m * (S ⊙ R) * R ^ m
  have actualRaw : PlanarBinaryGraphValue (Set.range Y) raw := by
    change PlanarBinaryGraphValue (Set.range Y)
      (R ^ m * Matrix.of (fun x y => S x y * R x y) * R ^ m)
    exact ((actualR.series_power m positiveM).mul (actualMoment.hadamard actualR)).mul
      (actualR.series_power m positiveM)
  have mapR : R.map F.complexEmbedding = (Matrix.of (tensor ρ)).map Complex.ofRealHom := by
    ext x y
    exact probe x y
  have mapS : S.map F.complexEmbedding = (realGridCharacterMixture active mass h).map Complex.ofRealHom := by
    ext x y
    exact momentRead x y
  have readRaw : raw.map F.complexEmbedding =
      (gridMomentSeriesSandwich ρ active mass h m).map Complex.ofRealHom := by
    unfold raw gridMomentSeriesSandwich
    simp only [Matrix.map_mul,Matrix.map_pow,map_gridHadamard,mapR,mapS]
  let zero : Cube d := fun _ => false
  let diag := gridMomentSeriesSandwich ρ active mass h m zero zero
  have diagPos : 0 < diag := positive zero zero
  obtain ⟨Z,actualZ,readZ⟩ := normalize_actualGridDiagonal F Y raw actualRaw
    (gridMomentSeriesSandwich ρ active mass h m) (fun x y => congrFun (congrFun readRaw x) y)
    diag diagPos rfl
  exact ⟨R,Z,m,diag,actualR,actualZ,probe,positiveM,diagPos,
    fun x => gridMomentSeriesSandwich_diagonal_uniform ρ active mass h m x zero,positive,readZ⟩

end SymPlGH.TwoSorted
