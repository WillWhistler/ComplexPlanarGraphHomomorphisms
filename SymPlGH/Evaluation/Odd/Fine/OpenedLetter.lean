module

public import SymPlGH.Evaluation.Odd.Fine.OpenedActions
public import SymPlGH.Evaluation.Odd.Fine.BalFrobeniusUnit
public import SymPlGH.Evaluation.Odd.Chains.CornerBimodule

/-!
# The opened algebra at a component as a Frobenius algebra of the balanced word category

Lemma 15.17 (`N := F(A_L)` with the product `F(μ_(A_L))` and the unit `F(η)`;
in the proof, `m_abs` is special. It is a dagger Frobenius product as well), Section 44
(one corner per component), Lemma 13.19.

Data (`OpenedLetterData`): a letter `μ` with unit `ε` opened over the reference through a unitary
passage `c`, the opened product `N = openedMul m cᴴ μ` special dagger Frobenius with unit `u`, the
unit `ε` passing `c`, and a central projection `p = V Vᴴ` of the reference passing the carrier. The
opening `pK ⊗ Y` is a bimodule over the corner `V^* K V` (`OpenedLetterData.letter`, the recast of
the bimodule `openedStrandBim`). With `W = V ⊗ 1`, the corner product `Wᴴ N (W ⊗ W)` with unit
`Wᴴ u` is a special dagger Frobenius product (`compress_specialDaggerFrobenius`); it is left and right
linear and balanced over the corner, and its unit is central, all because `N` is a bimodule map over
the reference (`OpenedActions`) and `W` intertwines the actions of the corner with those of the
reference (`corner_left`, `corner_right`). So it is the flat product of a special dagger Frobenius
algebra of `BalObj` on the letter (`OpenedLetterData.frobeniusAlgebra`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ}

/-- **An opened letter at a component of the reference**: the letter, its passage, the opened
product with its unit, the unit of the letter passing the passage, and the component passing the
carrier. -/
structure OpenedLetterData (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (hV : CornerData (regularAlg m laws) V) (hp : V * Vᴴ ∈ regularAlg m laws) where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  c : Matrix (Y × X) (X × Y) ℂ
  cu : cᴴ * c = 1
  cu' : c * cᴴ = 1
  passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s)
  μ : Matrix Y (Y × Y) ℂ
  u : Matrix (X × Y) Unit ℂ
  hN : SpecialDaggerFrobeniusMatrix (openedMul m cᴴ μ) u 1
  ε : Y → ℂ
  hε : ∀ s y' b, ∑ y, ε y * cᴴ (s, y') (y, b) = if s = b then ε y' else 0
  hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0
  hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0
  pass : PassesCarrier m η c (V * Vᴴ)

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

attribute [instance] OpenedLetterData.fin OpenedLetterData.dec

/-- The opening of the carrier on the range of the component, over the reference. -/
abbrev bim : RefBimodule (regularAlg m laws) :=
  openedStrandBim laws hV hp D.cu D.cu' std D.passMul

/-- The opened letter is supported on the corner projection. -/
theorem supported : Supported hp D.bim :=
  ⟨openedStrandBim_left_p laws hV hp D.cu D.cu' std D.passMul,
    openedStrandBim_right_p laws hV hp D.cu D.cu' std D.passMul D.pass⟩

/-- **The letter**: the opening as a bimodule over the corner. -/
def letter : BimCat (cornerRefFrobenius hV) := ⟨Supported.recast D.supported⟩

/-- The coordinates `W = V ⊗ 1` of the opening on the component. -/
def W : Matrix (X × D.Y) (Fin r × D.Y) ℂ := V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)

/-- The opened product. -/
abbrev N : Matrix (X × D.Y) ((X × D.Y) × (X × D.Y)) ℂ := openedMul m D.cᴴ D.μ

/-- The adjoint of the opening isometry is `Vᴴ ⊗ₖ 1`. -/
theorem W_adj : D.Wᴴ = Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
  rw [W, conjTranspose_kronecker, conjTranspose_one]

/-- The opening isometry is an isometry. -/
theorem W_iso : D.Wᴴ * D.W = 1 := by
  rw [W_adj, W, ← mul_kronecker_mul, hV.iso, Matrix.one_mul, one_kronecker_one]

/-- The range projection of the opening isometry is `V Vᴴ ⊗ₖ 1`. -/
theorem W_proj : D.W * D.Wᴴ = (V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
  rw [W_adj, W, ← mul_kronecker_mul, Matrix.one_mul]

/-- The opened multiplication maps the range on the left factor into the range. -/
theorem proj_left : D.N * ((D.W * D.Wᴴ) ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) = D.W * D.Wᴴ * D.N := by
  rw [W_proj]
  exact openedMul_left laws D.hN D.ε D.hε D.hεμ hp

/-- The opened multiplication maps the range on the right factor into the range. -/
theorem proj_right :
    D.N * ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ (D.W * D.Wᴴ)) = D.W * D.Wᴴ * D.N := by
  have e := openedMul_right D.cu D.cu' D.passMul D.hN D.ε D.hμε (η := η) (V * Vᴴ)
  rw [D.pass] at e
  rw [W_proj]
  exact e

/-- **The corner product.** -/
abbrev mF : Matrix (Fin r × D.Y) ((Fin r × D.Y) × (Fin r × D.Y)) ℂ := D.Wᴴ * D.N * (D.W ⊗ₖ D.W)

/-- The opened letter multiplication `mF` with unit `Wᴴ * u` is a special dagger Frobenius algebra. -/
theorem mF_specialDaggerFrobenius : SpecialDaggerFrobeniusMatrix D.mF (D.Wᴴ * D.u) 1 :=
  compress_specialDaggerFrobenius D.hN D.W_iso D.proj_left D.proj_right

variable {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws)

include hT in
/-- The opening isometry intertwines the corner left action with the left action of `T`. -/
theorem W_left : D.W * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
    (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * D.W := by
  rw [W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, ← corner_right laws hV hT]

include hT in
/-- The adjoint opening isometry intertwines the left action of `T` with the corner left action. -/
theorem left_Wadj : ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * D.Wᴴ =
    D.Wᴴ * (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
  rw [W_adj, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, corner_left laws hV hT]

/-- The range of the opening commutes with the opened right action. -/
theorem proj_openedRight (T : Matrix X X ℂ) :
    D.W * D.Wᴴ * openedRight m η D.c T = openedRight m η D.c T * (D.W * D.Wᴴ) := by
  rw [W_proj, openedRight_eq_rightActM D.cu D.cu' D.passMul]
  exact kron_comm_rightActM laws hp _ _

/-- The right action of the corner in the coordinates `W`. -/
abbrev rightW (T : Matrix X X ℂ) : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ :=
  D.Wᴴ * openedRight m η D.c T * D.W

/-- The opening isometry intertwines the right actions. -/
theorem W_right (T : Matrix X X ℂ) : D.W * D.rightW T = openedRight m η D.c T * D.W := by
  calc D.W * D.rightW T = D.W * D.Wᴴ * openedRight m η D.c T * D.W := by
        simp only [rightW, Matrix.mul_assoc]
    _ = openedRight m η D.c T * (D.W * D.Wᴴ * D.W) := by
        rw [D.proj_openedRight]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, D.W_iso, Matrix.mul_one]

/-- The adjoint opening isometry intertwines the right actions. -/
theorem right_Wadj (T : Matrix X X ℂ) : D.rightW T * D.Wᴴ = D.Wᴴ * openedRight m η D.c T := by
  calc D.rightW T * D.Wᴴ = D.Wᴴ * (openedRight m η D.c T * (D.W * D.Wᴴ)) := by
        simp only [rightW, Matrix.mul_assoc]
    _ = D.Wᴴ * (D.W * D.Wᴴ) * openedRight m η D.c T := by
        rw [← D.proj_openedRight]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, D.W_iso, Matrix.one_mul]

include hT in
/-- The opened letter multiplication intertwines the left action of the compressed element `Vᴴ T
    V`. -/
theorem mF_left : D.mF * (((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) ⊗ₖ
      (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) =
    ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * D.mF := by
  have e : (D.W ⊗ₖ D.W) * (((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) ⊗ₖ
      (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) =
      ((T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) * (D.W ⊗ₖ D.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, D.W_left hT, Matrix.mul_one, Matrix.one_mul]
  calc D.mF * (((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) ⊗ₖ
        (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ))
      = D.Wᴴ * (D.N * ((T ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ))) *
          (D.W ⊗ₖ D.W) := by
        show D.Wᴴ * D.N * (D.W ⊗ₖ D.W) * _ = _
        rw [Matrix.mul_assoc (D.Wᴴ * D.N), e]; simp only [Matrix.mul_assoc]
    _ = ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * D.mF := by
        rw [openedMul_left laws D.hN D.ε D.hε D.hεμ hT, ← Matrix.mul_assoc D.Wᴴ,
          ← D.left_Wadj hT]
        simp only [mF, Matrix.mul_assoc]

/-- The opened letter multiplication intertwines the right action `rightW T`. -/
theorem mF_right (T : Matrix X X ℂ) :
    D.mF * ((1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ) ⊗ₖ D.rightW T) = D.rightW T * D.mF := by
  have e : (D.W ⊗ₖ D.W) * ((1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ) ⊗ₖ D.rightW T) =
      ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ openedRight m η D.c T) * (D.W ⊗ₖ D.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, D.W_right, Matrix.mul_one, Matrix.one_mul]
  calc D.mF * ((1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ) ⊗ₖ D.rightW T)
      = D.Wᴴ * (D.N * ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ openedRight m η D.c T)) *
          (D.W ⊗ₖ D.W) := by
        show D.Wᴴ * D.N * (D.W ⊗ₖ D.W) * _ = _
        rw [Matrix.mul_assoc (D.Wᴴ * D.N), e]; simp only [Matrix.mul_assoc]
    _ = D.rightW T * D.mF := by
        rw [openedMul_right D.cu D.cu' D.passMul D.hN D.ε D.hμε, ← Matrix.mul_assoc D.Wᴴ,
          ← D.right_Wadj]
        simp only [mF, Matrix.mul_assoc]

include hT in
/-- The opened letter multiplication is balanced: the right action on the first factor and the left
    action on the second factor agree after multiplication. -/
theorem mF_balanced : D.mF * (D.rightW T ⊗ₖ (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) =
    D.mF * ((1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ) ⊗ₖ ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ))) := by
  have e1 : (D.W ⊗ₖ D.W) * (D.rightW T ⊗ₖ (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) =
      (openedRight m η D.c T ⊗ₖ (1 : Matrix (X × D.Y) (X × D.Y) ℂ)) * (D.W ⊗ₖ D.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, D.W_right, Matrix.mul_one, Matrix.one_mul]
  have e2 : (D.W ⊗ₖ D.W) * ((1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ) ⊗ₖ
      ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ))) =
      ((1 : Matrix (X × D.Y) (X × D.Y) ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix D.Y D.Y ℂ))) * (D.W ⊗ₖ D.W) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, D.W_left hT, Matrix.mul_one, Matrix.one_mul]
  show D.Wᴴ * D.N * (D.W ⊗ₖ D.W) * _ = D.Wᴴ * D.N * (D.W ⊗ₖ D.W) * _
  rw [Matrix.mul_assoc (D.Wᴴ * D.N), Matrix.mul_assoc (D.Wᴴ * D.N), e1, e2, ← Matrix.mul_assoc (D.Wᴴ * D.N),
    ← Matrix.mul_assoc (D.Wᴴ * D.N), Matrix.mul_assoc D.Wᴴ, Matrix.mul_assoc D.Wᴴ,
    openedMul_balanced laws D.cu D.cu' D.passMul D.hN D.ε D.hε D.hεμ D.hμε hT]
  simp only [Matrix.mul_assoc]

include hT in
/-- The opened unit is central. -/
theorem unit_central : D.rightW T * (D.Wᴴ * D.u) = ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
    (D.Wᴴ * D.u) := by
  rw [← Matrix.mul_assoc, D.right_Wadj, ← Matrix.mul_assoc, D.left_Wadj hT, Matrix.mul_assoc,
    Matrix.mul_assoc, openedRight_unit laws D.cu D.cu' D.passMul D.hN D.ε D.hε D.hεμ D.hμε hT]

/-- The left action of the corner on the letter. -/
theorem letter_left (x : cornerAlg hV) :
    D.letter.bim.left x = (Vᴴ * (Supported.pre x : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) :=
  rfl

/-- The right action of the corner on the letter. -/
theorem letter_right (y : (cornerAlg hV)ᵐᵒᵖ) :
    D.letter.bim.right y = D.rightW (Supported.pre (unop y) : Matrix X X ℂ) := by
  change (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c _ * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = _
  rw [rightW, W_adj]
  rfl

end OpenedLetterData

variable {L : Type} (D : L → OpenedLetterData laws std hV hp)

/-- The letters of a family of opened letters. -/
abbrev openedLetters : L → BimCat (cornerRefFrobenius hV) := fun l => (D l).letter

/-- **The flat Frobenius data of an opened letter at a component.** -/
def openedFlatData (a : L) : FlatFrobeniusData (openedLetters D) a :=
  FlatFrobeniusData.ofSpecial (A := openedLetters D) (a := a) (D a).mF ((D a).Wᴴ * (D a).u)
    (D a).mF_specialDaggerFrobenius
    (bal_of_balanced (A := openedLetters D) (a := a) (D a).mF fun x => by
      rw [OpenedLetterData.letter_right, OpenedLetterData.letter_left, unop_op]
      exact (D a).mF_balanced (Supported.pre x).2)
    (fun x => by
      rw [OpenedLetterData.letter_left]
      exact (D a).mF_left (Supported.pre x).2)
    (fun y => by
      rw [OpenedLetterData.letter_right]
      exact (D a).mF_right _)
    (fun y => by
      rw [OpenedLetterData.letter_right, OpenedLetterData.letter_left]
      exact (D a).unit_central (Supported.pre (unop y)).2)

/-- **The special dagger Frobenius algebra of the balanced word category on an opened letter at a
component** (Lemma 15.17). -/
def openedFrobeniusAlgebra (a : L) :
    FrobeniusAlgebra (SymPlGH.Decision.Spaces.Pair.BalObj.monoidalDagger (openedLetters D)) :=
  (openedFlatData D a).frobeniusAlgebra

/-- The flat matrix of the multiplication of the opened Frobenius algebra is the flat
    multiplication. -/
theorem bflat_openedFrobeniusAlgebra_mul (a : L) :
    SymPlGH.Decision.Spaces.Pair.BalObj.bflat (openedFrobeniusAlgebra D a).mul = (D a).mF :=
  (openedFlatData D a).bflat_frobeniusAlgebra_mul

end SymPlGH.Evaluation.Odd.Fine
