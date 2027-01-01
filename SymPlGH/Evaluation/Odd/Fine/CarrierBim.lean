module

public import SymPlGH.Evaluation.Odd.Fine.LetterSeed
public import SymPlGH.Evaluation.Odd.Fine.FineLetter

/-!
# The opening of a carrier at a component as a bimodule, with its seed (Lemma 15.16)

Lemma 15.16 (`W := F(V)`; the seed `v : K → W` is the opening of the state
`U w / |U w|` of `V`, an isometry of `K`-bimodules: both outer codes pass `w` literally (Section 15), so `w` is
natural for the passages of `K` and its opening is `I_K ⊗ w` (Lemma 13.19)), Lemma 13.19.

`OpenedCarrierData`: a carrier opened over the reference through a unitary passage natural for
the product of the reference, at a component passing the carrier, with no product on the carrier
(the wire `W = F(V)` is of this kind). It is a bimodule over the corner (`OpenedCarrierData.letter`,
the recast of `openedStrandBim`). A unit vector of the carrier passed literally by the
reference gives the opened seed, an isometric map of bimodules from the corner
(`OpenedCarrierData.seed`, `seed_iso`), by the argument of `OpenedLetterData.seed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ}

/-- **An opened carrier at a component of the reference**: the passage of the reference through
the carrier, unitary and natural for the product, with the component passing the carrier. -/
structure OpenedCarrierData (laws : SpecialDaggerFrobeniusMatrix m η 1)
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
  pass : PassesCarrier m η c (V * Vᴴ)

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- The opened carrier underlying an opened letter. -/
def OpenedLetterData.toCarrier (D : OpenedLetterData laws std hV hp) :
    OpenedCarrierData laws std hV hp where
  Y := D.Y
  c := D.c
  cu := D.cu
  cu' := D.cu'
  passMul := D.passMul
  pass := D.pass

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

attribute [instance] OpenedCarrierData.fin OpenedCarrierData.dec

/-- The opening of the carrier on the range of the component, over the reference. -/
abbrev bim : RefBimodule (regularAlg m laws) :=
  openedStrandBim laws hV hp D.cu D.cu' std D.passMul

/-- The opening of a carrier is supported on the corner projection. -/
theorem supported : Supported hp D.bim :=
  ⟨openedStrandBim_left_p laws hV hp D.cu D.cu' std D.passMul,
    openedStrandBim_right_p laws hV hp D.cu D.cu' std D.passMul D.pass⟩

/-- **The opened carrier as a bimodule over the corner.** -/
def letter : BimCat (cornerRefFrobenius hV) := ⟨Supported.recast D.supported⟩

/-- The coordinates `V ⊗ 1` of the opening on the component. -/
def W : Matrix (X × D.Y) (Fin r × D.Y) ℂ := V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)

/-- The adjoint of the opening isometry is `Vᴴ ⊗ₖ 1`. -/
theorem W_adj : D.Wᴴ = Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
  rw [W, conjTranspose_kronecker, conjTranspose_one]

/-- The right action of the corner in the coordinates `W`. -/
abbrev rightW (T : Matrix X X ℂ) : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ :=
  D.Wᴴ * openedRight m η D.c T * D.W

/-- The left action of a corner element on the opened letter is its compression tensored with the
    identity. -/
theorem letter_left (x : cornerAlg hV) :
    D.letter.bim.left x = (Vᴴ * (Supported.pre x : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) :=
  rfl

/-- The right action of a corner element on the opened letter is the right action of its preimage. -/
theorem letter_right (y : (cornerAlg hV)ᵐᵒᵖ) :
    D.letter.bim.right y = D.rightW (Supported.pre (unop y) : Matrix X X ℂ) := by
  change (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c _ * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = _
  rw [rightW, W_adj]
  rfl

/-- **A vector of the carrier passed literally by the reference**: `c (k ⊗ w) = w ⊗ k`. -/
def PassesLiterally (w : Matrix D.Y Unit ℂ) : Prop :=
  ∀ k : Matrix X Unit ℂ, D.c * (k ⊗ₖ w) = w ⊗ₖ k

/-- The opened seed vector `(Vᴴ η) ⊗ w`. -/
def seedCol (w : Matrix D.Y Unit ℂ) : Matrix (Fin r × D.Y) Unit ℂ :=
  ((Vᴴ * η) ⊗ₖ w).submatrix id (fun _ => ((), ()))

/-- The opened seed vector of the carrier. -/
def seedVec (w : Matrix D.Y Unit ℂ) : Matrix D.letter.bim.ι Unit ℂ := D.seedCol w

/-- A matrix applied to the seed column, written through the Kronecker column `Vᴴ η ⊗ w`. -/
theorem mul_seedCol {n : Type} (w : Matrix D.Y Unit ℂ) (M : Matrix n (Fin r × D.Y) ℂ) :
    M * D.seedCol w = (M * ((Vᴴ * η) ⊗ₖ w)).submatrix id (fun _ => ((), ())) := by
  ext q u
  simp [seedCol, Matrix.mul_apply]

variable {D}

/-- For a literally passing column `w`, the right action of `T` on the seed is the seed of `T η`. -/
theorem rightW_seed {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) {T : Matrix X X ℂ} :
    D.rightW T * ((Vᴴ * η) ⊗ₖ w) = (Vᴴ * T * η) ⊗ₖ w := by
  have hpη : D.W * ((Vᴴ * η) ⊗ₖ w) = (V * Vᴴ * η) ⊗ₖ w := by
    rw [W, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hR : frobRight m (T * η) * (V * Vᴴ * η) = V * Vᴴ * (T * η) := by
    rw [← leftAction_mul_eq_frobRight_mul,
      ← IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hp]
  have cadj : D.cᴴ * (w ⊗ₖ (V * Vᴴ * (T * η))) = (V * Vᴴ * (T * η)) ⊗ₖ w := by
    rw [← hw, ← Matrix.mul_assoc, D.cu, Matrix.one_mul]
  unfold rightW openedRight
  rw [Matrix.mul_assoc, hpη, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hw,
    ← mul_kronecker_mul, Matrix.one_mul, hR, cadj, W_adj, ← mul_kronecker_mul, Matrix.one_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]

/-- For `T` in the regular algebra, the left action of `T` on the seed is the seed of `T η`. -/
theorem leftW_seed (w : Matrix D.Y Unit ℂ) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    ((Vᴴ * T * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((Vᴴ * η) ⊗ₖ w) = (Vᴴ * T * η) ⊗ₖ w := by
  rw [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc (Vᴴ * T * V), corner_left laws hV hT]

/-- **The two actions of the corner agree on the opened seed vector.** -/
theorem seedVec_central {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) (y : (cornerAlg hV)ᵐᵒᵖ) :
    D.letter.bim.right y * D.seedVec w = D.letter.bim.left (unop y) * D.seedVec w := by
  have key : D.rightW (Supported.pre (unop y) : Matrix X X ℂ) * D.seedCol w =
      ((Vᴴ * (Supported.pre (unop y) : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
        D.seedCol w := by
    rw [mul_seedCol, mul_seedCol, rightW_seed hw, leftW_seed w (Supported.pre (unop y)).2]
  rw [letter_right, letter_left]
  exact key

/-- The inner product of the seed column with a seed of `T η` factors through `w`. -/
theorem seedCol_inner (w : Matrix D.Y Unit ℂ) (T : Matrix X X ℂ) :
    ((D.seedCol w)ᴴ * ((Vᴴ * T * η) ⊗ₖ w).submatrix id (fun _ : Unit => ((), ()))) () () =
      ((Vᴴ * η)ᴴ * (Vᴴ * T * η)) () () * (wᴴ * w) () () := by
  have e : (D.seedCol w)ᴴ * ((Vᴴ * T * η) ⊗ₖ w).submatrix id (fun _ : Unit => ((), ())) =
      (((Vᴴ * η)ᴴ * (Vᴴ * T * η)) ⊗ₖ (wᴴ * w)).submatrix (fun _ : Unit => ((), ()))
        (fun _ : Unit => ((), ())) := by
    rw [seedCol, conjTranspose_submatrix]
    erw [← Matrix.submatrix_mul _ _ _ (Equiv.refl _)]
    · rw [conjTranspose_kronecker, mul_kronecker_mul]
    · exact (Equiv.refl _).bijective
  rw [e]
  rfl

/-- **The opened seed vector reads the trace of the corner.** -/
theorem seedVec_trace {w : Matrix D.Y Unit ℂ} (hn : (wᴴ * w) () () = 1) (x : cornerAlg hV) :
    ((D.seedVec w)ᴴ * D.letter.bim.left x * D.seedVec w) () () = (cornerRefFrobenius hV).τ x := by
  set T : regularAlg m laws := Supported.pre x
  have key : ((D.seedCol w)ᴴ * ((Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
      D.seedCol w) () () = (cornerRefFrobenius hV).τ x := by
    rw [Matrix.mul_assoc, mul_seedCol, leftW_seed w T.2, seedCol_inner, hn, mul_one]
    have hx : cornerHom hV T = x := Supported.pre_spec x
    set T' : regularAlg m laws := cornerIncl hV hp x with hT'
    have hT'v : (T' : Matrix X X ℂ) = V * (x : Matrix (Fin r) (Fin r) ℂ) * Vᴴ := rfl
    have hval : (Vᴴ * η)ᴴ * (Vᴴ * (T : Matrix X X ℂ) * η) = ηᴴ * ((T' : Matrix X X ℂ) * η) := by
      rw [hT'v, ← hx, cornerHom_apply, conjTranspose_mul, conjTranspose_conjTranspose]
      have h1 : V * (Vᴴ * (T : Matrix X X ℂ) * V) * Vᴴ = V * Vᴴ * (T : Matrix X X ℂ) * (V * Vᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hV.central _ T.2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
      have h2 : V * (Vᴴ * ((T : Matrix X X ℂ) * η)) = (T : Matrix X X ℂ) * (V * (Vᴴ * η)) := by
        rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc, hV.central _ T.2]
        simp only [Matrix.mul_assoc]
      rw [h2]
    rw [hval, unitValue_eq_trace laws std T'.2,
      ← regular_tau laws (matrixRefFrobenius (regularAlg m laws)) T',
      tau_corner hV (matrixRefFrobenius (regularAlg m laws)) (cornerRefFrobenius hV) hp T']
    · rw [hT', cornerLin_incl]
    · rw [hT'v]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
  rw [letter_left]
  exact key

variable (D)

/-- **The opened seed** `x ↦ x ((Vᴴ η) ⊗ w)` (Lemma 15.16): a map of bimodules from the corner. -/
def seed {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D.letter :=
  seedHom D.letter (D.seedVec w) (seedVec_central hw)

/-- **The opened seed is an isometry.** -/
theorem seed_iso {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) (hn : (wᴴ * w) () () = 1) :
    D.seed hw ≫ bimMonoidalDagger.adjoint (D.seed hw) = 𝟙 _ :=
  seedHom_iso D.letter (D.seedVec w) (seedVec_central hw) (seedVec_trace hn)

end OpenedCarrierData

section Resolution

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
  {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ} (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)

/-- **The opened carrier at a passing component of a slot resolution.** -/
def carrierData
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V' * V'ᴴ)) :
    OpenedCarrierData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV' hp' where
  Y := Y
  c := F.compPass P sort R.ι
  cu := (R.compPass_unitary' _).1
  cu' := (R.compPass_unitary' _).2
  passMul := R.compPass_mul' _
  pass := pass

end Resolution

end SymPlGH.Evaluation.Odd.Fine
