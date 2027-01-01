module

public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter
public import SymPlGH.Evaluation.Odd.Chains.CyclicTrace
public import SymPlGH.Evaluation.Odd.Chains.BimSeed

/-!
# The opened seed of a letter (Lemma 15.16)

Lemma 15.16 (the seed `v : K → W` is the opening of the state `U w / |U w|` of
`V`, an isometry of `K`-bimodules: both outer codes pass `w` literally (Section 15), so `w` is
natural for the passages of `K` and its opening is `I_K ⊗ w` (Lemma 13.19)), Lemma 13.19, Lemma 15.17
(the standard form).

* `regularAlg_bijective`, `regular_tau`: the reference as an algebra of left multiplications is its
  own regular representation, `T ↦ T η` is a bijection onto the coordinates, so the trace of its
  special normalization is the matrix trace; `unitValue_eq_trace`: under the standard form the
  unit functional `⟨η, T η⟩` is the matrix trace of `T`.
* `OpenedLetterData.seedVec`: for a unit vector `w` of the letter passed literally by the
  reference, `c (k ⊗ w) = w ⊗ k`, the vector `(Vᴴ η) ⊗ w` of the opening at the component.
  The two actions of the corner agree on it (`seedVec_central`), and it reads the trace of the
  normalization of the corner (`seedVec_trace`); so `x ↦ x (Vᴴ η ⊗ w)` is an isometric map of
  bimodules from the corner to the letter (`OpenedLetterData.seed`, `seed_iso`), the opened seed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

section Regular

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)

include laws in
/-- **The reference is its own regular representation.** -/
theorem regularAlg_bijective :
    Function.Bijective fun a : regularAlg m laws => (a : Matrix X X ℂ) *ᵥ (fun i => η i ()) := by
  have col : ∀ T : Matrix X X ℂ, T * η = Matrix.of fun i _ => (T *ᵥ fun j => η j ()) i := by
    intro T; ext i u; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  constructor
  · intro a b h
    apply Subtype.ext
    have ha := IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) a.2
    have hb := IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) b.2
    have hab : (a : Matrix X X ℂ) * η = (b : Matrix X X ℂ) * η := by
      rw [col, col]
      exact congrArg (fun v => Matrix.of fun i (_ : Unit) => v i) h
    rw [ha, hb, hab]
  · intro v
    refine ⟨⟨frobeniusLeftAction m (Matrix.of fun i _ => v i),
      frobeniusLeftAction_intertwines m _ laws.assoc⟩, ?_⟩
    have e := leftAction_unit laws (Matrix.of fun i (_ : Unit) => v i)
    funext i
    have := congrFun (congrFun e i) ()
    rw [col] at this
    simpa using this

include laws in
/-- **The trace of the normalization of the reference is the matrix trace.** -/
theorem regular_tau (F : RefFrobenius (regularAlg m laws)) (T : regularAlg m laws) :
    F.τ T = (T : Matrix X X ℂ).trace :=
  RefFrobenius.tau_eq_matrix_trace F _ (regularAlg_bijective laws) T

include laws in
/-- **Under the standard form the unit functional is the matrix trace.** -/
theorem unitValue_eq_trace (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) : (ηᴴ * (T * η)) () () = T.trace := by
  rw [std, ← IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT]

end Regular

variable {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

/-- **A vector of the letter passed literally by the reference**: `c (k ⊗ w) = w ⊗ k`. -/
def PassesLiterally (w : Matrix D.Y Unit ℂ) : Prop :=
  ∀ k : Matrix X Unit ℂ, D.c * (k ⊗ₖ w) = w ⊗ₖ k

/-- The opened seed vector `(Vᴴ η) ⊗ w` in the coordinates `Fin r × Y` of the opening. -/
def seedCol (w : Matrix D.Y Unit ℂ) : Matrix (Fin r × D.Y) Unit ℂ :=
  ((Vᴴ * η) ⊗ₖ w).submatrix id (fun _ => ((), ()))

/-- The opened seed vector of the letter. -/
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

/-- **The opened seed** `x ↦ x ((Vᴴ η) ⊗ w)` (Lemma 15.16): a map of bimodules from the corner to the
letter. -/
def seed {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D.letter :=
  seedHom D.letter (D.seedVec w) (seedVec_central hw)

/-- **The opened seed is an isometry.** -/
theorem seed_iso {w : Matrix D.Y Unit ℂ} (hw : D.PassesLiterally w) (hn : (wᴴ * w) () () = 1) :
    D.seed hw ≫ bimMonoidalDagger.adjoint (D.seed hw) = 𝟙 _ :=
  seedHom_iso D.letter (D.seedVec w) (seedVec_central hw) (seedVec_trace hn)

end OpenedLetterData

end SymPlGH.Evaluation.Odd.Fine
