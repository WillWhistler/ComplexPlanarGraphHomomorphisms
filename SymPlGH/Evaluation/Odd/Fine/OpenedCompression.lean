module

public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

/-!
# Compressions of bimodule maps of `K ⊗ Y` to the openings at a component Lemma 13.19

Lemma 13.19 (maps of the opened category are restrictions of actual bimodule maps; opened points: the
positions are the adjoints of the merges),
Lemma 15.16 (a supported actual map is the restriction of an actual map to the ranges of
actual orthogonal projections at its two ends).

For two opened carriers `D₁`, `D₂` at a component `V` of the reference `K`, a matrix
`g : K ⊗ Y₁ → K ⊗ Y₂` is a *bimodule matrix* (`IsBimMat`) when it commutes with the left
multiplications `A ⊗ 1` and the right actions through the passages, `A ∈ K`. Then:

* `cmpHom g : F(Y₁) ⟶ F(Y₂)`, the compression `(Vᴴ ⊗ 1) g (V ⊗ 1)`, is a map of bimodules over the
  corner;
* `cmpHom_comp`, `cmpHom_one`, `adj_cmpHom`: compressions compose, the identity compresses to the
  identity and the adjoint to the adjoint (the range `V Vᴴ ⊗ 1` is central for the left and the right
  actions);
* `isBimMat_opening`, `cmpHom_opening`: the opening `1 ⊗ f` of a natural matrix is a bimodule matrix
  whose compression is `openedHom f`;
* `isBimMat_left`: the left multiplication `z ⊗ 1` by a central element of `K` (a position) is a
  bimodule matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D₁ D₂ D₃ : OpenedCarrierData laws std hV hp)

/-- **A bimodule matrix** `K ⊗ Y₁ → K ⊗ Y₂`: it commutes with the left multiplications and with the
right actions through the passages. -/
def IsBimMat (g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ) : Prop :=
  (∀ A ∈ regularAlg m laws, g * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g) ∧
    ∀ T ∈ regularAlg m laws, g * openedRight m η D₁.c T = openedRight m η D₂.c T * g

variable {D₁ D₂ D₃}

/-- **The left multiplications commute with the right actions** on `K ⊗ Y`. -/
theorem left_comm_openedRight (D : OpenedCarrierData laws std hV hp) {S : Matrix X X ℂ}
    (hS : S ∈ regularAlg m laws) (T : Matrix X X ℂ) :
    (S ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c T =
      openedRight m η D.c T * (S ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
  rw [openedRight_eq_rightActM D.cu D.cu' D.passMul]
  exact kron_comm_rightActM laws hS _ _

/-- A bimodule matrix maps the opening of the source into the opening of the target. -/
theorem IsBimMat.proj {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (hg : IsBimMat D₁ D₂ g) :
    g * D₁.W = D₂.W * D₂.Wᴴ * g * D₁.W := by
  rw [W_proj, ← hg.1 _ hp, Matrix.mul_assoc, proj_W]

/-- The compression of a bimodule matrix commutes with the left corner actions. -/
theorem IsBimMat.cmp_left {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (hg : IsBimMat D₁ D₂ g)
    {A : Matrix X X ℂ} (hA : A ∈ regularAlg m laws) :
    D₂.Wᴴ * g * D₁.W * ((Vᴴ * A * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
      ((Vᴴ * A * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (D₂.Wᴴ * g * D₁.W) := by
  rw [Matrix.mul_assoc, W_left _ hA, ← Matrix.mul_assoc, Matrix.mul_assoc D₂.Wᴴ, hg.1 _ hA,
    ← Matrix.mul_assoc, ← left_Wadj _ hA]
  simp only [Matrix.mul_assoc]

/-- The compression of a bimodule matrix commutes with the right actions. -/
theorem IsBimMat.cmp_right {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (hg : IsBimMat D₁ D₂ g)
    {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    D₂.Wᴴ * g * D₁.W * D₁.rightW T = D₂.rightW T * (D₂.Wᴴ * g * D₁.W) := by
  calc D₂.Wᴴ * g * D₁.W * D₁.rightW T = D₂.Wᴴ * (g * openedRight m η D₁.c T) * D₁.W := by
        rw [Matrix.mul_assoc, W_right]; simp only [Matrix.mul_assoc]
    _ = D₂.Wᴴ * openedRight m η D₂.c T * (D₂.W * D₂.Wᴴ * g * D₁.W) := by
        rw [hg.2 _ hT, ← hg.proj]; simp only [Matrix.mul_assoc]
    _ = _ := by unfold rightW; simp only [Matrix.mul_assoc]

/-- **The compression of a bimodule matrix** to the openings. -/
def cmpHom (g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ) (hg : IsBimMat D₁ D₂ g) : D₁.letter ⟶ D₂.letter :=
  BimCat.ofMat (D₂.Wᴴ * g * D₁.W)
    (fun a => by rw [letter_left, letter_left]; exact hg.cmp_left (Supported.pre a).2)
    (fun b => by rw [letter_right, letter_right]; exact hg.cmp_right (Supported.pre (unop b)).2)

/-- The matrix of the compressed map is the compression of the bimodule matrix. -/
theorem mat_cmpHom (g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ) (hg : IsBimMat D₁ D₂ g) :
    BimCat.mat (cmpHom g hg) = D₂.Wᴴ * g * D₁.W := rfl

/-- The compressed map depends only on the matrix. -/
theorem cmpHom_congr {g g' : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (e : g = g') (hg : IsBimMat D₁ D₂ g)
    (hg' : IsBimMat D₁ D₂ g') : cmpHom g hg = cmpHom g' hg' := by
  subst e; rfl

/-- Bimodule matrices compose. -/
theorem IsBimMat.comp {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} {h : Matrix (X × D₃.Y) (X × D₂.Y) ℂ}
    (hg : IsBimMat D₁ D₂ g) (hh : IsBimMat D₂ D₃ h) : IsBimMat D₁ D₃ (h * g) :=
  ⟨fun A hA => by rw [Matrix.mul_assoc, hg.1 A hA, ← Matrix.mul_assoc, hh.1 A hA, Matrix.mul_assoc],
    fun T hT => by rw [Matrix.mul_assoc, hg.2 T hT, ← Matrix.mul_assoc, hh.2 T hT, Matrix.mul_assoc]⟩

/-- Compressions of bimodule matrices compose. -/
theorem cmpHom_comp {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} {h : Matrix (X × D₃.Y) (X × D₂.Y) ℂ}
    (hg : IsBimMat D₁ D₂ g) (hh : IsBimMat D₂ D₃ h) :
    cmpHom g hg ≫ cmpHom h hh = cmpHom (h * g) (hg.comp hh) := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, mat_cmpHom, mat_cmpHom, mat_cmpHom]
  have p := hg.proj
  calc D₃.Wᴴ * h * D₂.W * (D₂.Wᴴ * g * D₁.W) = D₃.Wᴴ * h * (D₂.W * D₂.Wᴴ * g * D₁.W) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← p]; simp only [Matrix.mul_assoc]

/-- The identity is a bimodule matrix. -/
theorem isBimMat_one (D : OpenedCarrierData laws std hV hp) : IsBimMat D D 1 :=
  ⟨fun A _ => by rw [Matrix.one_mul, Matrix.mul_one], fun T _ => by rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- The compression of the identity is the identity. -/
theorem cmpHom_one (D : OpenedCarrierData laws std hV hp) : cmpHom 1 (isBimMat_one D) = 𝟙 D.letter := by
  apply BimCat.mat_injective
  rw [mat_cmpHom, Matrix.mul_one, W_iso, BimCat.mat_id]
  rfl

/-- Adjoints of bimodule matrices are bimodule matrices. -/
theorem IsBimMat.adjoint {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (hg : IsBimMat D₁ D₂ g) :
    IsBimMat D₂ D₁ gᴴ := by
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · have hA' : Aᴴ ∈ regularAlg m laws := star_mem hA
    have e := congrArg conjTranspose (hg.1 Aᴴ hA')
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_one, conjTranspose_conjTranspose] at e
    exact e.symm
  · have hT' : Tᴴ ∈ regularAlg m laws := star_mem hT
    have e := congrArg conjTranspose (hg.2 Tᴴ hT')
    rw [conjTranspose_mul, conjTranspose_mul, openedRight_conjTranspose laws std hT,
      openedRight_conjTranspose laws std hT, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at e
    exact e.symm

/-- The adjoint of a compressed map is the compression of the adjoint. -/
theorem adj_cmpHom {g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ} (hg : IsBimMat D₁ D₂ g) :
    BimCat.adj (cmpHom g hg) = cmpHom gᴴ hg.adjoint := by
  apply BimCat.mat_injective
  rw [BimCat.mat_adj, mat_cmpHom, mat_cmpHom]
  exact (by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] :
    ((D₂.Wᴴ * g * D₁.W : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ))ᴴ = D₁.Wᴴ * gᴴ * D₂.W)

/-- **The opening of a natural matrix is a bimodule matrix.** -/
theorem isBimMat_opening {f : Matrix D₂.Y D₁.Y ℂ} (hf : PassNatural D₁ D₂ f) :
    IsBimMat D₁ D₂ ((1 : Matrix X X ℂ) ⊗ₖ f) :=
  ⟨fun A _ => by rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one],
    fun T _ => (openedRight_natural hf T).symm⟩

/-- The compression of the opening of a natural map is the opened map. -/
theorem cmpHom_opening {f : Matrix D₂.Y D₁.Y ℂ} (hf : PassNatural D₁ D₂ f) :
    cmpHom _ (isBimMat_opening hf) = openedHom f hf := by
  apply BimCat.mat_injective
  rw [mat_cmpHom, mat_openedHom]
  exact (by rw [W_adj, W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, hV.iso] :
    (D₂.Wᴴ * ((1 : Matrix X X ℂ) ⊗ₖ f) * D₁.W : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ) =
      (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f)

/-- **A central element of the reference acts on the left by a bimodule matrix** (a position). -/
theorem isBimMat_left (D : OpenedCarrierData laws std hV hp) {z : Matrix X X ℂ}
    (hz : z ∈ regularAlg m laws) (hc : ∀ A ∈ regularAlg m laws, z * A = A * z) :
    IsBimMat D D (z ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) := by
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · simp only [← mul_kronecker_mul, Matrix.mul_one, hc A hA]
  · exact left_comm_openedRight D hz T

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine
