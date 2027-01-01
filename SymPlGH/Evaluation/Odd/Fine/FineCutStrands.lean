module

public import SymPlGH.Evaluation.Odd.Fine.FineBankComponent
public import SymPlGH.Evaluation.Odd.Fine.HostTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two opened fine strands at a component with the passage `τ` (Lemma 15.16)

Lemma 15.16 (the passage `τ` of `D_L` through `D_R`, with inverse `R_0`; for a family of probes, the opened
positions of `D_i` are covariant under every `F(c_(ij))`).

At a component of the fine opening, the opened strands `D_R` (sort `true`) and `D_L` (sort `false`) are
strand components (`FineCodeData.fineStrandComponent`: the opened bank of the fine palette carries the
actual class). The opened exchange of `D_L` through `D_R`
(`FineCodeData.openedExch false true`, the opening of the physical exchange `τ` between the tensor
comparisons) is unitary; the opened exchange in the other order is its adjoint
(`FineCodeData.openedExch_back`, from `FineCodeData.back`). The opened readers of each strand are natural
for both opened exchanges (`FineCodeData.proj_nat`), so `τ` keeps the positions: together they are a
`CutStrands` (`FineCodeData.cutStrands`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair
open SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Conjugation of an intertwining relation by an isomorphism given with its inverse. -/
theorem comm_of_inverse_comm {X Y : C} (τ : X ⟶ Y) (τ' : Y ⟶ X) (h₁ : τ' ≫ τ = 𝟙 Y)
    (h₂ : τ ≫ τ' = 𝟙 X) {a : X ⟶ X} {b : Y ⟶ Y} (h : b ≫ τ' = τ' ≫ a) : a ≫ τ = τ ≫ b := by
  calc a ≫ τ = (τ ≫ τ') ≫ a ≫ τ := by rw [h₂, Category.id_comp]
    _ = τ ≫ (τ' ≫ a) ≫ τ := by simp only [Category.assoc]
    _ = τ ≫ (b ≫ τ') ≫ τ := by rw [h]
    _ = τ ≫ b ≫ (τ' ≫ τ) := by simp only [Category.assoc]
    _ = τ ≫ b := by rw [h₁, Category.comp_id]

/-- A map exchanging two factors keeps a tensor of endomorphisms when it keeps each factor. -/
theorem tensorHom_comm_of_whisker {A B : C} (τ : A ⊗ B ⟶ B ⊗ A) (f : A ⟶ A) (g : B ⟶ B)
    (hg : (A ◁ g) ≫ τ = τ ≫ (g ▷ A)) (hf : (f ▷ B) ≫ τ = τ ≫ (B ◁ f)) :
    (f ⊗ₘ g) ≫ τ = τ ≫ (g ⊗ₘ f) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    ← MonoidalCategory.tensorHom_def']

end Generic

namespace FineCodeData

variable (d : FineCodeData X CR CL)
variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The opened exchange of `D_R` through `D_L` is the adjoint of that of `D_L` through `D_R`**
(Lemma 15.16: `τ^* = R_0`). -/
theorem openedExch_back :
    d.openedExch R hV hp pass true false =
      (d.codeDagger R hV hp pass).adjoint (d.openedExch R hV hp pass false true) := by
  have e : d.exch true false = (d.exch false true)ᴴ := d.back
  have hK : BimCat.mat (carrierHom R hV hp (d.exch_hom true false) (d.pass_strands R hV hp pass true false)
      (d.pass_strands R hV hp pass false true)) =
      (BimCat.mat (carrierHom R hV hp (d.exch_hom false true) (d.pass_strands R hV hp pass false true)
        (d.pass_strands R hV hp pass true false)))ᴴ := by
    rw [mat_carrierHom, mat_carrierHom]
    change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ d.exch true false) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ d.exch false true)ᴴ
    rw [conjTranspose_kronecker, conjTranspose_one, e]
  have h₁ : BimCat.mat (carrierTensorIso R (d.strandCarrier false) (d.strandCarrier true) hV hp (pass false)
      (pass true) (d.pass_strands R hV hp pass false true)).inv =
      (BimCat.mat (carrierTensorIso R (d.strandCarrier false) (d.strandCarrier true) hV hp (pass false)
        (pass true) (d.pass_strands R hV hp pass false true)).hom)ᴴ := rfl
  have h₂ : BimCat.mat (carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
      (pass false) (d.pass_strands R hV hp pass true false)).inv =
      (BimCat.mat (carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
        (pass false) (d.pass_strands R hV hp pass true false)).hom)ᴴ := rfl
  apply BimCat.mat_injective
  change BimCat.mat ((carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true)
      (pass false) (d.pass_strands R hV hp pass true false)).hom ≫
    carrierHom R hV hp (d.exch_hom true false) (d.pass_strands R hV hp pass true false)
      (d.pass_strands R hV hp pass false true) ≫
    (carrierTensorIso R (d.strandCarrier false) (d.strandCarrier true) hV hp (pass false) (pass true)
      (d.pass_strands R hV hp pass false true)).inv) =
    (BimCat.mat ((carrierTensorIso R (d.strandCarrier false) (d.strandCarrier true) hV hp (pass false)
      (pass true) (d.pass_strands R hV hp pass false true)).hom ≫
    carrierHom R hV hp (d.exch_hom false true) (d.pass_strands R hV hp pass false true)
      (d.pass_strands R hV hp pass true false) ≫
    (carrierTensorIso R (d.strandCarrier true) (d.strandCarrier false) hV hp (pass true) (pass false)
      (d.pass_strands R hV hp pass true false)).inv))ᴴ
  rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_comp, hK, h₁, h₂]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The two opened fine strands at a component with the passage `τ`** (Lemma 15.16):
the strand components of `D_R` and `D_L` and the opened exchange of `D_L` through `D_R`. -/
def cutStrands (vacR : Fin (d.codeFamily.slotCount sort true))
    (vacL : Fin (d.codeFamily.slotCount sort false))
    (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
    (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    CutStrands (d.fineRead R hV hp pass hk) where
  KR := d.fineStrandComponent R hV hp pass hk full true vacR hzR hmin
  KL := d.fineStrandComponent R hV hp pass hk full false vacL hzL hmin
  τ := d.openedExch R hV hp pass false true
  τ_unitary := (d.openedExch_unitary R hV hp pass false true).1
  τ_cov g' h' := by
    let g : Fin (d.codeFamily.slotCount sort true) := g'
    let h : Fin (d.codeFamily.slotCount sort false) := h'
    have hR := d.proj_nat R hV hp pass full true false g
    have hL := d.proj_nat R hV hp pass full false true h
    unfold DetectorPassage.Natural at hR hL
    change (d.strandLine R hV hp pass false ◁ d.codeProj R hV hp pass true g) ≫
        d.openedExch R hV hp pass false true =
      d.openedExch R hV hp pass false true ≫ (d.codeProj R hV hp pass true g ▷ d.strandLine R hV hp pass false)
      at hR
    change (d.strandLine R hV hp pass true ◁ d.codeProj R hV hp pass false h) ≫
        d.openedExch R hV hp pass true false =
      d.openedExch R hV hp pass true false ≫ (d.codeProj R hV hp pass false h ▷ d.strandLine R hV hp pass true)
      at hL
    rw [d.openedExch_back R hV hp pass] at hL
    have hu := d.openedExch_unitary R hV hp pass false true
    exact tensorHom_comm_of_whisker _ _ _ hR (comm_of_inverse_comm _ _ hu.1 hu.2 hL)

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
