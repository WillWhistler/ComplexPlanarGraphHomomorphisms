module

public import SymPlGH.Evaluation.Odd.Fine.FineCodeLibrary
public import SymPlGH.Evaluation.Odd.Fine.CodeBraid
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Evaluation.Odd.Fine.CarrierTensorIso
public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

/-!
# The exchanges of the fine strands are natural for the codes (Lemma 15.16)

Lemma 15.16, (b), Lemma 15.16, Lemma 13.19.

The half-braid of three fine strands, cabled over the pair of a strand and compressed to its code,
is the half-braid of two strands with a code (`exch_codeBraid`). Read through the inverse passages,
it says that the physical exchange of two strands is a natural map of the tensor carriers of the
fine code family (`exch_hom`). A passing component passes the tensor of two carriers it passes: a
central element passed literally by both passages is passed literally by their succession
(`lit_successive`, `passesCarrier_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker


variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- The strand passage is the restricted successive exchange. -/
theorem strandPass_eq (t s : Bool) :
    d.strandPass t s = restrictProbePassage (d.B s) (successiveCarrierPassage (d.exch t s) (d.exch t s)) := by
  rw [strandPass, mixedProbePassage_eq_carrierPassage, restrictProbePassage_eq_compression,
    restrictBetweenCurrentCharts, Matrix.mul_assoc]

/-- The commutant isometry intertwines the successive exchange blocks with the strand passage
    blocks. -/
theorem strandPass_slide (t s : Bool) (a b : FineProbeLabel S T t) :
    passageBlock (successiveCarrierPassage (d.exch t s) (d.exch t s)) a b * d.B s =
      d.B s * passageBlock (d.strandPass t s) a b := by
  rw [d.strandPass_eq]
  exact restrictProbePassage_block_slide_of_projection _ (d.B s) (d.B_isometry s) (d.strand_transport t s) a b

/-- **The half-braid of two fine strands with a code** (for Lemma 17.27): the half-braid of three
strands, cabled over the pair of the third and compressed to its code. -/
theorem exch_codeBraid (t u s : Bool) :
    ProbeHalfBraid (d.exch t u) (d.strandPass t s) (d.strandPass u s) :=
  ProbeHalfBraid.restrict (ProbeHalfBraid.successiveCarrier (d.braid t u s) (d.braid t u s)) (d.B s)
    (d.B_isometry s) (d.strandPass_slide t s) (d.strandPass_slide u s)

/-- **The exchange of two fine strands is a natural map of carriers** (for Lemma 17.27). -/
theorem exch_hom (t u : Bool) :
    CodeFamily.Carrier.Hom ((d.strandCarrier t).tensor (d.strandCarrier u))
      ((d.strandCarrier u).tensor (d.strandCarrier t)) (d.exch t u) := by
  intro s
  have nat := (probeHalfBraid_iff_cableNatural _ _ _).mp (d.exch_codeBraid t u s)
  unfold MatrixPassNatural at nat
  have adj := congrArg Matrix.conjTranspose nat
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at adj
  have iso := (d.F.exchange t u).iso
  have coiso := (d.F.exchange t u).coiso
  set C := d.exch t u
  have hA : ((d.strandCarrier u).tensor (d.strandCarrier t)).pass s =
      (successiveCablePassage (d.strandPass u s) (d.strandPass t s))ᴴ := by
    change successiveCarrierPassage (d.pass s u) (d.pass s t) = _
    rw [successiveCarrierPassage, pass, pass, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  have hB : ((d.strandCarrier t).tensor (d.strandCarrier u)).pass s =
      (successiveCablePassage (d.strandPass t s) (d.strandPass u s))ᴴ := by
    change successiveCarrierPassage (d.pass s t) (d.pass s u) = _
    rw [successiveCarrierPassage, pass, pass, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
  refine (matrixCarrierNaturality_iff_block _ _ C).mp ?_
  rw [hA, hB]
  set A := (successiveCablePassage (d.strandPass u s) (d.strandPass t s))ᴴ
  set B := (successiveCablePassage (d.strandPass t s) (d.strandPass u s))ᴴ
  have e1 : (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * (Cᴴ ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, coiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have e2 : ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ Cᴴ) * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
  calc A * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C)
      = (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * ((Cᴴ ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * A) *
          ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C) := by
        rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
    _ = (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * (B * ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ Cᴴ)) *
          ((1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ⊗ₖ C) := by
        rw [adj]
    _ = (C ⊗ₖ (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ)) * B := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one]

section Opened

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

include hV hp pass in
/-- The component passes the tensor of two strands. -/
theorem pass_strands (p' p : Bool) :
    PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass ((d.strandCarrier p').tensor (d.strandCarrier p)) sort R.ι) (V * Vᴴ) :=
  passesCarrier_tensor R hV hp _ _ (pass p') (pass p)

/-- **The opened exchange of two fine strands** at a component: the opening of the physical
exchange between the tensor comparisons. -/
def openedExch (p' p : Bool) :
    d.strandLine R hV hp pass p' ⊗ d.strandLine R hV hp pass p ⟶
      d.strandLine R hV hp pass p ⊗ d.strandLine R hV hp pass p' :=
  show (d.strandLine R hV hp pass p' ⊗ d.strandLine R hV hp pass p).bo ⟶
      (d.strandLine R hV hp pass p ⊗ d.strandLine R hV hp pass p').bo from
  (carrierTensorIso R (d.strandCarrier p') (d.strandCarrier p) hV hp (pass p') (pass p)
      (d.pass_strands R hV hp pass p' p)).hom ≫
    carrierHom R hV hp (d.exch_hom p' p) (d.pass_strands R hV hp pass p' p) (d.pass_strands R hV hp pass p p') ≫
    (carrierTensorIso R (d.strandCarrier p) (d.strandCarrier p') hV hp (pass p) (pass p')
      (d.pass_strands R hV hp pass p p')).inv

/-- A map of bimodules between isomorphisms whose inverses are their adjoints, with a unitary matrix in
between, is unitary. -/
theorem unitary_of_conj {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}
    {M M' N N' : BimCat Fr} (e₁ : M ≅ M') (e₂ : N ≅ N') (h : M' ⟶ N')
    (h₁ : BimCat.mat e₁.inv = (BimCat.mat e₁.hom)ᴴ) (h₂ : BimCat.mat e₂.inv = (BimCat.mat e₂.hom)ᴴ)
    (hu : BimCat.mat h * (BimCat.mat h)ᴴ = 1) (hu' : (BimCat.mat h)ᴴ * BimCat.mat h = 1) :
    BimCat.adj (e₁.hom ≫ h ≫ e₂.inv) ≫ (e₁.hom ≫ h ≫ e₂.inv) = 𝟙 _ ∧
      (e₁.hom ≫ h ≫ e₂.inv) ≫ BimCat.adj (e₁.hom ≫ h ≫ e₂.inv) = 𝟙 _ := by
  have i₁ : BimCat.mat e₁.hom * (BimCat.mat e₁.hom)ᴴ = 1 := by
    have := congrArg BimCat.mat e₁.inv_hom_id
    rwa [BimCat.mat_comp, h₁, BimCat.mat_id] at this
  have i₁' : (BimCat.mat e₁.hom)ᴴ * BimCat.mat e₁.hom = 1 := by
    have := congrArg BimCat.mat e₁.hom_inv_id
    rwa [BimCat.mat_comp, h₁, BimCat.mat_id] at this
  have i₂ : BimCat.mat e₂.hom * (BimCat.mat e₂.hom)ᴴ = 1 := by
    have := congrArg BimCat.mat e₂.inv_hom_id
    rwa [BimCat.mat_comp, h₂, BimCat.mat_id] at this
  have i₂' : (BimCat.mat e₂.hom)ᴴ * BimCat.mat e₂.hom = 1 := by
    have := congrArg BimCat.mat e₂.hom_inv_id
    rwa [BimCat.mat_comp, h₂, BimCat.mat_id] at this
  constructor
  · apply BimCat.mat_injective
    simp only [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id, h₂, conjTranspose_mul,
      conjTranspose_conjTranspose]
    calc _ = (BimCat.mat e₂.hom)ᴴ * BimCat.mat h * (BimCat.mat e₁.hom * (BimCat.mat e₁.hom)ᴴ) *
          (BimCat.mat h)ᴴ * BimCat.mat e₂.hom := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [i₁, Matrix.mul_one, Matrix.mul_assoc _ (BimCat.mat h), hu, Matrix.mul_one, i₂']
  · apply BimCat.mat_injective
    simp only [BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_id, h₂, conjTranspose_mul,
      conjTranspose_conjTranspose]
    calc _ = (BimCat.mat e₁.hom)ᴴ * (BimCat.mat h)ᴴ * (BimCat.mat e₂.hom * (BimCat.mat e₂.hom)ᴴ) *
          BimCat.mat h * BimCat.mat e₁.hom := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [i₂, Matrix.mul_one, Matrix.mul_assoc _ (BimCat.mat h)ᴴ, hu', Matrix.mul_one, i₁']

/-- The opened exchanges of the fine strands are unitary. -/
theorem openedExch_unitary (p' p : Bool) :
    (d.codeDagger R hV hp pass).adjoint (d.openedExch R hV hp pass p' p) ≫ d.openedExch R hV hp pass p' p = 𝟙 _ ∧
      d.openedExch R hV hp pass p' p ≫ (d.codeDagger R hV hp pass).adjoint (d.openedExch R hV hp pass p' p) =
        𝟙 _ := by
  have hm := mat_carrierHom R hV hp (d.exch_hom p' p) (d.pass_strands R hV hp pass p' p)
    (d.pass_strands R hV hp pass p p')
  exact unitary_of_conj _ _ _ rfl rfl
    (by
      rw [hm]
      change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ d.exch p' p) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ d.exch p' p)ᴴ =
        (1 : Matrix (Fin r × (FineProbeLabel S T p × FineProbeLabel S T p'))
          (Fin r × (FineProbeLabel S T p × FineProbeLabel S T p')) ℂ)
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
        (d.F.exchange p' p).coiso, one_kronecker_one])
    (by
      rw [hm]
      change ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ d.exch p' p)ᴴ * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ d.exch p' p) =
        (1 : Matrix (Fin r × (FineProbeLabel S T p' × FineProbeLabel S T p))
          (Fin r × (FineProbeLabel S T p' × FineProbeLabel S T p)) ℂ)
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
        (d.F.exchange p' p).iso, one_kronecker_one])

/-- **The opened exchanges of the fine strands at a component.** -/
def codeExchange : d.CodeExchange R hV hp pass where
  ex := d.openedExch R hV hp pass
  unitary p' p := (d.openedExch_unitary R hV hp pass p' p).1
  unitary' p' p := (d.openedExch_unitary R hV hp pass p' p).2

end Opened

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
