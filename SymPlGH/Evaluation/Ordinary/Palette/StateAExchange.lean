module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXRoute
public import SymPlGH.Evaluation.Ordinary.Palette.StateReadAmbient

/-!
# The crossing of the strand past the strand carries the grade reader

Theorem 17.23, with Lemma 17.7 (the palette passage natural on generators) and
Lemma 17.6 (transparency of the code).

In the palette with field lines on states the crossing of the strand past the strand is the four-cycle of its realized
words (`crossAAGen`). It carries the grade reader of either strand to the other:

* the reader of the first strand, the crossing of the two strands to the right of the code leg, and the passage of the
  code past the strand compose to the crossing followed by the reader of the second strand (`exchL_route`): the
  passage of the lifted family is natural for the reader (`exchL_nat`, by the reverse hexagon), and the passage of
  the code past the strand is the passage of the pair restricted to the code (`codePassK_eq`);
* in the mirror (`exchR_route`, `exchR_nat`, by the forward hexagon) the passage of the strand past the pair is, on the
  code, the adjoint of the passage of the pair past the strand (`passage_transparent`, the transparency of the code).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "Φl" => liftTypedFamily L P.hdiag P.scale P.frt
local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

/-- **The crossing of the strand past the strand** as a generator: the four-cycle of the realized words. -/
def crossAAGen : (statePalette P words).Gen (.tensor αA αA) (.tensor αA αA) :=
  ⟨crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) (letterWordL P (some CompiledLetter.even))
      (letterWordL P (some CompiledLetter.even)),
    code_mem_ext P words (crossing_mem (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
      (fun ℓ ℓ' => structural_mem P.tri (codePK P.atoms) (structuralCross_mem P.tri ℓ ℓ'))
      (letterWordL P (some CompiledLetter.even)) (letterWordL P (some CompiledLetter.even)))⟩

/-- The crossing of the strand past itself is the four-cycle. -/
theorem crossAAGen_val : (crossAAGen P words).1 = fourCycle P.tri := rfl

/-- The atom reader lies in the span of the lift alphabet. -/
theorem readAM_mem_lift :
    readAM P.atoms ∈ (liftAlph L P.hdiag P.frt).homSpan (.letter ()) (.tensor pair (.letter ())) := by
  rw [readAM_eq_codeReader_adjoint]
  exact (liftAlph L P.hdiag P.frt).adjoint_mem (codeReader_mem P.tri P.atoms)

/-- The passage of the pair past the strand is the pair crossing. -/
theorem passage_c_pair_strand : (Φl).passage.c pair strand = pairCrossM P.tri :=
  (pairCrossM_eq_crossing P.tri (codePK P.atoms)).symm

/-- The passage of the strand past itself is the four-cycle. -/
theorem passage_c_strand_strand : (Φl).passage.c strand strand = fourCycle P.tri := rfl

example : (Kl).code = codePK P.atoms := rfl


/-! ## The exchange in host coordinates -/

section Host

/-- A matrix sandwiched between two permutations is the sandwich of the result by the inverse permutations. -/
theorem eq_of_ofEquiv_sandwich {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (e₁ : α ≃ β) (e₂ : γ ≃ δ) (C : Matrix β γ ℂ) (D : Matrix α δ ℂ)
    (h : ofEquiv e₁.symm * C * ofEquiv e₂.symm = D) : C = ofEquiv e₁ * D * ofEquiv e₂ := by
  rw [← h]
  simp only [Matrix.mul_assoc]
  rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl, Matrix.mul_one, ← Matrix.mul_assoc, ofEquiv_trans,
    Equiv.symm_trans_self, ofEquiv_refl, Matrix.one_mul]

/-- Matrices with equal reindexed sandwiches are equal. -/
theorem eq_of_ofEquiv_sandwich' {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (e₁ : α ≃ β) (e₂ : γ ≃ δ) (C : Matrix α δ ℂ) (D : Matrix β γ ℂ)
    (h : ofEquiv e₁ * C * ofEquiv e₂ = D) : C = ofEquiv e₁.symm * D * ofEquiv e₂.symm := by
  rw [← h]
  simp only [Matrix.mul_assoc]
  rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one, ← Matrix.mul_assoc, ofEquiv_trans,
    Equiv.self_trans_symm, ofEquiv_refl, Matrix.one_mul]

variable {n : ℕ}

local notation "I1" => (1 : Matrix (Fin n) (Fin n) ℂ)
local notation "I2" => (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- **The reader of the first strand passed across the second, in host coordinates**: from the naturality of the
passage for the reader, `c_(K A, A) (ρ ⊗ 1) = (1 ⊗ ρ) c_(A, A)`, with the reverse hexagon, the code projections of the
ranges being absorbed. -/
theorem exchL_host (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hPK : PK * PK = PK) (hPKh : PKᴴ = PK)
    (Rd : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hRd : (PK ⊗ₖ I1) * Rd = Rd)
    (Cp : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ) (hCp : Cp * (PK ⊗ₖ I1) = (I1 ⊗ₖ PK) * Cp)
    (R4 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hnat : ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * (Cp ⊗ₖ I1) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm * (I2 ⊗ₖ R4) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * (Rd ⊗ₖ I1) = (I1 ⊗ₖ Rd) * R4)
    (S₁ S₂ S₃ S₄ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (h₁ : S₁ = 1) (h₂ : S₂ = 1) (h₃ : S₃ = 1)
    (h₄ : S₄ = 1) :
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((I1 ⊗ₖ PK) ⊗ₖ I1) *
          (((I1 ⊗ₖ PK) * (Cp * (PK ⊗ₖ I1)) * (PK ⊗ₖ I1)) ⊗ₖ I1) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (PK ⊗ₖ (S₁ * R4 * S₂)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I1) ⊗ₖ I1)) *
        (((PK ⊗ₖ I1) * ((PK ⊗ₖ I1) * Rd) * I1) ⊗ₖ I1) =
      (I1 ⊗ₖ ((PK ⊗ₖ I1) * ((PK ⊗ₖ I1) * Rd) * I1)) * (S₃ * R4 * S₄) := by
  subst h₁ h₂ h₃ h₄
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hRd, hRd, ← hnat]
  set a2 := ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))
  set a2s := ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm
  have hP1 : (PK ⊗ₖ I1) * (PK ⊗ₖ I1) = PK ⊗ₖ I1 := by rw [← mul_kronecker_mul, hPK, Matrix.one_mul]
  have hC : (I1 ⊗ₖ PK) * (Cp * (PK ⊗ₖ I1)) * (PK ⊗ₖ I1) = Cp * (PK ⊗ₖ I1) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP1, hCp, ← Matrix.mul_assoc, ← mul_kronecker_mul, hPK, Matrix.one_mul]
  have hA : (a2 * ((PK ⊗ₖ I1) ⊗ₖ I1))ᴴ = ((PK ⊗ₖ I1) ⊗ₖ I1) * a2s := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, hPKh, conjTranspose_one, ofEquiv_adj]
  have hR : (PK ⊗ₖ R4) = (I2 ⊗ₖ R4) * (PK ⊗ₖ I2) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hRd' : ((PK ⊗ₖ I1) ⊗ₖ I1) * (Rd ⊗ₖ I1) = Rd ⊗ₖ I1 := by
    rw [← mul_kronecker_mul, hRd, Matrix.one_mul]
  have hT : ∀ {k : Type} (T : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      (PK ⊗ₖ I2) * (a2 * T) = a2 * (((PK ⊗ₖ I1) ⊗ₖ I1) * T) := fun T => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.one_kronecker_one (α := ℂ) (m := Fin n) (n := Fin n),
      ← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker PK I1 I1]
  have hL : ∀ {k : Type} (T : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      ((I1 ⊗ₖ PK) ⊗ₖ I1) * (((Cp * (PK ⊗ₖ I1)) ⊗ₖ I1) * T) = (Cp ⊗ₖ I1) * (((PK ⊗ₖ I1) ⊗ₖ I1) * T) := fun T => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, hCp,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, hPK, Matrix.one_mul, ← hCp]
  have hPP : ∀ {k : Type} (T : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      ((PK ⊗ₖ I1) ⊗ₖ I1) * (((PK ⊗ₖ I1) ⊗ₖ I1) * T) = ((PK ⊗ₖ I1) ⊗ₖ I1) * T := fun T => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hP1, Matrix.one_mul]
  have hS : ∀ {k : Type} (T : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((PK ⊗ₖ I1) ⊗ₖ I1) * (a2s * T) = a2s * ((PK ⊗ₖ I2) * T) := fun T => by
    rw [← Matrix.mul_assoc, ofEquiv_assoc_symm_kronecker, Matrix.one_kronecker_one, Matrix.mul_assoc]
  have hPR : ∀ {k : Type} (T : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      (PK ⊗ₖ I2) * ((I2 ⊗ₖ R4) * T) = (I2 ⊗ₖ R4) * ((PK ⊗ₖ I2) * T) := fun T => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [hC, hA, hR]
  simp only [Matrix.mul_assoc]
  rw [hRd', hL, hPP, hS, hPR, hT, hRd', hT, hRd']


/-- **The reader of the second strand passed across the first, in host coordinates**: from the naturality of the
passage for the reader, `c_(A, K A) (1 ⊗ ρ) = (ρ ⊗ 1) c_(A, A)`, with the forward hexagon; on the code the passage of
the strand past the pair is the adjoint of the passage of the pair past the strand (transparency). -/
theorem exchR_host (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hPK : PK * PK = PK) (hPKh : PKᴴ = PK)
    (Rd : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hRd : (PK ⊗ₖ I1) * Rd = Rd)
    (Cp : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ) (hCp : Cp * (PK ⊗ₖ I1) = (I1 ⊗ₖ PK) * Cp)
    (Cs : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ) (hCs : Cs * (I1 ⊗ₖ PK) = Cpᴴ * (I1 ⊗ₖ PK))
    (R4 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hnat : ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm * (I2 ⊗ₖ R4) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * (Cs ⊗ₖ I1) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm * (I1 ⊗ₖ Rd) = (Rd ⊗ₖ I1) * R4)
    (S₁ S₂ S₃ S₄ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (h₁ : S₁ = 1) (h₂ : S₂ = 1) (h₃ : S₃ = 1)
    (h₄ : S₄ = 1) :
    (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I1) ⊗ₖ I1))ᴴ * (PK ⊗ₖ (S₁ * R4 * S₂)) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I1) ⊗ₖ I1)) *
          (((I1 ⊗ₖ PK) * (Cp * (PK ⊗ₖ I1)) * (PK ⊗ₖ I1))ᴴ ⊗ₖ I1) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((I1 ⊗ₖ PK) ⊗ₖ I1))ᴴ *
        (I1 ⊗ₖ ((PK ⊗ₖ I1) * ((PK ⊗ₖ I1) * Rd) * I1)) =
      (((PK ⊗ₖ I1) * ((PK ⊗ₖ I1) * Rd) * I1) ⊗ₖ I1) * (S₃ * R4 * S₄) := by
  subst h₁ h₂ h₃ h₄
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [hRd, hRd, ← hnat]
  set a2 := ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))
  set a2s := ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm
  set a1s := ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm
  have hP1 : (PK ⊗ₖ I1) * (PK ⊗ₖ I1) = PK ⊗ₖ I1 := by rw [← mul_kronecker_mul, hPK, Matrix.one_mul]
  have hP1' : (I1 ⊗ₖ PK) * (I1 ⊗ₖ PK) = I1 ⊗ₖ PK := by rw [← mul_kronecker_mul, hPK, Matrix.one_mul]
  have hC : (I1 ⊗ₖ PK) * (Cp * (PK ⊗ₖ I1)) * (PK ⊗ₖ I1) = Cp * (PK ⊗ₖ I1) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP1, hCp, ← Matrix.mul_assoc, ← mul_kronecker_mul, hPK, Matrix.one_mul]
  have hCpH : (PK ⊗ₖ I1) * Cpᴴ = Cpᴴ * (I1 ⊗ₖ PK) := by
    have h := congrArg Matrix.conjTranspose hCp
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPKh] at h
    exact h
  have hCH : (Cp * (PK ⊗ₖ I1))ᴴ = Cpᴴ * (I1 ⊗ₖ PK) := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPKh, hCpH]
  have hA2 : (a2 * ((PK ⊗ₖ I1) ⊗ₖ I1))ᴴ = ((PK ⊗ₖ I1) ⊗ₖ I1) * a2s := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, hPKh, conjTranspose_one, ofEquiv_adj]
  have hA1 : (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((I1 ⊗ₖ PK) ⊗ₖ I1))ᴴ =
      ((I1 ⊗ₖ PK) ⊗ₖ I1) * a1s := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, hPKh, conjTranspose_one, ofEquiv_adj]
  have hR : (PK ⊗ₖ R4) = (I2 ⊗ₖ R4) * (PK ⊗ₖ I2) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hS : ∀ {k : Type} (T : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((PK ⊗ₖ I1) ⊗ₖ I1) * (a2s * T) = a2s * ((PK ⊗ₖ I2) * T) := fun T => by
    rw [← Matrix.mul_assoc, ofEquiv_assoc_symm_kronecker, Matrix.one_kronecker_one, Matrix.mul_assoc]
  have hPR : ∀ {k : Type} (T : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      (PK ⊗ₖ I2) * ((I2 ⊗ₖ R4) * T) = (I2 ⊗ₖ R4) * ((PK ⊗ₖ I2) * T) := fun T => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hPP2 : ∀ {k : Type} (T : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      (PK ⊗ₖ I2) * ((PK ⊗ₖ I2) * T) = (PK ⊗ₖ I2) * T := fun T => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hPK, Matrix.one_mul]
  have hT : ∀ {k : Type} (T : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      (PK ⊗ₖ I2) * (a2 * T) = a2 * (((PK ⊗ₖ I1) ⊗ₖ I1) * T) := fun T => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.one_kronecker_one (α := ℂ) (m := Fin n) (n := Fin n),
      ← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker PK I1 I1]
  have hPP : ∀ {k : Type} (T : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      ((PK ⊗ₖ I1) ⊗ₖ I1) * (((PK ⊗ₖ I1) ⊗ₖ I1) * T) = ((PK ⊗ₖ I1) ⊗ₖ I1) * T := fun T => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hP1, Matrix.one_mul]
  have hM : ∀ {k : Type} (T : Matrix ((Fin n × (Fin n × Fin n)) × Fin n) k ℂ),
      ((PK ⊗ₖ I1) ⊗ₖ I1) * (((Cpᴴ * (I1 ⊗ₖ PK)) ⊗ₖ I1) * T) = ((Cpᴴ * (I1 ⊗ₖ PK)) ⊗ₖ I1) * T := fun T => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, hCpH, Matrix.mul_assoc, hP1']
  have hN : ∀ {k : Type} (T : Matrix ((Fin n × (Fin n × Fin n)) × Fin n) k ℂ),
      ((Cpᴴ * (I1 ⊗ₖ PK)) ⊗ₖ I1) * (((I1 ⊗ₖ PK) ⊗ₖ I1) * T) = ((Cpᴴ * (I1 ⊗ₖ PK)) ⊗ₖ I1) * T := fun T => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hP1']
  have hQ : ∀ X : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ,
      (X ⊗ₖ I1) * (a1s * (I1 ⊗ₖ Rd)) = ((X * (I1 ⊗ₖ PK)) ⊗ₖ I1) * (a1s * (I1 ⊗ₖ Rd)) := fun X => by
    have e1 : a1s * (I1 ⊗ₖ Rd) = ((I1 ⊗ₖ PK) ⊗ₖ I1) * (a1s * (I1 ⊗ₖ Rd)) := by
      conv_lhs => rw [← hRd]
      rw [← Matrix.mul_assoc, ofEquiv_assoc_symm_kronecker, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    conv_lhs => rw [e1]
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  rw [hC, hCH, hA2, hA1, hR]
  simp only [Matrix.mul_assoc]
  rw [hS, hPR, hPP2, hT, hPP, hM, hN, ← hCs, ← hQ Cs]

end Host

/-- **The reader of the first strand passed across the second**: the reader, the crossing of the two strands to the
right of the code leg, the passage of the code past the strand. -/
def exchLDiag : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor αA (.tensor κ αA)) :=
  .comp (.tensor (.gen (statePaletteGen P words .readA)) (.id αA))
    (.comp (.assoc κ αA αA)
      (.comp (.tensor (.id κ) (.gen (crossAAGen P words)))
        (.comp (.adjoint (.assoc κ αA αA))
          (.comp (.tensor (.gen (passKAG P words)) (.id αA)) (.assoc αA κ αA)))))

/-- The crossing followed by the reader of the second strand. -/
def crossReadRDiag : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor αA (.tensor κ αA)) :=
  .comp (.gen (crossAAGen P words)) (.tensor (.id αA) (.gen (statePaletteGen P words .readA)))

/-- **The naturality of the passage for the reader, by the reverse hexagon**: the crossing of the code leg and the
strand past the strand is the crossing of the strand past the strand followed by the passage of the code. -/
theorem exchL_nat :
    ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order × Fin L.order) (Fin L.order)) *
        (pairCrossM P.tri ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin L.order × Fin L.order) (Fin L.order) (Fin L.order)).symm *
        ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ fourCycle P.tri) *
        ofEquiv (Equiv.prodAssoc (Fin L.order × Fin L.order) (Fin L.order) (Fin L.order)) *
        (readAM P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ readAM P.atoms) * fourCycle P.tri := by
  have hex := (Φl).passage.hexagon_reverse pair strand strand
  have nat := (Φl).passage.natural_left (readAM_mem_lift P) strand
  rw [passage_c_pair_strand, passage_c_strand_strand] at hex
  rw [passage_c_strand_strand, eq_of_ofEquiv_sandwich _ _ _ _ hex] at nat
  simp only [Matrix.mul_assoc] at nat ⊢
  exact nat

/-- The left exchange diagram and the right crossed reading diagram have the same reading. -/
theorem exchL_route :
    (statePalette P words).read' (exchLDiag P words) = (statePalette P words).read' (crossReadRDiag P words) := by
  apply stateExp_injective
  simp only [exchLDiag, crossReadRDiag, stateExp_read'_gen, stateExp_read'_id, stateExp_read'_comp,
    stateExp_read'_tensor, stateExp_read'_adjoint, stateExp_read'_assoc, stateRange_tensor, stateRange_even,
    stateRange_none]
  rw [statePaletteGen_readA_val, passKAG_val, crossAAGen_val]
  exact exchL_host (codePK P.atoms) (codePK_proj P.atoms).idempotent (codePK_proj P.atoms).hermitian (readAM P.atoms)
    (readAM_codePK P) (pairCrossM P.tri) (pairCrossM_codePK P) (fourCycle P.tri) (exchL_nat P) _ _ _ _
    (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- **The reader of the second strand passed across the first**: the reader, the passage back of the code across the
strand, the crossing of the two strands to the right of the code leg. -/
def exchRDiag : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor (.tensor κ αA) αA) :=
  .comp (.tensor (.id αA) (.gen (statePaletteGen P words .readA)))
    (.comp (.adjoint (.assoc αA κ αA))
      (.comp (.tensor (.adjoint (.gen (passKAG P words))) (.id αA))
        (.comp (.assoc κ αA αA)
          (.comp (.tensor (.id κ) (.gen (crossAAGen P words))) (.adjoint (.assoc κ αA αA))))))

/-- The crossing followed by the reader of the first strand. -/
def crossReadLDiag : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor (.tensor κ αA) αA) :=
  .comp (.gen (crossAAGen P words)) (.tensor (.gen (statePaletteGen P words .readA)) (.id αA))

/-- The code projection on the second factor of the strand and the pair. -/
abbrev strandCodeK : Mat (liftAlph L P.hdiag P.frt).dim (.tensor strand pair) (.tensor strand pair) :=
  (1 : Mat (liftAlph L P.hdiag P.frt).dim strand strand) ⊗ₖ (Kl).code

/-- The passage of the strand past the pair, in host coordinates. -/
def strandPairCross :
    Matrix ((Fin L.order × Fin L.order) × Fin L.order) (Fin L.order × (Fin L.order × Fin L.order)) ℂ :=
  (Φl).passage.c strand pair

/-- **On the code the passage of the strand past the pair is the adjoint of the passage of the pair past the
strand** (Lemma 17.6, the transparency of the code). -/
theorem passage_transparent :
    strandPairCross P * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK P.atoms) =
      (pairCrossM P.tri)ᴴ * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK P.atoms) := by
  have ht : (Φl).passage.c pair strand * (Φl).passage.c strand pair * strandCodeK P = strandCodeK P := (Kl).transparent
  have hu := (Φl).passage.unitary_left pair strand
  have key : (Φl).passage.c strand pair * strandCodeK P = ((Φl).passage.c pair strand)ᴴ * strandCodeK P := by
    calc (Φl).passage.c strand pair * strandCodeK P
        = (((Φl).passage.c pair strand)ᴴ * (Φl).passage.c pair strand) * (Φl).passage.c strand pair *
            strandCodeK P := by
          rw [hu, Matrix.one_mul]
      _ = ((Φl).passage.c pair strand)ᴴ *
            ((Φl).passage.c pair strand * (Φl).passage.c strand pair * strandCodeK P) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [ht]
  exact key

/-- **The naturality of the passage for the reader, by the forward hexagon.** -/
theorem exchR_nat :
    ofEquiv (Equiv.prodAssoc (Fin L.order × Fin L.order) (Fin L.order) (Fin L.order)).symm *
        ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ fourCycle P.tri) *
        ofEquiv (Equiv.prodAssoc (Fin L.order × Fin L.order) (Fin L.order) (Fin L.order)) *
        (strandPairCross P ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order × Fin L.order) (Fin L.order)).symm *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ readAM P.atoms) =
      (readAM P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * fourCycle P.tri := by
  have hex := (Φl).passage.hexagon_forward strand pair strand
  have nat := (Φl).passage.natural_right strand (readAM_mem_lift P)
  rw [passage_c_strand_strand] at hex nat
  rw [eq_of_ofEquiv_sandwich' _ _ _ _ hex] at nat
  simp only [Matrix.mul_assoc] at nat ⊢
  exact nat

/-- The right exchange diagram and the left crossed reading diagram have the same reading. -/
theorem exchR_route :
    (statePalette P words).read' (exchRDiag P words) = (statePalette P words).read' (crossReadLDiag P words) := by
  apply stateExp_injective
  simp only [exchRDiag, crossReadLDiag, stateExp_read'_gen, stateExp_read'_id, stateExp_read'_comp,
    stateExp_read'_tensor, stateExp_read'_adjoint, stateExp_read'_assoc, stateRange_tensor, stateRange_even,
    stateRange_none]
  rw [statePaletteGen_readA_val, passKAG_val, crossAAGen_val]
  exact exchR_host (codePK P.atoms) (codePK_proj P.atoms).idempotent (codePK_proj P.atoms).hermitian (readAM P.atoms)
    (readAM_codePK P) (pairCrossM P.tri) (pairCrossM_codePK P) (strandPairCross P) (passage_transparent P)
    (fourCycle P.tri) (exchR_nat P) _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one)

end SymPlGH.Evaluation.Ordinary.Palette
