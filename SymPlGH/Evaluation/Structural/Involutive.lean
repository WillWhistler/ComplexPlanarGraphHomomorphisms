module

public import SymPlGH.Evaluation.Structural.Transparency

/-!
# The self-passage of the code is involutive

See Section 17. Write the self-passage of the
pair once by cabling its first factor (two strand crossings `c_(V,C)`) and once by cabling its
second factor (two crossings `c_(C,V)`). The square then contains the double passage
`c_(C,V) c_(V,C)` of each strand of the first pair around the second, which is the identity on
`V ⊗ K` by transparency; the naturality of `P_K` for `c_(V,C)` carries the range of `K` through.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

/-- Inverse form of the naturality of the associator. -/
theorem kron_assoc_natural_symm {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (A : Matrix α α' ℂ) (B : Matrix β β' ℂ) (C : Matrix γ γ' ℂ) :
    ((A ⊗ₖ B) ⊗ₖ C) * ofEquiv (Equiv.prodAssoc α' β' γ').symm =
      ofEquiv (Equiv.prodAssoc α β γ).symm * (A ⊗ₖ (B ⊗ₖ C)) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp [kroneckerMap_apply, mul_assoc]

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

local notation "Cr" => crossing (codeAlphabet D PK) (codeCross D PK)
local notation "Iv" => (1 : Matrix (Fin n) (Fin n) ℂ)
local notation "Ic" => (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The self-passage `c_(C,C)` of the pair. -/
abbrev selfCross : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  Cr pair pair

/-- The self-passage of the pair, cabled in its first factor. -/
theorem selfCross_left : selfCross D PK =
    ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * (strandCross D PK ⊗ₖ Iv) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm * (Iv ⊗ₖ strandCross D PK) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) :=
  crossing_tensor_left_eq (codeAlphabet D PK) (codeCross D PK) strand strand pair

/-- The self-passage of the pair, cabled in its second factor. -/
theorem selfCross_right : selfCross D PK =
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm * (Iv ⊗ₖ pairCross D PK) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * (pairCross D PK ⊗ₖ Iv) *
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm := by
  have h : ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) * selfCross D PK *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) =
      (Iv ⊗ₖ pairCross D PK) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) *
        (pairCross D PK ⊗ₖ Iv) :=
    crossing_hexagon_forward (codeAlphabet D PK) (codeCross D PK) pair strand strand
  have inv : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β),
      ofEquiv e.symm * ofEquiv e = 1 := by
    intro α β _ _ _ _ e; rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  have inv' : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β),
      ofEquiv e * ofEquiv e.symm = 1 := by
    intro α β _ _ _ _ e; rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
  calc selfCross D PK
      = ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) * selfCross D PK *
            ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))) *
          ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm := by
        simp only [Matrix.mul_assoc]
        rw [inv', Matrix.mul_one, ← Matrix.mul_assoc, inv, Matrix.one_mul]
    _ = _ := by
        rw [h]
        simp only [Matrix.mul_assoc]

/-- **The self-passage is involutive on the second factor's code** (Lemma 17.6 cabled): the square of
`c_(C,C)` is the identity on `C ⊗ K`, given the naturality of `P_K` for `c_(V,C)` and transparency. -/
theorem selfCross_sq
    (nat : (PK ⊗ₖ Iv) * strandCross D PK = strandCross D PK * (Iv ⊗ₖ PK))
    (transp : pairCross D PK * strandCross D PK * (Iv ⊗ₖ PK) = Iv ⊗ₖ PK) :
    selfCross D PK * selfCross D PK * (Ic ⊗ₖ PK) = Ic ⊗ₖ PK := by
  set S := strandCross D PK
  set P := pairCross D PK
  set oA := ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n))
  set oA' := ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm
  set oB := ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n))
  set oB' := ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm
  set oE := ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))
  set oE' := ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm
  have eE : oE' * oE = 1 := by rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  have eB : oB * oB' = 1 := by rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]
  have eA : oA' * oA = 1 := by rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  have hX : Ic ⊗ₖ PK = (Iv ⊗ₖ Iv) ⊗ₖ PK := by rw [one_kronecker_one]
  have step1 : oA * ((Iv ⊗ₖ Iv) ⊗ₖ PK) = (Iv ⊗ₖ (Iv ⊗ₖ PK)) * oA :=
    (kron_assoc_natural Iv Iv PK).symm
  have step2 : (Iv ⊗ₖ S) * (Iv ⊗ₖ (Iv ⊗ₖ PK)) = (Iv ⊗ₖ (PK ⊗ₖ Iv)) * (Iv ⊗ₖ S) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← nat]
  have step3 : oB' * (Iv ⊗ₖ (PK ⊗ₖ Iv)) = ((Iv ⊗ₖ PK) ⊗ₖ Iv) * oB' :=
    (kron_assoc_natural_symm Iv PK Iv).symm
  have step4 : (P ⊗ₖ Iv) * (S ⊗ₖ Iv) * ((Iv ⊗ₖ PK) ⊗ₖ Iv) = (Iv ⊗ₖ PK) ⊗ₖ Iv := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, transp, Matrix.one_mul, Matrix.one_mul]
  have step5 : oB * ((Iv ⊗ₖ PK) ⊗ₖ Iv) = (Iv ⊗ₖ (PK ⊗ₖ Iv)) * oB :=
    (kron_assoc_natural Iv PK Iv).symm
  have step6 : (Iv ⊗ₖ P) * (Iv ⊗ₖ (PK ⊗ₖ Iv)) * (Iv ⊗ₖ S) = Iv ⊗ₖ (Iv ⊗ₖ PK) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc P, nat, ← Matrix.mul_assoc P,
      transp]
    simp only [Matrix.one_mul]
  have step7 : oA' * (Iv ⊗ₖ (Iv ⊗ₖ PK)) = ((Iv ⊗ₖ Iv) ⊗ₖ PK) * oA' :=
    (kron_assoc_natural_symm Iv Iv PK).symm
  nth_rewrite 1 [selfCross_right]
  rw [selfCross_left, hX]
  calc oA' * (Iv ⊗ₖ P) * oB * (P ⊗ₖ Iv) * oE' * (oE * (S ⊗ₖ Iv) * oB' * (Iv ⊗ₖ S) * oA) *
        ((Iv ⊗ₖ Iv) ⊗ₖ PK)
      = oA' * (Iv ⊗ₖ P) * oB * ((P ⊗ₖ Iv) * (S ⊗ₖ Iv)) * oB' * ((Iv ⊗ₖ S) *
          (oA * ((Iv ⊗ₖ Iv) ⊗ₖ PK))) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc oE' oE, eE, Matrix.one_mul]
    _ = oA' * (Iv ⊗ₖ P) * oB * ((P ⊗ₖ Iv) * (S ⊗ₖ Iv)) * (oB' * (Iv ⊗ₖ (PK ⊗ₖ Iv))) *
          ((Iv ⊗ₖ S) * oA) := by
        rw [step1, ← Matrix.mul_assoc (Iv ⊗ₖ S), step2]
        simp only [Matrix.mul_assoc]
    _ = oA' * (Iv ⊗ₖ P) * (oB * ((P ⊗ₖ Iv) * (S ⊗ₖ Iv) * ((Iv ⊗ₖ PK) ⊗ₖ Iv))) * oB' *
          ((Iv ⊗ₖ S) * oA) := by
        rw [step3]
        simp only [Matrix.mul_assoc]
    _ = oA' * ((Iv ⊗ₖ P) * (Iv ⊗ₖ (PK ⊗ₖ Iv)) * (Iv ⊗ₖ S)) * oA := by
        rw [step4, step5]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc oB oB', eB, Matrix.one_mul]
    _ = ((Iv ⊗ₖ Iv) ⊗ₖ PK) := by
        rw [step6, step7, Matrix.mul_assoc, eA, Matrix.mul_one]

/-- The self-passage is involutive on `K ⊗ K` (Lemma 17.6). -/
theorem selfCross_sq_code
    (nat : (PK ⊗ₖ Iv) * strandCross D PK = strandCross D PK * (Iv ⊗ₖ PK))
    (transp : pairCross D PK * strandCross D PK * (Iv ⊗ₖ PK) = Iv ⊗ₖ PK) :
    selfCross D PK * selfCross D PK * (PK ⊗ₖ PK) = PK ⊗ₖ PK := by
  have split : PK ⊗ₖ PK = (Ic ⊗ₖ PK) * (PK ⊗ₖ Ic) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [split, ← Matrix.mul_assoc, selfCross_sq D PK nat transp]

end SymPlGH.Evaluation.Structural
