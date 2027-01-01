module

public import SymPlGH.Evaluation.Structural.CodeLaws

/-!
# The pointed code of the atoms as an input of the first opening

See Section 17.
On the structural alphabet with `P_K` (`codeAlphabet D (codePK C)`), the projection, product,
unit, vacuum and reader of the code of the atoms are generated maps, and their Frobenius laws hold
(`CodeBasis`). `codeOpeningInput_of` assembles `CodeOpeningInput T` for any passage `T` of the
enlarged alphabet from `CodeSelfLaws T`: the laws of the self-passage of the code and the
transparency of the strand around it (Lemma 17.6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- The basis multiplication of the code isometry is the scaled matrix product on the code. -/
theorem basisMul_eq : basisMul (codeIso C) =
    (Real.sqrt C.d : ℂ) • ((matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) *
      (codePK C ⊗ₖ codePK C)) := by
  have hd := sqrt_d_ne_zero C
  rw [codePK, mul_kronecker_mul, ← Matrix.mul_assoc, matProd_codeIso, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ hd, one_smul, basisMul]

/-- The code projection lies in the span of the code alphabet. -/
theorem codePK_mem : codePK C ∈ (codeAlphabet D (codePK C)).homSpan pair pair :=
  code_mem D (codePK C)

/-- The basis multiplication lies in the span of the code alphabet. -/
theorem basisMul_mem : basisMul (codeIso C) ∈ (codeAlphabet D (codePK C)).homSpan (.tensor pair pair) pair := by
  rw [basisMul_eq]
  exact Submodule.smul_mem _ _ ((codeAlphabet D (codePK C)).comp_mem
    ((codeAlphabet D (codePK C)).tensor_mem (codePK_mem D C) (codePK_mem D C))
    (matProd_mem D (codePK C)))

/-- The basis unit of the code isometry is the scaled coevaluation. -/
theorem basisUnit_eq : basisUnit (codeIso C) = ((Real.sqrt C.d : ℂ))⁻¹ • coevM (Equiv.refl (Fin n)) := by
  have hd := sqrt_d_ne_zero C
  have h := cupVec_eq C
  ext p u
  have hp := congrFun h p
  simp only [cupVec, Pi.smul_apply, smul_eq_mul] at hp
  simp only [basisUnit, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, coevM,
    Equiv.refl_apply]
  simp only [mulVec, dotProduct, mul_one] at hp
  rw [eq_inv_mul_iff_mul_eq₀ hd, ← hp]
  split_ifs with hh <;> simp [hh]

/-- The basis unit lies in the span of the code alphabet. -/
theorem basisUnit_mem : basisUnit (codeIso C) ∈ (codeAlphabet D (codePK C)).homSpan .empty pair := by
  rw [basisUnit_eq]
  exact Submodule.smul_mem _ _ ((codeDuals D (codePK C)).coev_mem ())

/-- The all-ones pair vector is the unit. -/
theorem onesPair_eq : (onesPair : Matrix (Fin n × Fin n) Unit ℂ) =
    (unitMatrix (n := n) ⊗ₖ unitMatrix (n := n)) * ofEquiv (Equiv.uniqueProd Unit Unit).symm := by
  rw [mul_ofEquiv]
  ext p u
  simp [onesPair, unitMatrix, kroneckerMap_apply]

/-- The all-ones pair vector lies in the span of the code alphabet. -/
theorem onesPair_mem : (onesPair : Matrix (Fin n × Fin n) Unit ℂ) ∈
    (codeAlphabet D (codePK C)).homSpan .empty pair := by
  rw [onesPair_eq]
  have u := structural_mem D (codePK C) ((structuralAlphabet D).gen_mem StructuralGen.unit)
  have := (codeAlphabet D (codePK C)).comp_mem
    ((codeAlphabet D (codePK C)).adjoint_mem ((codeAlphabet D (codePK C)).read_mem (.unitL .empty)))
    ((codeAlphabet D (codePK C)).tensor_mem u u)
  simp only [Alphabet.read', ofEquiv_adj] at this
  exact this

/-- The number of colours is nonzero. -/
theorem codeCard_ne_zero (C' : CodeAtoms (Fin n)) : (Fintype.card (Fin n) : ℂ) ≠ 0 := by
  have : 0 < Fintype.card (Fin n) := by
    rw [← C'.dim]; exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨C'.vac⟩) C'.d_pos
  exact_mod_cast this.ne'

/-- The vacuum basis point lies in the span of the code alphabet. -/
theorem basisPoint_mem : basisPoint (codeIso C) C.vac ∈ (codeAlphabet D (codePK C)).homSpan .empty pair := by
  have e : basisPoint (codeIso C) C.vac =
      ((Real.sqrt C.d : ℂ) / Fintype.card (Fin n)) • (codePK C * onesPair (n := n)) := by
    rw [codePK_ones, smul_smul, div_mul_div_comm, mul_comm (Real.sqrt C.d : ℂ),
      div_self (mul_ne_zero (codeCard_ne_zero C) (sqrt_d_ne_zero C)), one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ ((codeAlphabet D (codePK C)).comp_mem (onesPair_mem D C) (codePK_mem D C))

/-- The reader `ρ(vec X ⊗ v) = X v` of the pair on the strand, before restriction to `K`. -/
def readerFull : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ :=
  Matrix.of fun x q => if x = q.1.1 ∧ q.1.2 = q.2 then 1 else 0

/-- The full reader is the right unitor composed with the adjoint copy. -/
theorem readerFull_eq : (readerFull : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ) =
    ofEquiv (Equiv.prodUnique (Fin n) Unit) *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ evM (Equiv.refl (Fin n))) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext x ⟨⟨x₁, y₁⟩, v⟩
  simp only [readerFull, Matrix.of_apply, submatrix_apply, id, Equiv.prodAssoc_apply,
    kroneckerMap_apply, Matrix.one_apply, evM, Equiv.refl_apply, Equiv.prodUnique_symm_apply]
  by_cases h1 : x = x₁ <;> by_cases h2 : y₁ = v <;> simp [h1, h2, eq_comm]

/-- The full reader lies in the span of the code alphabet. -/
theorem readerFull_mem : (readerFull : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ) ∈
    (codeAlphabet D (codePK C)).homSpan (.tensor pair strand) strand := by
  rw [readerFull_eq]
  have := (codeAlphabet D (codePK C)).comp_mem ((codeAlphabet D (codePK C)).comp_mem
    ((codeAlphabet D (codePK C)).read_mem (.assoc strand strand strand))
    ((codeAlphabet D (codePK C)).tensor_mem ((codeAlphabet D (codePK C)).one_mem strand)
      ((codeDuals D (codePK C)).ev_mem ())))
    ((codeAlphabet D (codePK C)).read_mem (.unitR strand))
  simp only [Alphabet.read'] at this
  simp only [Matrix.mul_assoc]
  exact this

/-- The reader restricted to the code. -/
def codeReader : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ :=
  readerFull (n := n) * (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))

/-- The code reader lies in the span of the code alphabet. -/
theorem codeReader_mem : codeReader C ∈ (codeAlphabet D (codePK C)).homSpan (.tensor pair strand) strand :=
  (codeAlphabet D (codePK C)).comp_mem
    ((codeAlphabet D (codePK C)).tensor_mem (codePK_mem D C) ((codeAlphabet D (codePK C)).one_mem strand))
    (readerFull_mem D C)

/-- The code reader absorbs the code projection. -/
theorem codeReader_support : codeReader C * (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = codeReader C := by
  rw [codeReader, Matrix.mul_assoc, ← mul_kronecker_mul, (codePK_proj C).idempotent, Matrix.one_mul]

/-- The code projection fixes the basis unit. -/
theorem basisUnit_support : codePK C * basisUnit (codeIso C) = basisUnit (codeIso C) := by
  rw [codePK, basisUnit, Matrix.mul_assoc, ← Matrix.mul_assoc (codeIso C)ᴴ, codeIso_isometry,
    Matrix.one_mul]

/-- The code projection fixes the vacuum basis point. -/
theorem basisPoint_support : codePK C * basisPoint (codeIso C) C.vac = basisPoint (codeIso C) C.vac := by
  rw [codePK, basisPoint, Matrix.mul_assoc, ← Matrix.mul_assoc (codeIso C)ᴴ, codeIso_isometry,
    Matrix.one_mul]

/-- `P_K` as a generated map of the pair. -/
abbrev codeK : Mat (codeAlphabet D (codePK C)).dim pair pair := codePK C

/-- `μ_K` as a map of words. -/
abbrev codeMulW : Mat (codeAlphabet D (codePK C)).dim (.tensor pair pair) pair := basisMul (codeIso C)

/-- The vacuum `e_0` as a map of words. -/
abbrev codePointW : Mat (codeAlphabet D (codePK C)).dim .empty pair := basisPoint (codeIso C) C.vac

/-- **The laws of the self-passage of the code** (for Lemma 17.6) for a passage of the
enlarged alphabet: involutivity on `K ⊗ K`, commutativity `μ_K c = μ_K`, the diagonal lemma
`c Δ_K = Δ_K`, the vacuum passing by both point flips, and transparency of the strand around
`K`. -/
structure CodeSelfLaws (T : Passage (codeAlphabet D (codePK C))) : Prop where
  self_involutive : T.c pair pair * T.c pair pair * (codeK D C ⊗ₖ codeK D C) = codeK D C ⊗ₖ codeK D C
  self_mul : codeMulW D C * T.c pair pair * (codeK D C ⊗ₖ codeK D C) = codeMulW D C
  self_comul : T.c pair pair * (codeMulW D C)ᴴ = (codeMulW D C)ᴴ
  point_flip_left : T.c pair pair * (codePointW D C ⊗ₖ codeK D C) =
    (codeK D C ⊗ₖ codePointW D C) * ofEquiv (Equiv.prodComm Unit (Index (codeAlphabet D (codePK C)).dim pair))
  point_flip_right : T.c pair pair * (codeK D C ⊗ₖ codePointW D C) =
    (codePointW D C ⊗ₖ codeK D C) * ofEquiv (Equiv.prodComm (Index (codeAlphabet D (codePK C)).dim pair) Unit)
  transparent : T.c pair strand * T.c strand pair *
      ((1 : Mat (codeAlphabet D (codePK C)).dim strand strand) ⊗ₖ codeK D C) =
    (1 : Mat (codeAlphabet D (codePK C)).dim strand strand) ⊗ₖ codeK D C

/-- **The pointed code of the atoms** (Lemma 17.6): `CodeOpeningInput` from the laws
of its self-passage. -/
def codeOpeningInput_of (T : Passage (codeAlphabet D (codePK C))) (laws : CodeSelfLaws D C T) :
    CodeOpeningInput T where
  code := codePK C
  code_mem := codePK_mem D C
  code_idem := (codePK_proj C).idempotent
  code_adjoint := (codePK_proj C).hermitian
  mul := basisMul (codeIso C)
  mul_mem := basisMul_mem D C
  mul_support := basisMul_support (codeIso_isometry C)
  unit := basisUnit (codeIso C)
  unit_mem := basisUnit_mem D C
  unit_support := basisUnit_support C
  mul_assoc := basisMul_assoc (codeIso_isometry C)
  unit_mul := basisMul_unit_left (codeIso_isometry C)
  mul_unit := basisMul_unit_right (codeIso_isometry C)
  mul_comm := basisMul_comm
  special := basisMul_special (codeIso_isometry C)
  frobenius := basisMul_frobenius (codeIso_isometry C)
  self_involutive := laws.self_involutive
  self_mul := laws.self_mul
  self_comul := laws.self_comul
  point := basisPoint (codeIso C) C.vac
  point_mem := basisPoint_mem D C
  point_support := basisPoint_support C
  point_copy := basisPoint_copy (codeIso_isometry C) C.vac
  point_counit := basisPoint_counit (codeIso_isometry C) C.vac
  point_flip_left := laws.point_flip_left
  point_flip_right := laws.point_flip_right
  reader := codeReader C
  reader_mem := codeReader_mem D C
  reader_support := codeReader_support C
  transparent := laws.transparent

end SymPlGH.Evaluation.Structural
