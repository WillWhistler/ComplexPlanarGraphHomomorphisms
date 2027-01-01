module

public import SymPlGH.Evaluation.Structural.PointFlip

/-!
# The laws of the self-passage of the code of the atoms

See Section 17. On the structural
alphabet with `P_K`, the cabled four-cycle is a passage (`atomPassage`) as soon as `P_K` is natural
for it (Lemma 17.6, from the transport of ranges). Its self-passage on the code is involutive
(Lemma 17.6, cabled), the vacuum passes it by both point flips (Lemma 17.6, cabled), and the strand is
transparent. With the diagonal lemma of Lemma 17.6 (`c Δ_K = Δ_K`), also `μ_K c = μ_K`.
`atomSelfLaws` gives `CodeSelfLaws`, hence `CodeOpeningInput` (`atomOpeningInput`).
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

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- A code with atoms has a nonzero number of colours. -/
theorem atoms_neZero (C' : CodeAtoms (Fin n)) : NeZero n := ⟨fun h => by
  have := codeCard_ne_zero C'
  subst h; simp at this⟩

/-- The finite type of the two closed compressions of `P_K` by the strand crossings, the input of
the transport of ranges in Lemma 17.6. -/
structure CodeTransportRays : Prop where
  left : FinitePowerRays (closeOuter (pairCross D (codePK C) *
    (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (pairCross D (codePK C))ᴴ))
  right : FinitePowerRays (closeOuter (mirrorReading (strandCross D (codePK C)) *
    (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (mirrorReading (strandCross D (codePK C)))ᴴ))

/-- **The cabled four-cycle on the code alphabet of the atoms.** -/
def atomPassage
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C) : Passage (codeAlphabet D (codePK C)) :=
  haveI := atoms_neZero C
  codePassage D (codePK C) braidRight braidLeft
    (code_passageNatural D (codePK C) (codePK_proj C) (codePK_cup C) rays.right)
    (code_naturalLeft D (codePK C) (codePK_proj C) (codePK_cup C) rays.left)

/-- The vacuum basis point is the vacuum vector. -/
theorem basisPoint_apply (p : Fin n × Fin n) (u : Unit) :
    basisPoint (codeIso C) C.vac p u = vacVec C p := by
  simp [basisPoint, Matrix.mul_apply, Pi.single_apply, vacVec]

variable
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C)

include braidRight braidLeft rays

/-- The code reader is natural for the crossing. -/
theorem atom_reader_natural :
    NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand :=
  (naturalLeft_iff (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
    (X' := strand) (codeReader C) strand).mpr
    ((atomPassage D C braidRight braidLeft rays).natural_left (codeReader_mem D C) strand)

/-- The code projection on the pair is natural for the strand crossing. -/
theorem atom_strand_natural :
    (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * strandCross D (codePK C) =
      strandCross D (codePK C) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) := by
  have := atoms_neZero C
  exact code_passageNatural D (codePK C) (codePK_proj C) (codePK_cup C) rays.right

/-- `c_(C,C)(e₀ ⊗ P_K) = (P_K ⊗ e₀)` up to the flip of the unit factor. -/
theorem atom_point_flip_left :
    selfCross D (codePK C) * (basisPoint (codeIso C) C.vac ⊗ₖ codePK C) =
      (codePK C ⊗ₖ basisPoint (codeIso C) C.vac) * ofEquiv (Equiv.prodComm Unit (Fin n × Fin n)) := by
  rw [mul_ofEquiv]
  ext p ⟨u, q⟩
  have h := congrFun (selfCross_vac_left_all (atom_reader_natural D C braidRight braidLeft rays)
    (fun b => codePK C b q)) p
  simp only [mulVec, dotProduct, tensorVec] at h
  simp only [Matrix.mul_apply, kroneckerMap_apply, submatrix_apply, id, Equiv.prodComm_apply, Prod.swap,
    basisPoint_apply, Fintype.sum_prod_type]
  rw [← h]
  simp only [Fintype.sum_prod_type]

variable (coef : EndRailCoefficients D C) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)

include coef transpose

/-- The double passage of the strand past the pair is the identity on the code. -/
theorem atom_transparent :
    (pairCross D (codePK C) * strandCross D (codePK C)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C :=
  code_transparent D C coef transpose

/-- `c_(C,C)(P_K ⊗ e₀) = (e₀ ⊗ P_K)` up to the flip of the unit factor. -/
theorem atom_point_flip_right :
    selfCross D (codePK C) * (codePK C ⊗ₖ basisPoint (codeIso C) C.vac) =
      (basisPoint (codeIso C) C.vac ⊗ₖ codePK C) * ofEquiv (Equiv.prodComm (Fin n × Fin n) Unit) := by
  rw [mul_ofEquiv]
  ext p ⟨q, u⟩
  have h := congrFun (selfCross_vac_right_all (atom_reader_natural D C braidRight braidLeft rays)
    (atom_transparent D C braidRight braidLeft rays coef transpose) (fun b => codePK C b q)) p
  simp only [mulVec, dotProduct, tensorVec] at h
  simp only [Matrix.mul_apply, kroneckerMap_apply, submatrix_apply, id, Equiv.prodComm_apply, Prod.swap,
    basisPoint_apply, Fintype.sum_prod_type]
  rw [← h]
  simp only [Fintype.sum_prod_type, mul_comm]

/-- `μ_K c = μ_K` on `K ⊗ K` from the diagonal lemma `c Δ_K = Δ_K` and involutivity. -/
theorem atom_self_mul
    (comul : selfCross D (codePK C) * (basisMul (codeIso C))ᴴ = (basisMul (codeIso C))ᴴ) :
    basisMul (codeIso C) * selfCross D (codePK C) * (codePK C ⊗ₖ codePK C) = basisMul (codeIso C) := by
  have iso : (selfCross D (codePK C))ᴴ * selfCross D (codePK C) = 1 :=
    crossing_isometry (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair pair
  have inv := selfCross_sq_code D (codePK C) (atom_strand_natural D C braidRight braidLeft rays)
    (atom_transparent D C braidRight braidLeft rays coef transpose)
  have adj : basisMul (codeIso C) * (selfCross D (codePK C))ᴴ = basisMul (codeIso C) := by
    have := congrArg conjTranspose comul
    rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
  have supp : basisMul (codeIso C) * (codePK C ⊗ₖ codePK C) = basisMul (codeIso C) := by
    rw [codePK, basisMul, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← Matrix.mul_assoc (codeIso C)ᴴ (codeIso C), codeIso_isometry, Matrix.one_mul]
  calc basisMul (codeIso C) * selfCross D (codePK C) * (codePK C ⊗ₖ codePK C)
      = basisMul (codeIso C) * (selfCross D (codePK C))ᴴ *
          (selfCross D (codePK C) * selfCross D (codePK C) * (codePK C ⊗ₖ codePK C)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (selfCross D (codePK C))ᴴ, iso, Matrix.one_mul]
    _ = _ := by rw [inv, adj, supp]

/-- **The laws of the self-passage of the code of the atoms** (Lemma 17.6), from item 2 at the
end-rail factor, `Dᵗ = D`, the finite type of the transport of ranges and the diagonal lemma. -/
theorem atomSelfLaws
    (comul : selfCross D (codePK C) * (basisMul (codeIso C))ᴴ = (basisMul (codeIso C))ᴴ) :
    CodeSelfLaws D C (atomPassage D C braidRight braidLeft rays) where
  self_involutive := selfCross_sq_code D (codePK C) (atom_strand_natural D C braidRight braidLeft rays)
    (atom_transparent D C braidRight braidLeft rays coef transpose)
  self_mul := atom_self_mul D C braidRight braidLeft rays coef transpose comul
  self_comul := comul
  point_flip_left := atom_point_flip_left D C braidRight braidLeft rays
  point_flip_right := atom_point_flip_right D C braidRight braidLeft rays coef transpose
  transparent := atom_transparent D C braidRight braidLeft rays coef transpose

/-- **The pointed code of the atoms as the input of the first opening.** -/
def atomOpeningInput
    (comul : selfCross D (codePK C) * (basisMul (codeIso C))ᴴ = (basisMul (codeIso C))ᴴ) :
    CodeOpeningInput (atomPassage D C braidRight braidLeft rays) :=
  codeOpeningInput_of D C _ (atomSelfLaws D C braidRight braidLeft rays coef transpose comul)

end SymPlGH.Evaluation.Structural
