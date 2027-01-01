module

public import SymPlGH.Evaluation.Odd.Record.VerLetterFibre
public import SymPlGH.Evaluation.Odd.Selection.PieceFibre
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

/-!
# Letter coordinates from charts of the letter algebras

Lemma 15.17 (the
chart of the algebra of a piece as the operator algebra of its fibre).

The fibre of a letter `[a]` carries the reading of the product of the letter algebra `H_a`
(`VWord.mRead`, the reading of `mul a` through the identification of the fibre of `[a, a]`), of its unit
(`VWord.uRead`) and the parity. A chart of `H_a` (`VWord.LetterChart`) is a unitary from the matrix units
`E_{ij}` of `End(ℂ^{spin a})` to the fibre carrying the matrix product, the identity and the parity
`X ↦ Γ X Γ` (`Γ` the diagonal of the signs of `parity a`) to the readings. Charts of all letters are
letter coordinates (`VWord.letterCoords_of_charts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteMul siteUnit siteParity sgn)
open SymPlGH.Algebra.SuperStar (vecTensor kron_mulVec_vecTensor)
open SymPlGH.Evaluation.Odd.Selection (opVec)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

omit ω in
/-- The signs of the spin basis of a piece. -/
abbrev Γs (a : Fin D.G.pieces) : Matrix (Fin (D.G.spin a)) (Fin (D.G.spin a)) ℂ :=
  diagonal fun i => sgn ℂ (D.G.parity a i.val)

/-- The reading of the product of a letter algebra. -/
def mRead (a : Fin D.G.pieces) : Matrix (Fin (nn ω [a])) (Fin (nn ω [a]) × Fin (nn ω [a])) ℂ :=
  psi ω (ofDiag (.mul a : VDiag D.G [a, a] [a]) : (⟨[a] ++ [a]⟩ : VWord laws D) ⟶ ⟨[a]⟩) * Kmat ω [a] [a]

/-- The reading of the unit of a letter algebra. -/
def uRead (a : Fin D.G.pieces) : Fin (nn ω [a]) → ℂ :=
  fun i => psi ω (ofDiag (.unit a : VDiag D.G [] [a])) i (Fin.cast (nn_nil ω).symm 0)

/-- **A chart of a letter algebra** (Section 15): a unitary from the matrix units of
`End(ℂ^{spin a})` to the fibre of the letter, carrying products, the identity and the parity. -/
structure LetterChart (a : Fin D.G.pieces) where
  c : Matrix (Fin (nn ω [a])) (Fin (D.G.spin a) × Fin (D.G.spin a)) ℂ
  iso : cᴴ * c = 1
  coiso : c * cᴴ = 1
  mul : ∀ X Z : Matrix (Fin (D.G.spin a)) (Fin (D.G.spin a)) ℂ,
    mRead ω a *ᵥ vecTensor (c *ᵥ opVec X) (c *ᵥ opVec Z) = c *ᵥ opVec (X * Z)
  unit : c *ᵥ opVec (1 : Matrix (Fin (D.G.spin a)) (Fin (D.G.spin a)) ℂ) = uRead ω a
  parity : ∀ M : Matrix (Fin (D.G.spin a)) (Fin (D.G.spin a)) ℂ,
    ω.γ (X H [a]) *ᵥ (c *ᵥ opVec M) = c *ᵥ opVec (Γs a * M * Γs a)

omit ω in
/-- The operator vector of a matrix unit is a basis vector. -/
theorem opVec_single {s : ℕ} (i j : Fin s) : opVec (Matrix.single i j (1 : ℂ)) = Pi.single (i, j) 1 := by
  funext ⟨k, l⟩
  simp only [opVec, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : k = i <;> by_cases h2 : l = j
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, Ne.symm h1]

omit ω in
/-- A matrix entry is the entry of the matrix applied to a basis vector. -/
theorem entry_col {m n : Type*} [Fintype n] [DecidableEq n] (P : Matrix m n ℂ) (y : m) (x : n) :
    P y x = (P *ᵥ Pi.single x 1) y := by
  rw [mulVec_single_one]; rfl

omit ω in
/-- The sign is multiplicative. -/
theorem sgn_add (e f : ZMod 2) : sgn ℂ (e + f) = sgn ℂ e * sgn ℂ f := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h e with rfl | rfl <;> rcases h f with rfl | rfl
  · simp [sgn]
  · simp [sgn]
  · simp [sgn]
  · simp [sgn, h11]

omit ω in
/-- The basis vector of a pair is the tensor of the basis vectors. -/
theorem single_prod {m n : Type} [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    (Pi.single (i, j) (1 : ℂ) : m × n → ℂ) = vecTensor (Pi.single i 1) (Pi.single j 1) := by
  funext ⟨k, l⟩
  by_cases h1 : k = i <;> by_cases h2 : l = j <;> simp [vecTensor, h1, h2]

/-- The chart conjugates the involution of a piece to the site sign. -/
theorem chart_parity_matrix {a : Fin D.G.pieces} (ch : LetterChart ω a) :
    ch.cᴴ * ω.γ (X H [a]) * ch.c = siteSign a := by
  ext y ⟨i, j⟩
  rw [entry_col (ch.cᴴ * ω.γ (X H [a]) * ch.c) y (i, j), ← mulVec_mulVec, ← mulVec_mulVec, ← opVec_single,
    ch.parity, mulVec_mulVec, ch.iso, one_mulVec]
  have hΓ : Γs a * Matrix.single i j (1 : ℂ) * Γs a =
      (sgn ℂ (D.G.parity a i.val) * sgn ℂ (D.G.parity a j.val)) • Matrix.single i j 1 := by
    ext p q
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h1 : i = p <;> by_cases h2 : j = q
    · subst h1 h2; simp
    · simp [h2]
    · simp [h1]
    · simp [h1]
  have hop : opVec ((sgn ℂ (D.G.parity a i.val) * sgn ℂ (D.G.parity a j.val)) • Matrix.single i j (1 : ℂ)) =
      (sgn ℂ (D.G.parity a i.val) * sgn ℂ (D.G.parity a j.val)) • opVec (Matrix.single i j (1 : ℂ)) := rfl
  rw [hΓ, hop, opVec_single]
  by_cases h : y = (i, j)
  · subst h; simp [siteSign, siteParity, sgn_add]
  · simp [siteSign, h]

variable {ω}

/-- The letter coordinates of a family of charts. -/
def chartWa (ch : ∀ a, LetterChart ω a) (a : Fin D.G.pieces) :
    Matrix (SiteIdx (sites D) a) (Fin (nn ω [a])) ℂ := (ch a).cᴴ

/-- The fibre of the unit diagram in letter charts is the site unit. -/
theorem chart_unit_phi (ch : ∀ a, LetterChart ω a) (a : Fin D.G.pieces) :
    Phi ω (chartWa ch) (ofDiag (.unit a : VDiag D.G [] [a])) = siteUnit (S := sites D) a := by
  have hs : ∀ i : Fin (nn ω ([] : List (Fin D.G.pieces))), i = Fin.cast (nn_nil ω).symm 0 := fun i =>
    Fin.ext (by have := nn_nil ω (D := D) (H := H); simp; omega)
  ext y v
  rw [entry_col (Phi ω (chartWa ch) (ofDiag (.unit a : VDiag D.G [] [a]))) y v]
  unfold Phi
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h1 : (Wword ω (chartWa ch) [])ᴴ *ᵥ Pi.single v 1 = Pi.single (Fin.cast (nn_nil ω).symm 0) 1 := by
    funext i
    rw [hs i]
    simp [Wword, Wnil, mulVec, dotProduct]
  have h2 : psi ω (ofDiag (.unit a : VDiag D.G [] [a])) *ᵥ Pi.single (Fin.cast (nn_nil ω).symm 0) 1 = uRead ω a := by
    rw [mulVec_single_one]; rfl
  rw [h1, h2, ← (ch a).unit, Wword_single, ← mulVec_mulVec, chartWa,
    Matrix.mulVec_mulVec (M := (ch a).cᴴ) (N := (ch a).c), (ch a).iso, one_mulVec]
  obtain ⟨⟨p, q⟩, u⟩ := y
  simp only [ofEquiv, mulVec, dotProduct, opVec, siteUnit, Matrix.one_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (p, q)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The fibre of the product diagram in letter charts is the site product. -/
theorem chart_mul_phi (ch : ∀ a, LetterChart ω a) (a : Fin D.G.pieces) :
    Phi ω (chartWa ch) (ofDiag (.mul a : VDiag D.G [a, a] [a])) = siteMul (S := sites D) a := by
  show Phi ω (chartWa ch) (U := [a] ++ [a]) (V := [a]) (ofDiag (.mul a : VDiag D.G [a, a] [a])) = _
  ext y ⟨x1, x2⟩
  rw [entry_col (Phi ω (chartWa ch) (U := [a] ++ [a]) (V := [a]) (ofDiag (.mul a : VDiag D.G [a, a] [a])))
    y (x1, x2)]
  unfold Phi
  have hW2 : (Wword ω (chartWa ch) ([a] ++ [a]))ᴴ =
      Kmat ω [a] [a] * ((ch a).c ⊗ₖ (Wword ω (chartWa ch) [a])ᴴ) := by
    show ((chartWa ch a ⊗ₖ Wword ω (chartWa ch) [a]) * (Kmat ω [a] [a])ᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, chartWa,
      conjTranspose_conjTranspose]
  have hE : (Wword ω (chartWa ch) [a])ᴴ *ᵥ Pi.single x2 1 = (ch a).c *ᵥ Pi.single x2.1 1 := by
    rw [Wword_single, conjTranspose_mul, chartWa, conjTranspose_conjTranspose, ← mulVec_mulVec, ofEquiv_adj,
      Equiv.symm_symm]
    congr 1
    funext k
    obtain ⟨k1, u⟩ := x2
    simp only [ofEquiv, mulVec, dotProduct, Pi.single_apply, Matrix.of_apply]
    by_cases h : k = k1 <;> simp [h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hW2, ← mulVec_mulVec, single_prod, kron_mulVec_vecTensor, hE,
    Matrix.mulVec_mulVec (M := psi ω (U := [a] ++ [a]) (V := [a]) (ofDiag (.mul a : VDiag D.G [a, a] [a])))
      (N := Kmat ω [a] [a]),
    show psi ω (U := [a] ++ [a]) (V := [a]) (ofDiag (.mul a : VDiag D.G [a, a] [a])) *
      Kmat ω [a] [a] = mRead ω a from rfl, ← opVec_single, ← opVec_single, (ch a).mul, Wword_single,
    ← mulVec_mulVec, chartWa, Matrix.mulVec_mulVec (M := (ch a).cᴴ) (N := (ch a).c), (ch a).iso, one_mulVec]
  obtain ⟨⟨p, q⟩, u⟩ := y
  obtain ⟨i, j⟩ := x1
  obtain ⟨⟨k, l⟩, v⟩ := x2
  simp only [ofEquiv, mulVec, dotProduct, opVec, siteMul, Matrix.of_apply, Matrix.mul_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single (p, q)]
  · rw [Finset.sum_eq_single j]
    · rcases eq_or_ne i p with rfl | h1 <;> rcases eq_or_ne j k with rfl | h2 <;>
        rcases eq_or_ne l q with rfl | h3 <;> simp_all [eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp only [Equiv.prodUnique_symm_apply, Prod.mk.injEq, and_true]
    simp only [show ((p, q) = b) = False from eq_false fun h => hb h.symm, ↓reduceIte, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

variable {D : VComponent laws}

end VWord

end SymPlGH.Evaluation.Odd.Record
