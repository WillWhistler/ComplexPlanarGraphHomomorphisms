module

public import SymPlGH.Core.Physical.PhysicalRegularOpeningMatrix
public import SymPlGH.Decision.Spaces.Diagram

/-!
# Opening the wires of a word into literal coordinates

See Lemma 13.19: at full width (`n + 2` colours, `n + 2` slots)
the regular summand `O` of the code tensored with one more wire of the code is isometric to one
copy of `O` for each slot (`physicalRegularOpeningMatrix`). Read on the pair
`(regular tuple, extra wire)`, this is the one-wire opening `WordOpening.oneWire`, with domain
projection `O ⊗ 1` and range projection `1 ⊗ O`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace WordOpening

variable {n : ℕ} (R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

/-- Adjoin one wire after the slots of a regular tuple. -/
def extraWire : (Fin (n + 2) → Fin (n + 2)) × Fin (n + 2) ≃ (Fin (n + 3) → Fin (n + 2)) :=
  ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) (Fin (n + 2))).symm).trans
    (Fin.appendEquiv (n + 2) 1)

/-- The one-wire opening: the regular summand with one more wire, opened into one copy of the
regular summand for each slot. -/
def oneWire : Matrix (Fin (n + 2) × (Fin (n + 2) → Fin (n + 2)))
    ((Fin (n + 2) → Fin (n + 2)) × Fin (n + 2)) ℂ :=
  (physicalRegularOpeningMatrix (n := n) R square braid self fix natural).submatrix id
    (extraWire (n := n))

/-- The domain projection of the one-wire opening is the opening projection tensored with the
    identity. -/
theorem oneWire_domain :
    (oneWire R square braid self fix natural)ᴴ * oneWire R square braid self fix natural =
      Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural) ⊗ₖ
        (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) := by
  have h := (physicalRegularOpeningMatrix_projections (n := n) R square braid self fix natural
    (by simp)).1
  unfold oneWire
  rw [Matrix.conjTranspose_submatrix]
  change ((physicalRegularOpeningMatrix (n := n) R square braid self fix natural)ᴴ).submatrix
      (extraWire (n := n)) (Equiv.refl _) *
    (physicalRegularOpeningMatrix (n := n) R square braid self fix natural).submatrix (Equiv.refl _)
      (extraWire (n := n)) = _
  rw [Matrix.submatrix_mul_equiv, h]
  ext ⟨x, c⟩ ⟨y, d⟩
  rw [regularExtendedBaseProjection, Matrix.submatrix_apply, localizeMatrix_apply]
  have left (u : Fin (n + 2) → Fin (n + 2)) (e : Fin (n + 2)) :
      (Fin.append u (uniqueElim e : Fin 1 → Fin (n + 2)) ∘ ⇑(Fin.castSuccEmb (n := n + 2))) = u :=
    funext fun i => Fin.append_left u _ i
  have lastv (u : Fin (n + 2) → Fin (n + 2)) (e : Fin (n + 2)) :
      Fin.append u (uniqueElim e : Fin 1 → Fin (n + 2)) (Fin.last (n + 2)) = e := by
    have e0 : Fin.natAdd (n + 2) (0 : Fin 1) = Fin.last (n + 2) := by ext; simp
    rw [← e0, Fin.append_right]
    rfl
  have off : EqualOffPorts Fin.castSuccEmb (Fin.append x (uniqueElim c : Fin 1 → Fin (n + 2)))
      (Fin.append y (uniqueElim d : Fin 1 → Fin (n + 2))) ↔ c = d := by
    constructor
    · intro h
      have := h (Fin.last _) (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
      rwa [lastv, lastv] at this
    · intro h j hj
      subst h
      induction j using Fin.lastCases with
      | last => rw [lastv, lastv]
      | cast i => exact absurd ⟨i, rfl⟩ hj
  have ex (u : Fin (n + 2) → Fin (n + 2)) (e : Fin (n + 2)) :
      extraWire (n := n) (u, e) = Fin.append u (uniqueElim e : Fin 1 → Fin (n + 2)) := rfl
  simp only [ex, off, Matrix.kronecker_apply, Matrix.one_apply]
  rw [left, left]
  split_ifs <;> simp

/-- The range projection of the one-wire opening is the identity tensored with the opening
    projection. -/
theorem oneWire_range :
    oneWire R square braid self fix natural * (oneWire R square braid self fix natural)ᴴ =
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) ⊗ₖ
        Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural) := by
  have h := (physicalRegularOpeningMatrix_projections (n := n) R square braid self fix natural
    (by simp)).2
  unfold oneWire
  rw [Matrix.conjTranspose_submatrix]
  change (physicalRegularOpeningMatrix (n := n) R square braid self fix natural).submatrix id
      (extraWire (n := n)) *
    ((physicalRegularOpeningMatrix (n := n) R square braid self fix natural)ᴴ).submatrix
      (extraWire (n := n)) id = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h]
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [Matrix.one_apply]

section Words

open SymPlGH.Decision.Spaces

local notation "H" => (Fin (n + 2) → Fin (n + 2))
local notation "I[" w "]" => Word.Index (fun _ : Bool => n + 2) w
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- **The opening of a word**: the regular summand followed by the wires of a word, opened wire by
wire (left to right) into literal coordinates followed by the regular summand. -/
def wordOpen : (w : Word Bool) → Matrix (I[w] × H) (H × I[w]) ℂ
  | .empty => Matrix.of fun a b => O a.2 b.1
  | .letter _ => oneWire R square braid self fix natural
  | .tensor X Z =>
    (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ wordOpen Z).submatrix (Equiv.prodAssoc I[X] I[Z] H) id) *
      ((wordOpen X ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)).submatrix (Equiv.prodAssoc I[X] H I[Z]).symm
        (Equiv.prodAssoc H I[X] I[Z]).symm)

/-- The opening of every word is a partial isometry whose source and range projections are the
    opening projection tensored with the identity. -/
theorem wordOpen_projections : ∀ w : Word Bool,
    (wordOpen R square braid self fix natural w)ᴴ * wordOpen R square braid self fix natural w =
      O ⊗ₖ (1 : Matrix I[w] I[w] ℂ) ∧
    wordOpen R square braid self fix natural w * (wordOpen R square braid self fix natural w)ᴴ =
      (1 : Matrix I[w] I[w] ℂ) ⊗ₖ O
  | .empty => by
    have adjO := physicalDistinctTupleProjection_adjoint (n := n) R square braid self fix natural
    have idemO : O * O = O := congrArg Subtype.val
      (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
    have e1 : Oᴴ * O = O := by rw [adjO, idemO]
    have e2 : O * Oᴴ = O := by rw [adjO, idemO]
    refine ⟨?_, ?_⟩
    · ext ⟨y, u⟩ ⟨y', u'⟩
      have := congrFun (congrFun e1 y) y'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
      simpa [wordOpen, Matrix.mul_apply, Fintype.sum_prod_type] using this
    · ext ⟨u, x⟩ ⟨u', x'⟩
      have := congrFun (congrFun e2 x) x'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
      simpa [wordOpen, Matrix.mul_apply, Fintype.sum_prod_type] using this
  | .letter _ => ⟨oneWire_domain R square braid self fix natural,
      oneWire_range R square braid self fix natural⟩
  | .tensor X Z => by
    simp only [wordOpen]
    obtain ⟨dX, rX⟩ := wordOpen_projections X
    obtain ⟨dZ, rZ⟩ := wordOpen_projections Z
    set UX := wordOpen R square braid self fix natural X
    set UZ := wordOpen R square braid self fix natural Z
    have idemO : O * O = O := congrArg Subtype.val
      (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
    have midX : UXᴴ * ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ O) * UX = O ⊗ₖ (1 : Matrix I[X] I[X] ℂ) := by
      rw [← rX, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc UXᴴ, dX,
        ← Matrix.mul_kronecker_mul, idemO, Matrix.mul_one]
    have midZ : UZ * (O ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)) * UZᴴ = (1 : Matrix I[Z] I[Z] ℂ) ⊗ₖ O := by
      rw [← dZ, ← Matrix.mul_assoc UZ UZᴴ UZ, rZ, Matrix.mul_assoc, rZ, ← Matrix.mul_kronecker_mul,
        idemO, Matrix.mul_one]
    have shiftL : (1 : Matrix I[X] I[X] ℂ) ⊗ₖ (O ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)) =
        (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ O) ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)).submatrix
          (Equiv.prodAssoc I[X] H I[Z]).symm (Equiv.prodAssoc I[X] H I[Z]).symm := by
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp [mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_submatrix, Matrix.mul_assoc,
        ← Matrix.mul_assoc (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ UZ)ᴴ.submatrix id _),
        Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
        Matrix.conjTranspose_kronecker (1 : Matrix I[X] I[X] ℂ) UZ,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, dZ, shiftL,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_assoc, midX, Matrix.one_mul, Matrix.one_mul]
      ext ⟨a, b, c⟩ ⟨a', b', c'⟩
      simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Equiv.prodAssoc_symm_apply,
        Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    · have conj (M : Matrix (I[X] × (H × I[Z])) (I[X] × (H × I[Z])) ℂ) :
          (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ UZ).submatrix (Equiv.prodAssoc I[X] I[Z] H) id) * M *
            (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ UZ)ᴴ.submatrix id (Equiv.prodAssoc I[X] I[Z] H)) =
          (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ UZ) * M * ((1 : Matrix I[X] I[X] ℂ) ⊗ₖ UZ)ᴴ).submatrix
            (Equiv.prodAssoc I[X] I[Z] H) (Equiv.prodAssoc I[X] I[Z] H) := rfl
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix,
        Matrix.mul_assoc, ← Matrix.mul_assoc ((UX ⊗ₖ (1 : Matrix I[Z] I[Z] ℂ)).submatrix _ _),
        Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker UX (1 : Matrix I[Z] I[Z] ℂ),
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, rX, Matrix.one_mul, ← shiftL,
        ← Matrix.mul_assoc, conj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, midZ, Matrix.one_mul,
        Matrix.one_mul]
      ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
      simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Equiv.prodAssoc_apply,
        Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all

end Words

end WordOpening

end SymPlGH.Evaluation.Frames
