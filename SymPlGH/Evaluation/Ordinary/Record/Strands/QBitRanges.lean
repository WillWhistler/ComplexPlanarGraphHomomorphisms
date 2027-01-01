module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
/-!
# The coefficients of the bit split of type Q

See Lemmas 17.27 and 17.29.

The bit relations of port laws have fourth roots of unity as signs (`qSign_mem`, `zSign_mem`), so their normalized
solutions take the values `0`, `±1`, `±i` (`ref_mem_signs`). Hence the bit parts of the bit split of the atoms have
their entries in every subring of `ℂ` containing `i` (`qSplitAtoms_Bt_mem`), and its matrix parts have their entries
in a subring containing `i` and the entries of the Kronecker forms of the atoms (`qSplitAtoms_M₀_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix

/-- **The values `0` and the fourth roots of unity.** -/
def SignVal (z : ℂ) : Prop := z = 0 ∨ ∃ e : Fin 4, z = iPow e

/-- Sign values are closed under multiplication by powers of `i`. -/
theorem SignVal.mul {a z : ℂ} (ha : ∃ e : Fin 4, a = iPow e) (hz : SignVal z) : SignVal (a * z) := by
  obtain ⟨e, rfl⟩ := ha
  rcases hz with rfl | ⟨f, rfl⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inr ⟨e + f, (iPow_add e f).symm⟩

/-- Powers of `i` lie in every subring containing `i`. -/
theorem iPow_mem (S : Subring ℂ) (hI : Complex.I ∈ S) (e : Fin 4) : iPow e ∈ S := S.pow_mem hI _

/-- Sign values lie in every subring containing `i`. -/
theorem signVal_mem (S : Subring ℂ) (hI : Complex.I ∈ S) {z : ℂ} (hz : SignVal z) : z ∈ S := by
  rcases hz with rfl | ⟨e, rfl⟩
  · exact S.zero_mem
  · exact iPow_mem S hI e

/-- The inverse of a power of `i` is the power with negated exponent. -/
theorem iPow_inv (e : Fin 4) : (iPow e)⁻¹ = iPow (-e) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← iPow_add, add_neg_cancel, iPow_zero]

/-- **The canonical matrix part has its entries in a subring** containing `i` and the entries of the matrix, when the
bit matrices take the values `0`, `±1`, `±i`. -/
theorem splitM_mem {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
    (S : Subring ℂ) (hI : Complex.I ∈ S) {u v : List (Fin n)} (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) ℂ)
    (hB : ∀ τ b' b, SignVal (B τ b' b)) (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2)
    (X : Matrix (WordIdx dim v) (WordIdx dim u) ℂ) (hX : ∀ a b, X a b ∈ S) (τ : Fin 2) (j i) :
    splitM sp B τOf X τ j i ∈ S := by
  classical
  unfold splitM
  split_ifs
  · unfold bitCoef
    split_ifs with hp
    · have hne := hp.choose_spec
      obtain ⟨e, he⟩ := (hB τ _ _).resolve_left hne
      rw [he, div_eq_mul_inv, iPow_inv]
      exact S.mul_mem (hX _ _) (iPow_mem S hI _)
    · exact S.zero_mem
  · exact S.zero_mem

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {K : KronCoords T.letters J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin T.letters → Bool)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c) [DecidablePred (QIsX ρ)]
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0) (uE : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
  (Ψk : ∀ a : RefAtom (withReaders T.signature), ∀ _ _ : J₀,
      Matrix (WordIdx K.dim ((withReaders T.signature).output a.1))
        (WordIdx K.dim ((withReaders T.signature).input a.1)) ℂ)
  (off : RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2)
  (hX : ∀ a b c, ∀ r ∈ atomRels ρ roleOf uE a, KHolds C sec rS (Ψk a b c) r)
  (hpar : ∀ a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = off a b c)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
