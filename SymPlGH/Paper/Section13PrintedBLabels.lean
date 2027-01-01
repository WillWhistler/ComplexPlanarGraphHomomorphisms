module

public import SymPlGH.Paper.Section13LabelWireLabels

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorem 13.6 from the equality structure alone

The label wire of Theorem 13.6 has its copying tensor, the adjoint of the copying tensor and its
vector `1` realisable. The adjoint of its cup is then realisable: the costate `1^*` is the partial
trace of the adjoint of the copying tensor over its outer input leg, and the adjoint of the cup is
`1^* cp^*` (`wireCap_mem_bank_of_copyAdj`). So Theorem 13.6 holds with no further hypothesis on the
cup (`labelWire_labels_of_equalityStructure`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "bank" => R.currentCodeMapBank word word 0 0 pair pair
local notation "cupI" => (coordinateCupColumn : Matrix (I × I) Unit ℂ)

omit [Fintype I] in
theorem chart_append_empty_right {a : ℕ} (K : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ) :
    K.submatrix (fun pins => pins ∘ Fin.cast (rfl : a + 0 = a).symm) (Equiv.prodUnique I Unit) =
      orderedProductChart K (emptyPacketChart : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ) := by
  ext x ⟨i, u⟩
  have split : x = Fin.append x (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) := by
    rw [Fin.append_right_nil _ _ rfl]; rfl
  change K (x ∘ Fin.cast rfl) i = orderedProductChart K emptyPacketChart x (i, u)
  conv_rhs => rw [split]
  change _ = (K ⊗ₖ emptyPacketChart) ((Fin.appendEquiv a 0).symm (Fin.appendEquiv a 0 (x, Fin.elim0)))
    (i, u)
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
  simp [emptyPacketChart]

/-- **The adjoint of the cup of a label wire is realisable**, from the adjoint of its copying
tensor: `1^*` is the partial trace of `cp^*` over its outer input leg, and `(cp 1)^* = 1^* cp^*`. -/
theorem wireCap_mem_bank_of_copyAdj (iso : Jᴴ * J = 1)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word site 0 0 pair J) :
    cupIᴴ ∈ R.currentCodeMapBank word Fin.elim0 0 0 pair emptyPacketChart := by
  have sourceChart : (orderedProductChart J J).submatrix (fun pins => pins ∘ Fin.cast (rfl : 2 = 2).symm)
      (Equiv.refl (I × I)) = orderedProductChart J J := by
    ext x i; rfl
  have recast := R.currentCodeMapBank_recastCuts (u' := word)
    (v' := Fin.append site (Fin.elim0 : Fin 0 → Bool)) (p' := 0) (q' := 0)
    (A' := orderedProductChart J J) (B' := orderedProductChart J emptyPacketChart) copyAdj rfl rfl rfl
    (by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
      rw [Fin.append_left]; rfl)
    rfl rfl (Equiv.refl _) (Equiv.prodUnique I Unit) sourceChart (chart_append_empty_right J)
  have trace := R.currentCodeMapBank_traceFirst (probe := site) (u := site)
    (v := (Fin.elim0 : Fin 0 → Bool)) iso recast
  have costate : traceFirstFactor ((copyingTensor I)ᴴ.submatrix (Equiv.prodUnique I Unit)
      (Equiv.refl _)) = (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ))ᴴ := by
    ext u a
    simp only [traceFirstFactor, copyingTensor, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Equiv.prodUnique_apply, Equiv.refl_apply, star_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [costate] at trace
  have h := R.currentCodeMapBank_series (by convert iso) copyAdj trace
  convert h using 1
  rw [← Matrix.conjTranspose_mul]
  congr 1
  ext ⟨x, y⟩ v
  simp only [coordinateCupColumn, copyingTensor, Matrix.mul_apply, Matrix.of_apply, mul_one]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    by_cases hx : x = a
    · subst hx
      have hyx : y ≠ x := fun h => hxy h.symm
      simp [hyx]
    · simp [hx]

/-- **Theorem 13.6, for a label wire closed under conjugation**, from its equality structure: the
label wire `V` is the range of a realisable projection on one leg of the degree class `0`, with the
isometric chart `J` of its basis, its copying tensor, the adjoint of the copying tensor and its
vector `1` realisable, closed under conjugation, with finitely many lines at four legs. Then among
the realisable expectations there is a least one `E`; it equals its transpose; its split model has
multiplicity one and one block size, so that the commutant of its range is commutative with minimal
projections `P_a` of one rank, and its range is the algebra of the matrices commuting with them;
the projection onto the commutant is realisable; and exactly one minimal projection fixes `1`. If
moreover every realisable map of `V` to itself is torsion, then every nonzero entry of every `P_a`
has absolute value `1 / d`, `d` the number of the minimal projections, and every `P_a` has the
support of the one fixing `1`. -/
theorem labelWire_labels_of_equalityStructure (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word site 0 0 pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ X, X ∈ bank → X.map (starRingEnd ℂ) ∈ bank)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    ∃ E, SupportedAnchoredExpectation (I := I) R word 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := I) R word 0 pair A → E * A = E ∧ A * E = E) ∧
      Eᵀ = E ∧
      ∃ D : SplitExpectationModel I E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧ D.commutantChannel ∈ bank ∧
        ∃ a₀ : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0) ∧
          (∀ b : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = b then 1 else 0) →
            b = a₀) ∧
          ((∀ M : Matrix I I ℂ, M ∈ R.currentCodeMapBank site site 0 0 J J →
              SymPlGH.HasTorsionRatios (fun p : I × I => M p.1 p.2)) →
            (∀ a x y, D.codeAtom a x y ≠ 0 → ‖D.codeAtom a x y‖ = 1 / D.blockCount) ∧
            (∀ a x y, D.codeAtom a x y ≠ 0 ↔ D.codeAtom a₀ x y ≠ 0)) :=
  labelWire_labels J iso inhabited wire copy copyAdj ones (wireCap_mem_bank_of_copyAdj J iso copyAdj)
    conjugate finite

end SymPlGH.TwoSorted

