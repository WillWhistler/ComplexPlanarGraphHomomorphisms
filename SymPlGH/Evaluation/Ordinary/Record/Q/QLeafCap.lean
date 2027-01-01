module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsC
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedAdjoint

/-!
# The odd leaf through the cap of the odd letter

See Section 17.

Let a map `g` from a word `[x, y]` factor as a map `κ` from `[z, y]` after `E ⊗ 1`, where `E` from the letter `x` to the
letter `z` is a map `Fd` from `[x, a]` to `[z]` after a point `η` of `[a]` beside `x`, between the unitors. If `Fd`
carries the left multiplication of `a` to a twisted left multiplication of `z` and the right multiplication of `a` to
the right multiplication of `z`, the two multiplications agree on `a` at equal labels, and `κ` balances the right
multiplication of its first letter against the left multiplication of its second and the twisted left multiplication
of its first letter against the twisted right multiplication of its second, then `g` sees the left multiplication of
`y` as the twisted right multiplication (`leaf_cap_law`). All identities are of operators on the fibres, so they hold
for every family of vectors in place of the generator.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- A map of letters beside the identity of the rest of a word. -/
abbrev kronRest {x z : Fin n} (E : F.homSpan (.letter (σ x)) (.letter (σ z))) (w : List (Fin n)) :
    F.homSpan (ofList σ (x :: w)) (ofList σ (z :: w)) :=
  ⟨E.1 ⊗ₖ (1 : Mat F.dim (ofList σ w) (ofList σ w)), F.tensor_mem E.2 (F.one_mem _)⟩

/-- The right unitor of a word as a generated map. -/
abbrev unitRMap (X : Word L) : F.homSpan (.tensor X .empty) X :=
  ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩

/-- A point of a word beside the identity of a word on its left. -/
abbrev pointBeside (X : Word L) {Y : Word L} (η : F.homSpan .empty Y) : F.homSpan (.tensor X .empty) (.tensor X Y) :=
  ⟨(1 : Mat F.dim X X) ⊗ₖ η.1, F.tensor_mem (F.one_mem X) η.2⟩

/-- **The endpoint of a map from `[x, a]` to `[z]` at a point of `[a]`**, between the unitors: a map from the letter `x`
to the letter `z`. -/
abbrev endPt {x z a : Fin n} (Fd : F.homSpan (ofList σ [x, a]) (ofList σ [z])) (η : F.homSpan .empty (ofList σ [a])) :
    F.homSpan (.letter (σ x)) (.letter (σ z)) :=
  qcomp (qcomp (qcomp (unitRInv (.letter (σ x))) (pointBeside (.letter (σ x)) η)) Fd) (unitRMap (.letter (σ z)))

/-- The relative Kronecker product with the rest of a word, applied to a vector. -/
theorem kronRest_mulVec {x z : Fin n} (E : F.homSpan (.letter (σ x)) (.letter (σ z))) (w : List (Fin n))
    (a c b : Lab) (v : R.Idx (.letter (σ x)) a b → ℂ) (t : R.Idx (ofList σ w) b c → ℂ) :
    R.map (kronRest σ E w) a c *ᵥ (R.J (.letter (σ x)) (ofList σ w) a c *ᵥ relTensorVec b v t) =
      R.J (.letter (σ z)) (ofList σ w) a c *ᵥ relTensorVec b (R.map E a b *ᵥ v) t := by
  have hn := R.j_natural E ⟨1, F.one_mem (ofList σ w)⟩ a c b v t
  rw [R.map_one, one_mulVec] at hn
  exact hn

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)

/-- **A map of the head letter commutes with the operators further on.** -/
theorem kronRest_shape_succ {x z : Fin n} (E : F.homSpan (.letter (σ x)) (.letter (σ z))) (w : List (Fin n))
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (k : ℕ)
    (a c : Lab) :
    R.map (kronRest σ E w) a c * shapeAt Pp.fibre σ H (x :: w) (k + 1) a c =
      shapeAt Pp.fibre σ H (z :: w) (k + 1) a c * R.map (kronRest σ E w) a c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v t => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  erw [RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ H x w k a c b v t]
  erw [R.kronRest_mulVec σ E w a c b v (shapeAt Pp.fibre σ H w k b c *ᵥ t), R.kronRest_mulVec σ E w a c b v t]
  erw [RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ H z w k a c b (R.map E a b *ᵥ v) t]

/-- **The operator on a word of one letter is the operator on the letter**, through the right unitor. -/
theorem unitR_shape_one (z : Fin n)
    (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ) (a c : Lab) :
    H z a c * R.map (unitRMap (.letter (σ z))) a c =
      R.map (unitRMap (.letter (σ z))) a c * shapeAt Pp.fibre σ H [z] 0 a c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v p => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  erw [RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H z [] a c b v p]
  by_cases hb : b = c
  · subst hb
    rw [R.unit_vec_eq b p]
    simp only [RegularFermionFibre.relTensorVec_smul_right, mulVec_smul]
    erw [R.J_unitR (.letter (σ z)) a b v, R.J_unitR (.letter (σ z)) a b (H z a b *ᵥ v)]
  · rw [R.unit_vec_zero hb p]
    simp only [RegularFermionFibre.relTensorVec_zero_right, mulVec_zero]

/-- The fibre of the end point is the right unit map of the fibre of the coupon. -/
theorem map_endPt {x z a : Fin n} (Fd : F.homSpan (ofList σ [x, a]) (ofList σ [z]))
    (η : F.homSpan .empty (ofList σ [a])) (p c : Lab) :
    R.map (endPt σ Fd η) p c = R.map (unitRMap (.letter (σ z))) p c * (R.map Fd p c *
      (R.map (pointBeside (.letter (σ x)) η) p c * R.map (unitRInv (.letter (σ x))) p c)) := by
  erw [R.map_comp, R.map_comp, R.map_comp]

end RegularFibre

end SymPlGH.Evaluation.Ordinary
