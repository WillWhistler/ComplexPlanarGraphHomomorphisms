module

public import SymPlGH.Paper.QuadraticTypeEvaluation
public import SymPlGH.Paper.QuadraticPhaseClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyPairingPhase
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductExistence

/-!
# The Gauss sum is computable (Lemma 11.4)

A weighted Hadamard matrix `W'` in the two-sorted form: a presentation `P` over an exact number
field, with the square matrix `P.block` and the finite lists of weights `P.leftFields` (on the
rows) and `P.rightFields` (on the columns), and a residue palette `R` giving the degree class of
each weight. An instance is a residue input (a plane bipartite graph with, at each vertex, a list
of weights of its side whose degree classes add up to the degree), and its value is
`residueValue R`.

`W'` is of quadratic type on the finite abelian group `Γ` when its matrix is the character table
of `Γ` (rows `row : Fin q ≃ Γ`, columns `col : Fin q ≃ (Γ →* ℂˣ)`, entry `χ(α)` at `(α, χ)`) and
every weight is of the form (Q): zero, or a nonzero number times a quadratic phase on one coset
of a subgroup and zero outside it (`IsQuadraticMark`), on `Γ` for the rows and on the group of
characters for the columns.

Lemma 11.4: the value of an instance of such a `W'` whose weights take their values in a number
field is computable in polynomial time (`residueValue_polytime_of_quadraticType`). The proof
reads the columns on `Γ` through an isomorphism of `Γ` with its group of characters, so that the
matrix is a bicharacter of `Γ × Γ`, and applies `exists_residueProgram_of_easyMarks`. The
statement is proved for every finite abelian group, of odd order or not
(`residueValue_polytime_of_quadraticType_odd` is the printed form).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.QuadraticTypeEvaluation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.QuadraticPhase
open scoped Classical BigOperators

private def additiveChart (H : Type) : H ≃ Additive H :=
  ⟨Additive.ofMul, Additive.toMul, fun _ => rfl, fun _ => rfl⟩

variable {q : ℕ} {P : Presentation q q}

set_option backward.isDefEq.respectTransparency false in
/-- **The value of a weighted Hadamard matrix of quadratic type is computable in polynomial
time.** Let the matrix of `W' = (P, R)` be the character table of a finite abelian group `Γ` and
let every weight be of the form (Q), on `Γ` on the rows and on the group of characters on the
columns. Then a polynomial-time program computes the value of every instance of `W'`. -/
theorem exists_residueProgram_of_quadraticType (R : ResiduePalette P) {Γ : Type} [CommGroup Γ]
    [Fintype Γ] (row : Fin q ≃ Γ) (col : Fin q ≃ (Γ →* ℂˣ))
    (entry : ∀ a b, P.field.complexEmbedding (P.block a b) = (col b (row a) : ℂ))
    (left : ∀ k, IsQuadraticMark (fun α : Additive Γ =>
      P.field.complexEmbedding (P.leftFields.get k (row.symm α.toMul))))
    (right : ∀ k, IsQuadraticMark (fun χ : Additive (Γ →* ℂˣ) =>
      P.field.complexEmbedding (P.rightFields.get k (col.symm χ.toMul)))) :
    ∃ program : Program (ResidueInput R) P.field.K (residueInputBits R)
        (valueBitEncoding P.field.toValueCodecPresentation),
      ∀ x, program.run x = residueValue R x := by
  let Dual := Γ →* ℂˣ
  let : Fintype (Additive Γ) := Fintype.ofEquiv Γ (additiveChart Γ)
  let E := P.field.complexEmbedding
  let L := row.trans (additiveChart Γ)
  obtain ⟨dual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Γ ℂ
  let changeShore : Additive Γ ≃+ Additive Dual :=
    ⟨(additiveChart Γ).symm.trans (dual.symm.toEquiv.trans (additiveChart Dual)), dual.symm.map_mul⟩
  let rightToOriginal : Fin q ≃ Fin q :=
    L.trans (changeShore.toEquiv.trans ((additiveChart Dual).symm.trans col.symm))
  have rightRead (a : Additive Γ) :
      rightToOriginal (L.symm a) = col.symm (changeShore a).toMul := by
    simp only [rightToOriginal, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have cardPos : 0 < Fintype.card Γ := Fintype.card_pos
  have annihilator (a : Additive Γ) : (3 * Fintype.card Γ) • a = 0 := by
    change a.toMul ^ (3 * Fintype.card Γ) = 1
    rw [Nat.mul_comm, pow_mul, pow_card_eq_one, one_pow]
  obtain ⟨C, modulus⟩ :=
    FixedAffineProductPresentation.exists_of_annihilator (3 * Fintype.card Γ) (by omega) annihilator
  have wide : 1 < C.commonModulus := by rw [modulus]; omega
  have unitNorm (χ : Dual) (α : Γ) : ‖(χ α : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card Γ)
    · rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    · omega
  have edgeLive (a b : Fin q) : P.block a b ≠ 0 := by
    intro absent
    have h := unitNorm (col b) (row a)
    rw [← entry, absent, map_zero, norm_zero] at h
    exact zero_ne_one h
  let pair (a b : Additive Γ) := ((changeShore b).toMul a.toMul : ℂ)
  have pairRead (a b : Additive Γ) :
      E (P.block (L.symm a) (rightToOriginal (L.symm b))) = pair a b := by
    rw [entry, rightRead, col.apply_symm_apply]
    have back : row (L.symm a) = a.toMul := by simp [L, additiveChart]
    rw [back]
  have edgePhase : GroupCopyEasyMark
      (fun p : Additive Γ × Additive Γ => E (P.block (L.symm p.1) (rightToOriginal (L.symm p.2)))) := by
    simp only [pairRead]
    apply groupCopyEasyMark_of_pairing
    · intro a b x
      exact congrArg Units.val (map_mul (changeShore x).toMul a.toMul b.toMul)
    · intro a b x
      have equal := congrArg (fun z : Additive Dual => (z.toMul a.toMul : ℂ))
        (map_add changeShore b x)
      exact equal
    · intro a b
      exact unitNorm _ _
  have leftPhase (k : Fin P.leftFields.length) :
      GroupCopyEasyMark (fun a : Additive Γ => E (P.leftFields.get k (L.symm a))) :=
    (isQuadraticMark_iff _).mp (left k)
  have rightPhase (k : Fin P.rightFields.length) :
      GroupCopyEasyMark (fun a : Additive Γ => E (P.rightFields.get k (rightToOriginal (L.symm a)))) := by
    let mark : Additive Dual → ℂ := fun χ => E (P.rightFields.get k (col.symm χ.toMul))
    have hm : GroupCopyEasyMark mark := (isQuadraticMark_iff _).mp (right k)
    have pulled := groupCopyEasyMark_compAddHom hm changeShore.toAddMonoidHom
    have same : (fun a : Additive Γ => E (P.rightFields.get k (rightToOriginal (L.symm a)))) =
        fun b => mark (changeShore.toAddMonoidHom b) := by
      funext a
      rw [rightRead]
      rfl
    rw [same]
    exact pulled
  exact exists_residueProgram_of_easyMarks C R wide L rightToOriginal edgeLive edgePhase leftPhase
    rightPhase

/-- **Lemma 11.4 (the Gauss sum is computable).** Let `W'` be a weighted Hadamard matrix of
quadratic type on a group `Γ` of odd order whose weights take their values in a number field.
Then the value of an instance of `W'` on a planar graph is computable in polynomial time. -/
theorem residueValue_polytime_of_quadraticType_odd_core (R : ResiduePalette P) {Γ : Type}
    [CommGroup Γ] [Fintype Γ] (_oddOrder : Odd (Fintype.card Γ)) (row : Fin q ≃ Γ)
    (col : Fin q ≃ (Γ →* ℂˣ))
    (entry : ∀ a b, P.field.complexEmbedding (P.block a b) = (col b (row a) : ℂ))
    (left : ∀ k, IsQuadraticMark (fun α : Additive Γ =>
      P.field.complexEmbedding (P.leftFields.get k (row.symm α.toMul))))
    (right : ∀ k, IsQuadraticMark (fun χ : Additive (Γ →* ℂˣ) =>
      P.field.complexEmbedding (P.rightFields.get k (col.symm χ.toMul)))) :
    PolytimeComputable (residueInputBits R) (valueBitEncoding P.field.toValueCodecPresentation)
      (residueValue R) := by
  obtain ⟨program, exact⟩ := exists_residueProgram_of_quadraticType R row col entry left right
  have same : program.run = residueValue R := funext exact
  exact same ▸ program.polytime

end SymPlGH.TwoSorted.QuadraticTypeEvaluation
