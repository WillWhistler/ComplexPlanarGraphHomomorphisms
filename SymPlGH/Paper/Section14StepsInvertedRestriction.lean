module

public import SymPlGH.Paper.Section14StepsInverted
public import SymPlGH.Paper.Section14StepsClassChannelAt
public import SymPlGH.Paper.Section14StepsFiveWireCrossing

/-!
# An induced passage, inverted: the passages of the algebra of a side through `D_c` (Lemma 14.28)

Let `c` be a passage of `D` through the colour wire of a side, between label wires, and let `ι` be an
isometry of a label wire into the matrices of the colour wire whose range the induced passage `ĉ` carries
into itself (for the algebra of a side this is Lemma 14.24 (a) at the displacement wire with `W = 1`).
The wire `D_c` passes the label wire by the compression `S` of `ĉ` (`dispCompress`), and the label wire
passes `D_c` by the inverse of `S`.

* `compression_inverse`: for maps `T`, `U` with `T U = 1`, `U T = 1` and blocks of `T` commuting with the
  projection `ι ιᴴ`, the compressions `S = (ιᴴ ⊗ 1) T (1 ⊗ ι)` and `P = (1 ⊗ ιᴴ) U (ι ⊗ 1)` are inverse
  to each other, `T (1 ⊗ ι) = (ι ⊗ 1) S` and `U (ι ⊗ 1) = (1 ⊗ ι) P`.
* `lemma_14_28_passage` (**Lemma 14.28**): the inverse of the compression of `ĉ` exists, it is unique, and
  it is the restriction of `T^D` formed with `c⁻¹`; the last assertion of Lemma 14.27 holds for it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsInverted

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsClassChannelAt
open scoped Kronecker

/-- The map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the induced passage on the wire of the matrices. -/
theorem invertedMap_eq_inducedPass {K D : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]
    (c : Matrix (K × D) (D × K) ℂ) : invertedMap c = inducedPass (passageBlock c) := rfl

section Compression

variable {Y Λ G : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ] [Fintype G] [DecidableEq G]

/-- A matrix of `Y` commuting with every block of a passage commutes with the passage. -/
theorem kron_one_mul_of_blocks (Q : Matrix Y Y ℂ) (T : Matrix (Y × Λ) (Λ × Y) ℂ)
    (h : ∀ z x, Q * passageBlock T z x = passageBlock T z x * Q) :
    (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * T = T * ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) := by
  ext ⟨y, z⟩ ⟨x, y'⟩
  have e := congrFun (congrFun (h z x) y) y'
  simp only [Matrix.mul_apply, passageBlock] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm] at *
  simpa only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] using e

/-- **The compressions of two inverse passages are inverse**: if `T U = 1`, `U T = 1` and the blocks of `T`
commute with the projection `ι ιᴴ` onto the range of an isometry `ι`, then `T` carries `1 ⊗ ι` into `ι ⊗ 1`
with the compression `S`, `U` carries `ι ⊗ 1` into `1 ⊗ ι` with the compression `P`, and `S P = 1`,
`P S = 1`. -/
theorem compression_inverse {T : Matrix (Y × Λ) (Λ × Y) ℂ} {U : Matrix (Λ × Y) (Y × Λ) ℂ}
    (hTU : T * U = 1) (hUT : U * T = 1) {ι : Matrix Y G ℂ} (iso : ιᴴ * ι = 1)
    (hcomm : ∀ z x, ι * ιᴴ * passageBlock T z x = passageBlock T z x * (ι * ιᴴ)) :
    T * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) = (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) * dispCompress T ι ∧
      U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
        ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) * (((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ))) ∧
      dispCompress T ι * (((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ))) = 1 ∧
      (((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ))) * dispCompress T ι = 1 := by
  set Q := ι * ιᴴ with hQ
  have one1 : (1 : Matrix Λ Λ ℂ) * 1 = 1 := Matrix.one_mul 1
  have K1 := kron_one_mul_of_blocks Q T hcomm
  have K2 : U * (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) = ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * U := by
    calc U * (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) = U * (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (T * U) := by rw [hTU, Matrix.mul_one]
      _ = U * ((Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * T) * U := by simp only [Matrix.mul_assoc]
      _ = U * T * ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * U := by rw [K1]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * U := by rw [hUT, Matrix.one_mul]
  have QB : Q * ι = ι := by rw [hQ, Matrix.mul_assoc, iso, Matrix.mul_one]
  have BQ : ιᴴ * Q = ιᴴ := by rw [hQ, ← Matrix.mul_assoc, iso, Matrix.one_mul]
  have r1 : (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) = ι ⊗ₖ (1 : Matrix Λ Λ ℂ) := by
    rw [← Matrix.mul_kronecker_mul, QB, one1]
  have r2 : ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) = (1 : Matrix Λ Λ ℂ) ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, QB, one1]
  have r3 : (ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) = ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ) := by
    rw [← Matrix.mul_kronecker_mul, BQ, one1]
  have r4 : ((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) = (1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ := by
    rw [← Matrix.mul_kronecker_mul, BQ, one1]
  have q1 : (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ)) = Q ⊗ₖ (1 : Matrix Λ Λ ℂ) := by
    rw [← Matrix.mul_kronecker_mul, one1]
  have q2 : ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) = (1 : Matrix Λ Λ ℂ) ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, one1]
  have i1 : (ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, one1, Matrix.one_kronecker_one]
  have i2 : ((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, one1, Matrix.one_kronecker_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc T * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) = T * (((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι)) := by
          rw [r2]
      _ = (Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * T * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) := by rw [K1, Matrix.mul_assoc]
      _ = _ := by rw [← q1, dispCompress]; simp only [Matrix.mul_assoc]
  · calc U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) = U * ((Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ))) := by
          rw [r1]
      _ = ((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) := by rw [← Matrix.mul_assoc, K2]
      _ = _ := by rw [← q2]; simp only [Matrix.mul_assoc]
  · calc dispCompress T ι * (((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)))
        = (ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (T * (((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ)) * U) *
            (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) := by rw [dispCompress]; simp only [Matrix.mul_assoc]
      _ = (ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ)) * ((Q ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (T * U)) * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) := by
          rw [q2, ← K1]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTU, Matrix.mul_one, r3, i1]
  · calc (((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * U * (ι ⊗ₖ (1 : Matrix Λ Λ ℂ))) * dispCompress T ι
        = ((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * (U * ((ι ⊗ₖ (1 : Matrix Λ Λ ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ))) * T) *
            ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) := by rw [dispCompress]; simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Λ Λ ℂ) ⊗ₖ ιᴴ) * (((1 : Matrix Λ Λ ℂ) ⊗ₖ Q) * (U * T)) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ ι) := by
          rw [q1, K2]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUT, Matrix.mul_one, r4, i2]

end Compression

variable {K D G : Type} [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype G]
  [DecidableEq G]

/-- The blocks of a passage between label wires are orthogonal projections with sum `1` in every row and
column. -/
theorem blocks_of_isLabelPassage {c : Matrix (K × D) (D × K) ℂ}
    (hc : SymPlGH.Paper.CarriedPassage.IsLabelPassage c) : CheckerboardBlockProjections c :=
  checkerboardBlockProjections_of_copyNatural c hc.iso hc.coiso hc.copyFirst
    (fun J => by
      ext a b
      simpa only [passageBlock, Matrix.sum_apply, Matrix.one_apply] using hc.units.first a J b)

/-- **Lemma 14.28 (an induced passage, inverted), for an isometry of a label wire into the matrices.**
Let `c` be a passage of `D` through the colour wire of a side, between label wires, and let `ι` be an
isometry into the matrices whose range every `ĉ_{J'J}` carries into itself. Then:
the map `e_J ⊗ Z ↦ ∑_{J'} ĉ_{J'J}(Z) ⊗ e_{J'}` is the inverse of `T^D` formed with `c⁻¹ = cᴴ`;
the compression `S` of `ĉ` (the passage of `D_c` through the label wire) is invertible; its inverse,
the passage of the label wire through `D_c`, is the restriction of `T^D`, `T^D (ι ⊗ 1) = (1 ⊗ ι) P`;
and a map `f` from `D` to a wire `X` that commutes with the passages of the colour commutes with the
passages of the label wire through `D_c` and through `X`, when the latter is the restriction of `T^X`. -/
theorem lemma_14_28_passage {c : Matrix (K × D) (D × K) ℂ}
    (hc : SymPlGH.Paper.CarriedPassage.IsLabelPassage c) {ι : Matrix (K × K) G ℂ} (iso : ιᴴ * ι = 1)
    (pres : ∀ z x, ι * ιᴴ * passageBlock (inducedPass (passageBlock c)) z x * ι =
      passageBlock (inducedPass (passageBlock c)) z x * ι) :
    (invertedMap c * bothLegs cᴴ = 1 ∧ bothLegs cᴴ * invertedMap c = 1) ∧
      invertedMap c * ((1 : Matrix D D ℂ) ⊗ₖ ι) =
        (ι ⊗ₖ (1 : Matrix D D ℂ)) * dispCompress (inducedPass (passageBlock c)) ι ∧
      (∃ P : Matrix (D × G) (G × D) ℂ,
        dispCompress (inducedPass (passageBlock c)) ι * P = 1 ∧
        P * dispCompress (inducedPass (passageBlock c)) ι = 1) ∧
      (∀ P : Matrix (D × G) (G × D) ℂ, dispCompress (inducedPass (passageBlock c)) ι * P = 1 →
        bothLegs cᴴ * (ι ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ ι) * P) ∧
      (∀ (P : Matrix (D × G) (G × D) ℂ), dispCompress (inducedPass (passageBlock c)) ι * P = 1 →
        ∀ (X : Type) [Fintype X] [DecidableEq X] (pass : Matrix (X × K) (K × X) ℂ) (f : Matrix X D ℂ),
          (∀ x' x, passageBlock pass x' x * f = f * passageBlock cᴴ x' x) →
        ∀ P' : Matrix (X × G) (G × X) ℂ,
          bothLegs pass * (ι ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ ι) * P' →
          P' * ((1 : Matrix G G ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix G G ℂ)) * P) := by
  have inv := invertedMap_inverse hc
  rw [invertedMap_eq_inducedPass] at inv
  have hb := induced_blocks (blocks_of_isLabelPassage hc)
  have hcomm : ∀ z x, ι * ιᴴ * passageBlock (inducedPass (passageBlock c)) z x =
      passageBlock (inducedPass (passageBlock c)) z x * (ι * ιᴴ) := fun z x =>
    proj_comm_of_preserves (hb.hermitian z x) (pres z x)
  obtain ⟨hS, -, hSP, hPS⟩ := compression_inverse inv.1 inv.2 iso hcomm
  have restr : ∀ P : Matrix (D × G) (G × D) ℂ, dispCompress (inducedPass (passageBlock c)) ι * P = 1 →
      bothLegs cᴴ * (ι ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ ι) * P := fun P hP =>
    restriction_of_inverse hc (by rw [invertedMap_eq_inducedPass]; exact hS) hP
  refine ⟨invertedMap_inverse hc, by rw [invertedMap_eq_inducedPass]; exact hS, ⟨_, hSP, hPS⟩, restr,
    fun P hP X _ _ pass f hf P' hP' => ?_⟩
  exact labelPassage_map_inverted hc hf iso (by rw [invertedMap_eq_inducedPass]; exact hS) hP hP'

end SymPlGH.Paper.StepsInverted
