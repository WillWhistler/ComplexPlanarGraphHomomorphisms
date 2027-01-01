module

public import SymPlGH.Paper.Section15ListRelationsMatrix
public import SymPlGH.Paper.Section15CentreTowerFine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The relations of the numbered centre at the tower (Lemma 13.19, Lemma 15.17(b))

At the centre-refined reference `W.centreRef` (the fine reference extended by `z` copies of the centre), opened by
the host, the equality elements and the summand columns act by the left multiplications

* `towerEqual W i j = L(equalElt i j) ⊗ 1` ("the entries at the copies `i` and `j` are equal"),
* `towerMark W i = L_marks(summandCol i)` ("the entry at the copy `i` is the point carried by the host"),

on `X × H`, the reference opened by the host. `CentreWireRelations W` records that they satisfy the relations of a
list of `z` entries over the `z` points of the centre (`ListRelations`): commuting self-adjoint idempotents with the
symmetry, the triangle and the mark relations, and the independence of each copy, and of the host, from the earlier
equalities under the trace. These are identities between maps of the vacuum, read in its fibre where the centre is
the copying structure of a set of `z` points. From them:

* `CentreWireRelations.numbering_kron_ne_zero`: **the numbering projection is not zero**;
* `CentreWireRelations.numbering_mark_mark`: distinct copies carry distinct points, `h q_i q_j = 0`;
* `CentreWireRelations.numbering_sum_marks`: the marks exhaust the points, `h Σ_i q_i = h`;
* `CentreWireRelations.numbering_ne_zero`: the numbering projection of the reference is not zero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

/-- The left multiplication by the equality element of the copies `i`, `j`, beside the host. -/
abbrev towerEqual (i j : Fin W.z) : Matrix (W.centreRef.X × W.host.Y) (W.centreRef.X × W.host.Y) ℂ :=
  frobeniusLeftAction W.centreRef.m (W.equalElt i j) ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)

/-- The left multiplication by the summand column of the copy `i` in the algebra of the marks. -/
abbrev towerMark (i : Fin W.z) : Matrix (W.centreRef.X × W.host.Y) (W.centreRef.X × W.host.Y) ℂ :=
  frobeniusLeftAction W.markMul (W.summandCol i)

/-- **The relations of the numbered centre at the tower**: the equality elements and the marks of the `z` copies
satisfy the relations of a list of `z` entries over `z` points. -/
structure CentreWireRelations extends ListRelations (W.centreRef.X × W.host.Y) W.z W.z where
  eL_eq : ∀ i j, eL i j = towerEqual W i j
  qL_eq : ∀ i, qL i = towerMark W i

namespace CentreWireRelations

variable {W} (Rl : CentreWireRelations W)
include Rl

/-- The numbering projection beside the host is the list numbering of the relations. -/
theorem numbering_kron : W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) = Rl.numberingMat := by
  rw [Rl.numberingMat_eq_list, FineCentreWire.numbering_eq]
  generalize (((List.finRange W.z).product (List.finRange W.z)).filter fun ij : Fin W.z × Fin W.z =>
    decide (ij.1 < ij.2)) = l
  have hk : ∀ A B : Matrix W.centreRef.X W.centreRef.X ℂ, (A * B) ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) =
      (A ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) * (B ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) := fun A B => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hs : ∀ A : Matrix W.centreRef.X W.centreRef.X ℂ, (1 - A) ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) =
      1 - A ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) := fun A => by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  induction l with
  | nil => simp
  | cons ij l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [hk, ih, hs, Rl.eL_eq]

/-- **The numbering projection beside the host is not zero.** -/
theorem numbering_kron_ne_zero [Nonempty (W.centreRef.X × W.host.Y)] :
    W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) ≠ 0 := by
  rw [(numbering_kron Rl)]
  exact Rl.numberingMat_ne_zero le_rfl

/-- **The numbering projection of the centre-refined reference is not zero.** -/
theorem numbering_ne_zero [Nonempty (W.centreRef.X × W.host.Y)] : W.numbering ≠ 0 := by
  intro h
  exact (numbering_kron_ne_zero Rl) (by rw [h, Matrix.zero_kronecker])

/-- **Distinct copies carry distinct points**: `h q_i q_j = 0` for `i ≠ j`. -/
theorem numbering_mark_mark {i j : Fin W.z} (hij : i ≠ j) :
    (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) * (towerMark W i * towerMark W j) = 0 := by
  rw [(numbering_kron Rl), ← Rl.qL_eq, ← Rl.qL_eq]
  exact Rl.numberingMat_mul_q_mul_q hij

/-- **The marks exhaust the points**: `h Σ_i q_i = h`. -/
theorem numbering_sum_marks :
    (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) * ∑ i, towerMark W i =
      W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) := by
  rw [(numbering_kron Rl)]
  have e : ∑ i, towerMark W i = ∑ i, Rl.qL i := Finset.sum_congr rfl fun i _ => (Rl.qL_eq i).symm
  rw [e]
  exact Rl.numberingMat_mul_sum_q rfl W.z_pos

/-- The numbering projection is a projection. -/
theorem numbering_kron_idem :
    (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) * (W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) =
      W.numbering ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ) := by
  rw [(numbering_kron Rl)]; exact Rl.numberingMat_idem

end CentreWireRelations

end SymPlGH.Paper.Section15
