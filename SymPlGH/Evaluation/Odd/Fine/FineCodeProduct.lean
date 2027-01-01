module

public import SymPlGH.Evaluation.Odd.Fine.CodeFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product of a fine code in its atom chart (Section 15)

See Section 15.

The COPY adjoint of the atoms of a maximal fine code is a member at its atom chart, up to the atom length
(`copyAdj_code_mem`): the fine matrix product of the pair entered and left at the atom chart.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker


variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The product of a maximal fine code is a member at its atom chart**, up to the atom length. -/
theorem copyAdj_code_mem (s : Bool) : ((d.D s).atomColumnLength (d.root s))⁻¹ • (coordinateCopy (C := (Fin (d.s s))))ᴴ ∈
    X.palette.currentCodeMapBank
      (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s)))
          (neutralChannelWord (d.F.shore s)) 0 0
      (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)
          (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s))
          (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) := by
  have := d.nonempty
  have := d.nonempty_colour
  have αLive : ((d.D s).atomColumnLength (d.root s)) ≠ 0 := (d.D s).atomColumnLength_ne_zero (d.root s)
  have bIso : (d.B s)ᴴ * (d.B s) = 1 := d.B_isometry s
  have kIso : (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ * (orderedProductChart (d.F.chart s) (d.F.chart s)) =
      1 := orderedProductChart_isometry (d.F.chart s) (d.F.chart s) (d.F.isometry s) (d.F.isometry s)
  have hIso : (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)ᴴ *
      (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (d.B s)ᴴ,
        ← Matrix.mul_assoc (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ, kIso, Matrix.one_mul, bIso]

  have hostProduct := X.palette.currentCodeMapBank_fineMatrixProduct (d.F.chart s) (d.real s) (d.F.wire s)
    X.mirror X.conj X.keep X.edge X.left X.right
  obtain ⟨Q, c, cLive, qRead⟩ := d.code s
  have included : Q.table.map X.presentation.field.complexEmbedding = X.presentation.field.complexEmbedding c •
      ((orderedProductChart (d.F.chart s) (d.F.chart s)) * ((d.B s) * (d.B s)ᴴ) *
      (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ) := by
    rw [d.B_projection s]
    exact qRead
  have enter : (d.B s) ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore s))
      (neutralChannelWord (d.F.shore s))
      0 0 (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)
          (orderedProductChart (d.F.chart s) (d.F.chart s)) := by
    refine ⟨Q, c, cLive, ?_⟩
    change _ = _ • ((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s) *
        ((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s))ᴴ)
    rw [included, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have exit : (d.B s)ᴴ ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore s))
      (neutralChannelWord (d.F.shore s))
      0 0 (orderedProductChart (d.F.chart s) (d.F.chart s))
          (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) := by
    refine ⟨Q, c, cLive, ?_⟩
    change _ = _ • (((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s)) * (d.B s)ᴴ *
        (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ)
    rw [included]
    simp only [Matrix.mul_assoc]
  have inIso := orderedProductChart_isometry (orderedProductChart (d.F.chart s) (d.F.chart s))
      (orderedProductChart (d.F.chart s) (d.F.chart s)) kIso kIso
  have zeroAppend : Fin.append (0 : Fin 2 → X.palette.PortCurrent) (0 : Fin 2 → X.palette.PortCurrent) = 0 := by
    funext i
    exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
  have first : (d.B s) ⊗ₖ (d.B s) ∈ X.palette.currentCodeMapBank
      (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s)))
      (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s))) 0 0
      (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)
          (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s))
          (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s))
          (orderedProductChart (d.F.chart s) (d.F.chart s))) := by
    simpa only [zeroAppend] using X.palette.currentCodeMapBank_parallel enter enter
  have paid := X.palette.currentCodeMapBank_series (B := (orderedProductChart (d.F.chart s) (d.F.chart s)))
      (by convert kIso)
    (X.palette.currentCodeMapBank_series (B := orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s))
        (orderedProductChart (d.F.chart s) (d.F.chart s))) (by convert inIso) first
      hostProduct) exit
  have hostRead := normalizedFineCodeMultiplication_read (d.D s) (d.root s)
  have productRead := congrArg ((d.B s)ᴴ * ·) hostRead
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul] at productRead
  rw [← productRead]
  exact paid

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
