module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCode

/-!
# Coordinates adapted to the opened points of the code letter

See Lemma 17.27 and Theorem 13.16. The opened points of the code
letter (`CodeFibre`) are an orthonormal basis of the diagonal code fibre at every label. The matrix
with columns the opened points (`pointMat`) is unitary, so the coordinates `pointCoord C a x = ⟨p_i, x⟩`
are a change of coordinates at each label, local to the label. In these coordinates the opened points
are the coordinate vectors (`pointCoord_pv`), and every vector is recovered from its coordinates
(`pointMat_pointCoord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

/-- The coordinates of a vector of the diagonal code fibre in the basis of the opened points:
`⟨p_i, x⟩`. -/
def pointCoord (C : CodeFibre Φ D) (a : J₀) (x : Φ.Idx codeLetter a a → ℂ) : Fin D → ℂ :=
  fun i => ∑ k, star (C.pv a i k) * x k

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
