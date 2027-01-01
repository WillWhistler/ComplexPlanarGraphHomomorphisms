module

public import SymPlGH.Problem.Fielded.FieldedIncidenceEquiv
public import SymPlGH.Problem.Native.NativeRailTemplateExact

/-!
# Transport encoded physical sockets along equal fielded inputs
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.NativeRailPiece PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r}

/-- Local socket numbers are distinct. -/
theorem localSocketNumber_injective (graph : GraphCode) :
    Function.Injective (localSocketNumber (graph := graph)) := by
  intro a b equal
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd equal))
  · exact (Bool.false_ne_true (congrArg Prod.fst equal)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst equal).symm).elim
  · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd equal))

end SymPlGH.TwoSorted
