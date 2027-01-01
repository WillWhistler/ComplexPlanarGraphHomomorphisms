module

public import SymPlGH.Problem.Mixed.MixedBinaryFrameInsertion
public import SymPlGH.Problem.Mixed.MixedCofacialAllOnesPayment

/-!
# Paying for a finite family of neutral component points

The neutral extension preserves the original mixed binary frame
at each step. The old charged cycle labels keep their original
occurrence numbers and colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarCounting.Statement PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.TwoSorted PlanarHom.EdgeSubstitution
open scoped Classical Matrix

variable {C : Type} [Fintype C] {b n t : ℕ}

private abbrev neutralTables {K : Type} (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    Set (Matrix C C K) := {X | ∃ l, charge l = 0 ∧ M l = X}

omit [Fintype C] in
private theorem neutralTables_appendFamily {K : Type}
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) (A : Fin n → Matrix C C K) :
    neutralTables (appendFamily M A) (appendFamily charge (fun _ : Fin n => 0)) =
      neutralTables M charge ∪ Set.range A := by
  ext B
  constructor
  · rintro ⟨i,neutral,read⟩
    revert neutral read
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro grade table
      exact Or.inl ⟨j,by simpa only [appendFamily_old] using grade,
        by simpa only [appendFamily_old] using table⟩
    · intro _ table
      exact Or.inr ⟨j,by simpa only [appendFamily_new] using table⟩
  · rintro (⟨j,neutral,read⟩ | ⟨j,rfl⟩)
    · exact ⟨j.castAdd n,appendFamily_old charge (fun _ => 0) j |>.trans neutral,
        appendFamily_old M A j |>.trans read⟩
    · exact ⟨j.natAdd b,appendFamily_new charge (fun _ => 0) j,appendFamily_new M A j⟩

private theorem neutralTables_subset_mixedFrame {K : Type} [Field K]
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) (ternary : Set ((Fin 3 → C) → K)) :
    neutralTables M charge ⊆ mixedFrame (neutralTables M charge) ternary := by
  intro X label
  exact @subset_closure _ (matrixFrameTopology C K) _ _
    (PlacedBinaryValue.of_binary (PlanarBinaryGraphValue.of_label _ _ label))

end SymPlGH.MixedTriangles
