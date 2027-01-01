module

public import SymPlGH.Evaluation.Ordinary.ClassCodeDiagonal
public import SymPlGH.Evaluation.Ordinary.StructuralBraidLift

/-!
# The input of the first opening on an ordinary sheet

See Lemma 17.6. At the normal form (core diagonal one, unit scale) and
physical finite raw type, the uniform code model of the class library gives the atoms of the code
(`codeAtomsOf`); the braid relation (`lift_four_passageNatural`, `lift_four_naturalLeft`), the
transport rays (`codeTransportRays_of_lift`), item 2 at the end rail (`endRailCoefficients_of_lift`),
transpose closure (`transpose_mem_code`) and the finite type of the diagonal lemma
(`diagonalFiniteType_of_lift`) are the inputs of `atomCodeOpeningInput`
(`liftCodeOpeningInput`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The placement of the code projection of the class library. -/
theorem code_pk_place (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := pair) (Y := pair) (codePK (codeAtomsOf S)))) := by
  obtain ⟨T, actual, s, hs, read⟩ := S.codePlacement
  exact ⟨{ table := T
           actual := actual
           scale := s
           nonzero := hs
           read := by
             rw [codePK_codeAtomsOf]
             exact read }⟩

/-- **The finite type of the diagonal lemma for the code of an ordinary sheet.** -/
theorem diagonalFiniteType_of_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    DiagonalFiniteType (codeSelfR (triangleDataOfLift L hdiag) (codeAtomsOf S)) :=
  diagonalFiniteType_of_raw (triangleDataOfLift L hdiag) (codeAtomsOf S) fun X Y =>
    code_finiteRawType_of_library (triangleDataOfLift L hdiag) (codePK (codeAtomsOf S)) L.order_pos
      (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L)
      (code_pk_place L S)
      (fun m => pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
        ((ordinaryFRT_map_iff M ι).mpr frt) m) X Y

/-- The uniform code model of the class library of an ordinary sheet at finite raw type. -/
def liftCodeModel (frt : OrdinaryFRT M) : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ) :=
  Classical.choice (exists_classCodeModel L frt)

/-- **The input of the first opening of an ordinary sheet** (Lemma 17.6), from the
normal form and physical finite raw type alone. -/
def liftCodeOpeningInput (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) :
    CodeOpeningInput (atomPassage (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
      (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))) :=
  atomCodeOpeningInput (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
    (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
    (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
    (transpose_mem_code (liftCodeModel L frt))
    (diagonalFiniteType_of_lift L hdiag scale frt (liftCodeModel L frt))

end SymPlGH.Evaluation.Ordinary
