module

public import SymPlGH.Problem.SupportedFineUniformCode
public import SymPlGH.Problem.Native.NativeNeutralProbeFamily

/-!
# Maximal anchored expectations of the physical fine probes
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace SupportedAnchoredExpectation

variable {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side
local notation "pair" => (orderedProductChart J J)

/-- The parallel placement of the occupied identity supplies
a nonempty family of anchored expectations. -/
theorem ofWire
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J) :
    SupportedAnchoredExpectation (I := I) R word 0 pair 1 := by
  have zeroCurrents : Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = (0 : Fin 2 → R.PortCurrent) := by
    funext i
    fin_cases i <;> rfl
  have place : (1 : Matrix (I × I) (I × I) ℂ) ∈ R.currentCodeMapBank word word 0 0 pair pair := by
    simpa only [Matrix.one_kronecker_one,zeroCurrents] using R.currentCodeMapBank_parallel wire wire
  refine ⟨place,Matrix.isHermitian_one,by simp [IsIdempotentElem],?_,by simp,by simp⟩
  let F : Matrix (I × I) Unit ℂ := Matrix.of fun ab _ => if ab.1 = ab.2 then 1 else 0
  refine ⟨Unit,inferInstance,F,1,Nat.one_pos,?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [normalizedGramChannel,Nat.cast_one,inv_one,one_smul,adjacentChoiOperator,Matrix.of_apply,
    Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,Matrix.one_apply,Prod.mk.injEq,F]
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · subst d
      simp
    · simp [bd,Ne.symm bd]
  · simp [ac,Ne.symm ac]

end SupportedAnchoredExpectation

namespace NativeNeutralProbeFamily

variable {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] (F : NativeNeutralProbeFamily R V)

local notation "word[" i "]" => neutralChannelWord (F.shore i)

/-- Every real occupied probe has a common anchored expectation
and a placed uniform commutant code on the same original pair. -/
theorem exists_uniformCode (i : Z)
    (real : ∀ x u, star (F.chart i x u) = F.chart i x u)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word[i] word[i])).Finite) :
    let pair := orderedProductChart (F.chart i) (F.chart i)
    ∃ E, SupportedAnchoredExpectation (I := V i) R word[i] 0 pair E ∧
      (∀ A, SupportedAnchoredExpectation (I := V i) R word[i] 0 pair A → E * A = E ∧ A * E = E) ∧
      ∃ D : SplitExpectationModel (V i) E,
        (∀ a, D.multiplicity a = 1) ∧ (∀ a b, D.size a = D.size b) ∧
          D.commutantChannel ∈ R.currentCodeMapBank word[i] word[i] 0 0 pair pair :=
  exists_supportedFineUniformCode (F.chart i) (F.isometry i) inferInstance real finite
    ⟨1,SupportedAnchoredExpectation.ofWire (F.chart i) (F.wire i)⟩

end NativeNeutralProbeFamily

end SymPlGH.TwoSorted
