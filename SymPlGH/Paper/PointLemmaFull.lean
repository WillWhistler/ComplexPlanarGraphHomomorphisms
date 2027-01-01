module

public import SymPlGH.Paper.Section13LabelWireLabels
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank
public import SymPlGH.Evaluation.Frames.Point

/-!
# Lemma 13.14 (the point lemma) at a label wire of `𝒲`

A label wire `V` of a side (one leg of the degree class `0`, with the isometric chart `J` of its
basis and its equality structure: the copying tensor, its adjoint and the vector `1` are
realisable). If `𝒲` has finitely many lines at four legs of `V`, a realisable projection on `V`
that fixes `1` and one basis vector `e_a` is the identity (`point_lemma_full`): the operator
`(Q ⊗ Q) Δ Δ^* (Q ⊗ Q)` is realisable on `V V`, so its powers lie on finitely many rays.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) {side : Bool} {I : Type} [Fintype I]
  [DecidableEq I] (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)

theorem fin_append_zero_portCurrent :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

set_option linter.unusedVariables false in
/-- **Lemma 13.14 (the point lemma).** Let `V` be a label wire of `𝒲` (on one leg of the side
`side` and the degree class `0`, with the isometric chart `J` of its basis; the identity of `V`,
the copying tensor `e_a ↦ e_a ⊗ e_a`, its adjoint and the vector `1` realisable), and let `𝒲` have
finitely many lines at four legs of `V`. Then a realisable projection `Q` on `V` that fixes `1` and
one basis vector `e_a` is the identity. -/
theorem point_lemma_full (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank site word 0 0 J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word site 0 0 pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    {Q : Matrix I I ℂ} (realisable : Q ∈ R.currentCodeMapBank site site 0 0 J J)
    (projection : IsOrthProjection Q) (unit : Q *ᵥ eta I = eta I) (a : I)
    (point : Q *ᵥ Pi.single a 1 = Pi.single a 1) : Q = 1 := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have QQ : Q ⊗ₖ Q ∈ R.currentCodeMapBank word word 0 0 pair pair := by
    have h := R.currentCodeMapBank_parallel realisable realisable
    rwa [fin_append_zero_portCurrent R] at h
  have Δ : copyingTensor I * (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word word 0 0 pair pair :=
    R.currentCodeMapBank_series (by convert iso) copyAdj copy
  have G : (Q ⊗ₖ Q) * (copyingTensor I * (copyingTensor I)ᴴ) * (Q ⊗ₖ Q) ∈
      R.currentCodeMapBank word word 0 0 pair pair :=
    R.currentCodeMapBank_series (by convert pairIso) QQ (R.currentCodeMapBank_series (by convert pairIso) Δ QQ)
  have copyEq : copyingTensor I = copyMatrix I := by
    ext q i; rfl
  have rays := SymPlGH.Evaluation.Odd.Codes.finitePowerRays_of_mem_bank R pairIso finite G
  rw [copyEq] at rays
  exact point_lemma_core projection unit a point rays

end SymPlGH.Evaluation.Frames
