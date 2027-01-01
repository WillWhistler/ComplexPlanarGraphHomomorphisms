module

public import SymPlGH.Paper.PointLemmaFull
public import SymPlGH.Paper.Section13PrintedBoundary

/-!
# Lemma 13.14 (the point lemma) with finitely many lines at the printed boundary

A label wire `V` (the range of a realisable projection on a string `u` whose legs have the degree
classes `κ`, with the isometric chart `J` of its basis and its equality structure: the copying
tensor, its adjoint and the vector `1` are realisable). If `𝒲` has finitely many lines at the boundary of four legs of `V`, two in and two out
(`FiniteLinesAt`), a realisable projection on `V` that fixes `1` and one basis vector `e_a` is the
identity (`point_lemma_at_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) {a : ℕ} {u : Fin a → Bool}
  {κ : Fin a → R.PortCurrent} {I : Type} [Fintype I] [DecidableEq I] (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ

set_option linter.unusedVariables false in
/-- **Lemma 13.14 (the point lemma).** Let `V` be a label wire of `𝒲` (the range of a realisable
projection on the string `u` whose legs have the degree classes `κ`, with the isometric chart `J` of
its basis; the identity of `V`, the copying
tensor `e_a ↦ e_a ⊗ e_a`, its adjoint and the vector `1` realisable), and let `𝒲` have finitely many
lines at the boundary of four legs of `V`, two in and two out. Then a realisable projection `Q` on
`V` that fixes `1` and one basis vector `e_a` is the identity. -/
theorem point_lemma_at_full (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J pair)
    (copyAdj : (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word u charge κ pair J)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (finite : FiniteLinesAt R word word charge charge)
    {Q : Matrix I I ℂ} (realisable : Q ∈ R.currentCodeMapBank u u κ κ J J)
    (projection : IsOrthProjection Q) (unit : Q *ᵥ eta I = eta I) (a : I)
    (point : Q *ᵥ Pi.single a 1 = Pi.single a 1) : Q = 1 := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have QQ : Q ⊗ₖ Q ∈ R.currentCodeMapBank word word charge charge pair pair := by
    exact R.currentCodeMapBank_parallel realisable realisable
  have Δ : copyingTensor I * (copyingTensor I)ᴴ ∈ R.currentCodeMapBank word word charge charge pair pair :=
    R.currentCodeMapBank_series (by convert iso) copyAdj copy
  have G : (Q ⊗ₖ Q) * (copyingTensor I * (copyingTensor I)ᴴ) * (Q ⊗ₖ Q) ∈
      R.currentCodeMapBank word word charge charge pair pair :=
    R.currentCodeMapBank_series (by convert pairIso) QQ (R.currentCodeMapBank_series (by convert pairIso) Δ QQ)
  have copyEq : copyingTensor I = copyMatrix I := by
    ext q i; rfl
  have rays : FinitePowerRays ((Q ⊗ₖ Q) * (copyingTensor I * (copyingTensor I)ᴴ) * (Q ⊗ₖ Q)) :=
    finitePowerRays_of_mem_currentCodeMapBank_at pair (by convert pairIso) finite G
  rw [copyEq] at rays
  exact point_lemma_core projection unit a point rays

/-- **Lemma 13.14 (the point lemma).** The printed statement: `point_lemma_at_full`. -/
alias point_lemma := point_lemma_at_full

end SymPlGH.Evaluation.Frames
