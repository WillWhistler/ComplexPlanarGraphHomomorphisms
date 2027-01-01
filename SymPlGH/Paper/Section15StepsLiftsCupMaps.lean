module

public import SymPlGH.Paper.Section15StepsLifts

/-!
# Section 15.11: the insertion of a vector and the cup of a leg

* `insertVec`: the insertion `η ↦ η ⊗ v` of a vector, from `𝒩` to `𝒩 ⊗ Y`.
* `legCupVec`, `cupMap`: the cup vector `∑ₓ ēₓ ⊗ eₓ` of a pair of legs and the cup
  `η ↦ η ⊗ ∑ₓ ēₓ ⊗ eₓ` of `Vᵛ V` (Lemma 15.45).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

variable (F) in
/-- **The insertion of a vector** `η ↦ η ⊗ v` of a wire `Y`, from `𝒩` to `𝒩 ⊗ Y`. -/
def insertVec {Y : Type} [Fintype Y] [DecidableEq Y] (v : Y → ℂ) : Matrix (G × Y) G ℂ :=
  Matrix.of fun a w => if a.1 = w then v a.2 else 0

/-- The cup vector `∑ₓ ēₓ ⊗ eₓ` of a pair of legs. -/
def legCupVec (T : List Bool) (hT : T.length = 2) : strType q T → ℂ :=
  match T, hT with
  | [_, _], _ => fun t => if t.1 = t.2.1 then 1 else 0

variable (F) in
/-- **The cup of `Vᵛ V`**, `η ↦ η ⊗ ∑ₓ ēₓ ⊗ eₓ`, from `𝒩` to `𝒩 ⊗ Vᵛ V`. -/
def cupMap : Matrix (G × strType q [false, true]) G ℂ := insertVec F sort (legCupVec [false, true] rfl)

end SymPlGH.Paper.Section15Steps
