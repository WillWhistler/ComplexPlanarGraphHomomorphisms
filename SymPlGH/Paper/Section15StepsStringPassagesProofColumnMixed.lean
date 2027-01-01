module

public import SymPlGH.Paper.Section15StepsStringPassagesProofMixed
public import SymPlGH.Paper.Section15StepsColumnsStringPassages

/-!
# Section 15.11, Lemma 15.39 (7h) on the other side: the lists of both kinds, at the lists of one kind

The two sides exchanged: with the lists of the coarse classes of rows only (`listL k`), the inverse of the passage
of the lists through the fine classes of columns `D_R` is the exchange, so the passage `mixedListPassColumn` of the
fine classes of columns through the lists of both kinds and then through a wire is the passage `listPass` of
Lemma 15.38 on the other side.

* `mixedListPassColumn`: the lists passed by the inverse of their passage through `D_R`, then the wire;
* `framePassage_DR_listLColumn`: at `listL k` the inverse passage of the lists through `D_R` is the exchange;
* `mixedListPass_listLColumn`: `mixedListPassColumn` at `listL k` is `listPass`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "T'" => pair.leftSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The passage of the fine classes of columns through the lists of both kinds and then through a wire**: the
lists are passed by the inverse of the passage of the lists through `D_R`, then the wire by `c`. -/
def mixedListPassColumn {N : ℕ} (sort : Fin N → Bool) {X : Type} [Fintype X] [DecidableEq X]
    (c : Matrix (X × T') (T' × X) ℂ) :
    Matrix (((OF).Tup sort × X) × T') (T' × ((OF).Tup sort × X)) ℂ :=
  successiveCarrierPassage ((OF).framePassage M.DR sort)ᴴ c

/-- At the lists of the coarse classes of rows the inverse passage of the lists through the fine classes of
columns is the exchange. -/
theorem framePassage_DR_listLColumn :
    ((OF).framePassage M.DR (listL k))ᴴ = coordinateCodeExchange (D := T') (X := (OF).Tup (listL k)) := by
  have hb : ∀ a c : (OF).Tup (listL k),
      cableBlocks (fun i => M.DR.pass (listL k i)) a c = if a = c then 1 else 0 :=
    cableBlocks_of_exchangeBlocks _ fun i x z => by
      change passageBlock (M.DR.pass false) x z = _
      rw [M.DR_false]
      exact coordinateCodeExchange_block x z
  ext ⟨z, a⟩ ⟨b, z'⟩
  have e := congrFun (congrFun (hb z' z) b) a
  change star (Evaluation.Odd.Opened.cableBlocks _ z' z b a) = _
  rw [e]
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : z' = z <;> by_cases h2 : b = a <;> simp [h1, h2, Matrix.one_apply] <;> aesop

/-- **At the lists of one kind the passage of Lemma 15.39 on the other side is that of Lemma 15.38.** -/
theorem mixedListPass_listLColumn {X : Type} [Fintype X] [DecidableEq X] (c : Matrix (X × T') (T' × X) ℂ) :
    mixedListPassColumn M (listL k) c = listPass (OF) (listL k) c := by
  rw [mixedListPassColumn, framePassage_DR_listLColumn, listPass]

end Corner

end SymPlGH.Paper.Section15Steps
