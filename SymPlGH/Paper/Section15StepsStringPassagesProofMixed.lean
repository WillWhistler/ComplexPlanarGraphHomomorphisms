module

public import SymPlGH.Paper.Section15StepsStringPassagesProofBase

/-!
# Section 15.11, Lemma 15.39 (7h): the lists of both kinds, at the lists of one kind

With the lists of the coarse classes of columns only, the inverse of the passage of the lists through the
fine classes of rows is the exchange, so the passage `mixedListPass` of Lemma 15.39 is the passage
`listPass` of Lemma 15.38.

* `cableBlocks_of_exchangeBlocks`: a cable of exchanges has the blocks `[a = c]`.
* `mixedListPass_listR`: `mixedListPass` at `listR k` is `listPass`.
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

/-- **A cable of exchanges is trivial**: its blocks are `[a = c]`. -/
theorem cableBlocks_of_exchangeBlocks {Y : Type} [Fintype Y] [DecidableEq Y] :
    ∀ {k : ℕ} {Cc : Fin k → Type} [∀ i, Fintype (Cc i)] [∀ i, DecidableEq (Cc i)]
      (P : ∀ i, Matrix (Y × Cc i) (Cc i × Y) ℂ),
      (∀ i x z, passageBlock (P i) x z = if x = z then 1 else 0) →
      ∀ a c : ∀ i, Cc i, cableBlocks P a c = if a = c then 1 else 0
  | 0, Cc, _, _, P, _, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | k + 1, Cc, _, _, P, hP, a, c => by
    rw [cableBlocks_succ, hP, cableBlocks_of_exchangeBlocks (fun i : Fin k => P i.succ) (fun i => hP i.succ)
      (fun i : Fin k => a i.succ) (fun i : Fin k => c i.succ)]
    have e : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases h0 : a 0 = c 0 <;> by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ <;>
      simp [e, h0, ht]

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- At the lists of the coarse classes of columns the inverse passage of the lists through the fine classes of
rows is the exchange. -/
theorem framePassage_DL_listR :
    ((OF).framePassage M.DL (listR k))ᴴ = coordinateCodeExchange (D := S) (X := (OF).Tup (listR k)) := by
  have hb : ∀ a c : (OF).Tup (listR k),
      cableBlocks (fun i => M.DL.pass (listR k i)) a c = if a = c then 1 else 0 :=
    cableBlocks_of_exchangeBlocks _ fun i x z => by
      change passageBlock (M.DL.pass true) x z = _
      rw [M.DL_true]
      exact coordinateCodeExchange_block x z
  ext ⟨z, a⟩ ⟨b, z'⟩
  have e := congrFun (congrFun (hb z' z) b) a
  change star (Evaluation.Odd.Opened.cableBlocks _ z' z b a) = _
  rw [e]
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : z' = z <;> by_cases h2 : b = a <;> simp [h1, h2, Matrix.one_apply] <;> aesop

/-- **At the lists of one kind the passage of Lemma 15.39 is that of Lemma 15.38.** -/
theorem mixedListPass_listR {X : Type} [Fintype X] [DecidableEq X] (c : Matrix (X × S) (S × X) ℂ) :
    mixedListPass M (listR k) c = listPass (OF) (listR k) c := by
  rw [mixedListPass, framePassage_DL_listR, listPass]

end Corner

end SymPlGH.Paper.Section15Steps
