module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum

/-!
# The old codes inside the extended family: COPY codes with literal crossings (Sections 13 and 15)

Section 13 (COPY codes; the family of codes with its crossings) and Lemma 15.17.

In the family `F.toFrob.sum G M` of the old COPY codes `F` and the new codes `G`, the code of an old sort is a COPY
code (`FrobCodeFamily.sum_code_inl_isCopy`), and the crossing of two old sorts is the crossing of `F`; when its passage
blocks are literal, it exchanges the two points (`FrobCodeFamily.sum_T_inl_literal`), the premise of the commutation
of the images of the two codes (`FrameResolution.rightMulM_copyImage_comm_of_literal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

namespace FrobCodeFamily

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- **The code of an old sort in the extended family is a COPY code.** -/
theorem sum_code_inl_isCopy (s : σ) : ((F.toFrob.sum G M).code (Sum.inl s)).IsCopy :=
  FrobCode.copy_isCopy (F.X s)

/-- **A literal crossing of two old sorts exchanges the two points in the extended family**: from literal passage
blocks `B_(e,i) = [e = i]`, `T_(s,t) (h, h') = e_(h', h)`. -/
theorem sum_T_inl_literal (s t : σ)
    (hlit : ∀ e i, passageBlock (F.cross s t) e i = if e = i then 1 else 0)
    (g : F.X t × F.X s) (h : F.X s) (h' : F.X t) :
    (F.toFrob.sum G M).T (Sum.inl s) (Sum.inl t) g (h, h') = if g = (h', h) then 1 else 0 := by
  have e := congrFun (congrFun (hlit g.2 h) g.1) h'
  change F.cross s t (g.1, g.2) (h, h') = _ at e
  change F.cross s t g (h, h') = _
  rw [e]
  obtain ⟨g1, g2⟩ := g
  by_cases h1 : g2 = h <;> by_cases h2 : g1 = h' <;> simp [h1, h2, Matrix.one_apply]

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
