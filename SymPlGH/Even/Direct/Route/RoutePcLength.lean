module

public import SymPlGH.Even.Direct.Route.RouteStartsRoute

/-!
# The compressed program of the route is nonempty

Section 14 (the decorated replay with an empty node appended, compressed and sliced).

The compressed decorated program appends an empty node to the program of the recipe words and then extends it; the
slices of the intervals and the images of the nodes of a straight-line program only push nodes (`ext_transStep`,
`ext_sliceRun`). So the extended compressed program is nonempty (`compactDecoW_pos`), and so is the compressed program
of the route (`routePc_pos`); its node `0` is a node of the program read by the merged values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

/-- **An image step of a straight-line program extends the program.** -/
theorem ext_transStep (src : ℕ × ℕ × ℕ × ℕ) (st : DecoProgram × List ℕ) :
    ∀ n : KNode, Ext st.1 (transStep src st n).1
  | .ports _ => Ext.refl _
  | .reps _ => Ext.refl _
  | .sub _ _ _ => (ext_piece _ _ _ _).trans (ext_piece _ _ _ _)
  | .cat _ _ => ext_push _ _
  | .dual _ => ext_push _ _
  | .empty => Ext.refl _

/-- **The slices of the intervals extend the program.** -/
theorem ext_sliceRun : ∀ (es : List (ℕ × (ℕ × ℕ))) (i0 : ℕ) (st : DecoProgram × List ℕ),
    Ext st.1 (sliceRun i0 es st).1
  | [], _, _ => Ext.refl _
  | x :: es, i0, st => by
      rw [sliceRun_cons]
      exact (ext_transStep _ st _).trans (ext_sliceRun es (i0 + 1) _)

/-- **The extended compressed program is nonempty.** -/
theorem compactDecoW_pos (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : 0 < (compactDecoW p C cuts).length := by
  have h1 := (ext_compressDeco p (fun _ => compactProg1 C cuts) wrapperAddr).length
  have h2 := (ext_sliceRun (pieceEntries p C) 0 (compactDeco p C cuts, (pieceEntries p C).map Prod.fst)).length
  simp only [List.length_append, List.length_singleton] at h1
  exact lt_of_lt_of_le (by omega) (le_trans h1 h2)

end KeyRuns

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The compressed program of the route is nonempty** (Lemma 14.34). -/
theorem routePc_pos (p : MacroState) : 0 < (routePc X p).length := KeyRuns.compactDecoW_pos _ _ _

end Route

end SymPlGH.Record.Direct
