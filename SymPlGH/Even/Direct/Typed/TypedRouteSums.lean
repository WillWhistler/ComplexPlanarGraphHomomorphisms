module

public import SymPlGH.Even.Direct.Route.RouteTypedCopy

/-!
# The summed letters of the route do not move the lifts

Lemmas 13.19 and 13.25 (a physical strand, a code used as a reading leg, or a physical host has
permutation identity); Lemma 14.37 (the summed letters are the rails).

The summed letters of the route datum are its rail letters (`RouteCoupons.routeSm`), the letters of the two strands in
both orientations. A rail letter whose permutation is one does not move the lifts of the typed datum
(`routeSm_sigma`); at the route the strands are not old letters, so their permutations are one
(`routeRail_tablePerm`, `routeSum_sigma`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Decision.Even.Exist FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The rail letters of the route have permutation one** (Lemmas 13.19 and 13.25): the two strands are not old
letters. -/
theorem routeRail_tablePerm : ∀ x ∈ (routeKeyData X R).railLetters, tablePerm D DL DR C X.fixed X.finite x = 1 := by
  intro x hx
  obtain ⟨-, hL⟩ := routeStrand_names X R false
  obtain ⟨-, hR⟩ := routeStrand_names X R true
  have hx' : x ∈ [((routeTable X R).L.strandL, false), ((routeTable X R).L.strandL, true),
      ((routeTable X R).L.strandR, false), ((routeTable X R).L.strandR, true)] := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact tablePerm_of_not_old X hL false
  · exact tablePerm_of_not_old X hL true
  · exact tablePerm_of_not_old X hR false
  · exact tablePerm_of_not_old X hR true

end Route

end SymPlGH.Record.Direct
