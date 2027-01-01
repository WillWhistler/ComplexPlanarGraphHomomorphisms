module

public import SymPlGH.Paper.Section14RecordKitFormOpsInst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered

/-!
# The catalogue of the expansion covers the gathering maps at the matrix of the datum (Lemma 14.23)

The gather map of four optional vacua (`gatherExpr`) goes from the expansion of the string of the two gathered base
vectors to the expansion of the string of the four (`gatherExpr_words`). So the catalogue `plusCatalogue` holds the
fixed map at the label of the gather map of four bank wire types, at the letters of the gathered wires and of the four
wires (`concreteCat_gatherCovered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The words of a gather map**: from the expansion of the string of the two gathered base vectors to the expansion
of the string of the four. -/
theorem gatherExpr_words (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    ((gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X), (gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X)) =
      (expandW (routeBlocks X).wl
          (bankWord true (gatherVacR X oR₁ oL₁ oR₂ oL₂) ++ bankWord false (gatherVacL X oR₁ oL₁ oR₂ oL₂)),
        expandW (routeBlocks X).wl ((bankWord true oR₁ ++ bankWord false oL₁) ++
          (bankWord true oR₂ ++ bankWord false oL₂))) := by
  set E := routeExtraction X
  have fits := E.fuseFits_more (ws := []) (rs := []) (rows := []) (by simp) (by simp)
  set F := E.fuseAddrsOf [] E.vacLetters [] []
  set ws := gatherWords X
  set fs := gatherFactors oR₁ oL₁ oR₂ oL₂
  have ok : ReplayTable.FoldedExtraction.FactorsOK (𝕋) fs := by
    intro p hp
    simp only [fs, gatherFactors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact fun ω e => hR₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hR₂ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₂ ω (Option.mem_def.mpr e)
  obtain ⟨G, ⟨den, -⟩, -⟩ := E.nfeeds_vnormE fits fs ok
  have okF := E.factorOK_vnormF fits fs ok
  set oR := (E.vnormF F ws fs).1
  set oL := (E.vnormF F ws fs).2
  have hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true := fun ω h => okF.1 ω (Option.mem_def.mp h)
  have hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false := fun ω h => okF.2 ω (Option.mem_def.mp h)
  have wIn : E.vacW oR ++ E.vacW oL = baseWord X (oR.toList ++ oL.toList) := by
    have := vlistW_eq_baseWord (X := X) [oR, oL]
    simpa [ReplayTable.FoldedExtraction.vlistW] using this
  have lOut : ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) =
      (fs.map Prod.fst).flatMap Option.toList := by
    simp [fs, gatherFactors, List.append_assoc]
  have wOut : E.vlistW (fs.map Prod.fst) =
      baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) := by
    rw [vlistW_eq_baseWord, lOut]
  have bIn : (routeBanks X).BankWord (bankWord true oR ++ bankWord false oL) :=
    bankWord_append (bankWord_bank hR) (bankWord_bank hL)
  have bOut : (routeBanks X).BankWord
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) :=
    bankWord_append (bankWord_append (bankWord_bank hR₁) (bankWord_bank hL₁))
      (bankWord_append (bankWord_bank hR₂) (bankWord_bank hL₂))
  have vIn : (bankWord true oR ++ bankWord false oL).map (fun N => (routeBanks X).vacOf N.1) =
      oR.toList ++ oL.toList := by
    rw [List.map_append, bankWord_vacs, bankWord_vacs]
  have vOut : ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)).map
      (fun N => (routeBanks X).vacOf N.1) = (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList) := by
    rw [List.map_append, List.map_append, List.map_append, bankWord_vacs, bankWord_vacs, bankWord_vacs,
      bankWord_vacs]
  have eIn : expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL) = E.vacW oR ++ E.vacW oL := by
    rw [(routeBanks X).expandW_bank bIn, vIn, wIn]
  have eOut : expandW (routeBlocks X).wl
      ((bankWord true oR₁ ++ bankWord false oL₁) ++ (bankWord true oR₂ ++ bankWord false oL₂)) =
      E.vlistW (fs.map Prod.fst) := by
    rw [(routeBanks X).expandW_bank bOut, vOut, wOut]
  show _ = (expandW (routeBlocks X).wl (bankWord true oR ++ bankWord false oL), _)
  rw [eIn, eOut, ← den.1, ← den.2.1]
  rfl

/-- **The catalogue of the expansion covers the gathering maps of the kit** at the matrix of the datum. -/
theorem concreteCat_gatherCovered (r : ℕ) :
    (plusCatalogue X (routeBlocks X) (routeBanks X)).GatherCovered (recordKit X r) (routeFormOps X r) := by
  intro R₁ L₁ R₂ L₂ h₁ h₂ h₃ h₄
  show ((plusCatalogue X (routeBlocks X) (routeBanks X)).fixed (gatherTag X R₁ L₁ R₂ L₂)
    ((recordKit X r).baseWordOf (gatherR X R₁ L₁ R₂ L₂) (gatherL X R₁ L₁ R₂ L₂))
    ((recordKit X r).baseWordOf R₁ L₁ ++ (recordKit X r).baseWordOf R₂ L₂)).isSome
  rw [baseWordOf_bank r h₁ h₂, baseWordOf_bank r h₃ h₄, gatherR, gatherL, baseWordOf_map, gatherTag]
  have v₁ := vacOpt_vacua h₁
  have v₂ := vacOpt_vacua h₂
  have v₃ := vacOpt_vacua h₃
  have v₄ := vacOpt_vacua h₄
  refine plusCatalogue_fixed_gather_isSome X (routeBlocks X) (routeBanks X) _ _ _ _ (mem_optVacua v₁)
    (mem_optVacua v₂) (mem_optVacua v₃) (mem_optVacua v₄) _ _ ?_
  rw [gatherExpr_words X _ _ _ _ v₁ v₂ v₃ v₄, flatWord_eq, flatWord_eq]

end Route

end SymPlGH.Paper.Section14RecordKit
