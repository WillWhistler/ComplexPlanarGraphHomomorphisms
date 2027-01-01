module

public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.TD.TDPiecesRun
public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.Route.RouteMergedTyping

/-!
# The lifts of the turn coordinates at a word node, by place

Lemma 14.37, at the typed datum of Lemma 13.25. A condition holding at every word node
read at its right lift holds, at every word node by place, at the lifts of the turn coordinates listed at its offset
(`wordNodesFit_slotLifts_at`). So the lifts listed at a word node other than an island leaf run along the letters of
its value whenever the lifts of the turn coordinates of the route follow the values (`runsAlong_of_routeNodeLifts`):
the premises `hrunN` and `hrunM` of the den bridge from `RouteNodeLifts`. A table typed at the lifts of the turn
coordinates (`TypedRefsL`) has its values typed with their members at the lifts, read at any values of the group words
with the twists of the table at the decorations (`typedSelM_table_of_typedRefsL`): the premises `htyR` and `htyC`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ByPlace

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)

/-- **A condition at every word node read at its right lift holds at every word node by place**, at the lifts of the
turn coordinates listed at its offset. -/
theorem wordNodesFit_slotLifts_at (Q : H → CExpr R₀.signature → ℕ → Prop) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off →
      ∀ k J, CutGraph.WordNodeAt c k J → ∃ ρ' : H,
        (slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c).getD k [] = nodeSlotLifts T X ws wp ρ' J ∧
          Q ρ' J (off + k)
  | ρ, .comp f g, off, h, k, J, hJ => by
      have hlf := length_slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ f
      rcases hJ with hJ | ⟨hle, hJ⟩
      · obtain ⟨ρ', he, hq⟩ := wordNodesFit_slotLifts_at Q ρ f off h.1 k J hJ
        have hk := CutGraph.wordNodeAt_lt f k J hJ
        refine ⟨ρ', ?_, hq⟩
        simp only [slotLiftsC]
        rw [List.getD_append _ _ _ _ (by rw [hlf, nWord_eq_wordCount]; exact hk), he]
      · obtain ⟨ρ', he, hq⟩ := wordNodesFit_slotLifts_at Q ρ g (off + nWord f) h.2 (k - wordCount f) J hJ
        refine ⟨ρ', ?_, ?_⟩
        · simp only [slotLiftsC]
          rw [List.getD_append_right _ _ _ _ (by rw [hlf, nWord_eq_wordCount]; exact hle), hlf,
            nWord_eq_wordCount, he]
        · rwa [nWord_eq_wordCount, Nat.add_assoc, Nat.add_sub_cancel' hle] at hq
  | ρ, .tensor f g, off, h, k, J, hJ => by
      have hlf := length_slotLiftsC T X ws wp (EvenProg.outPC T X ws) ((EvenProg.outPC T X ws g)⁻¹ * ρ) f
      rcases hJ with hJ | ⟨hle, hJ⟩
      · obtain ⟨ρ', he, hq⟩ := wordNodesFit_slotLifts_at Q _ f off h.1 k J hJ
        have hk := CutGraph.wordNodeAt_lt f k J hJ
        refine ⟨ρ', ?_, hq⟩
        simp only [slotLiftsC]
        rw [List.getD_append _ _ _ _ (by rw [hlf, nWord_eq_wordCount]; exact hk), he]
      · obtain ⟨ρ', he, hq⟩ := wordNodesFit_slotLifts_at Q ρ g (off + nWord f) h.2 (k - wordCount f) J hJ
        refine ⟨ρ', ?_, ?_⟩
        · simp only [slotLiftsC]
          rw [List.getD_append_right _ _ _ _ (by rw [hlf, nWord_eq_wordCount]; exact hle), hlf,
            nWord_eq_wordCount, he]
        · rwa [nWord_eq_wordCount, Nat.add_assoc, Nat.add_sub_cancel' hle] at hq
  | ρ, .table l s t, off, h, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact ⟨ρ, rfl, h⟩
  | ρ, .identity q, off, h, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact ⟨ρ, rfl, h⟩
  | ρ, .cup q, off, h, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact ⟨ρ, rfl, h⟩
  | ρ, .cap q, off, h, k, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact ⟨ρ, rfl, h⟩
  | _, .occ _, _, _, _, _, hJ => hJ.elim
  | _, .read _, _, _, _, _, hJ => hJ.elim
  | _, .select _, _, _, _, _, hJ => hJ.elim

variable (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (isLeaf : ℕ → Bool)

/-- **The lifts listed at a word node other than an island leaf run along the letters of its value** (Lemma 13.25),
when the lifts of the turn coordinates follow the values at every word node (`RouteNodeLifts`). -/
theorem runsAlong_of_routeNodeLifts (c : CExpr R₀.signature)
    (hnl : WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns val isLeaf) 1 c 0) {k : ℕ}
    {J : CExpr R₀.signature} (hJ : CutGraph.WordNodeAt c k J) (hleaf : leafFlagOf isLeaf J = false) :
    RunsAlong T ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD k [])
      (decoSelLetters X.letterOf P ((turns.lookup k).getD (.lit []))) := by
  obtain ⟨ρ', he, hq⟩ := wordNodesFit_slotLifts_at T X ws wp _ 1 c 0 hnl k J hJ
  rw [Nat.zero_add] at hq
  rw [he]
  exact runsAlong_of_runLifts T (hq.2 hleaf)

end ByPlace

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)

end Typed

end SymPlGH.Record.Direct
