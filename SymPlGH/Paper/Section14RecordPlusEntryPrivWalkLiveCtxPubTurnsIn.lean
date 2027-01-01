module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCarrierLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The turn coordinates of `D⁺` numbered leaf by leaf (Section 14.10, Lemma 14.47; Lemma 14.37)

Every expression with an expansion over the expansion of the letters of `D⁺` has its turn coordinates numbered leaf by
leaf (`plusTurnsIn`, over the data of the kit `plusTurnsIn_kit`): a cup and a cap read all their letters, the caps being on no rail word, and a table with an entry
has one turn slot, which carries its one coordinate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Plus

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr (plusRD X R ex).signature [] [(plusX X R ex).letterOf a,
    (plusX X R ex).letterOf (dualLetter a)])
  (U : ℕ × ℕ → Prop)

/-- **The turn coordinates of an expression with an expansion over the letters of `D⁺` are numbered leaf by leaf.** -/
theorem plusTurnsIn : ∀ (c : CExpr (plusRD X R ex).signature) (tb o : ℕ)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
    CExpr.expandVars (plusX X R ex) ws c = some (E, ps) →
    TurnsIn (plusX X R ex) ws letterCup plusTabTurns U c tb o
  | .comp f g, tb, o, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨plusTurnsIn f tb o hf, plusTurnsIn g _ _ hg⟩
  | .tensor f g, tb, o, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨plusTurnsIn f tb o hf, plusTurnsIn g _ _ hg⟩
  | .cup q, tb, o, _, _, _ => fun x k hm _ => leafTurnsIn_cup q tb o x k hm
  | .cap q, tb, o, _, _, _ => fun x k hm _ => by
      have hn : nTurns (plusX X R ex) ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
        simp only [nTurns, wordCoords, turnCoords]
        exact readSlots_wordCapAt_length _ _ _ _ (by cases (portWordAt ws q) <;> simp [railWord])
      exact leafTurnsIn_cap_of hn tb o x k hm
  | .table l s t, tb, o, _, _, h => fun x k hm _ => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      have hn := plus_nTurns_table X R ex ws letterCup he
      refine leafTurnsIn_table_of (fun p hp => ?_) tb o x k hm
      rw [hn]
      simp only [plusTabTurns, List.mem_singleton] at hp
      subst hp
      exact Nat.zero_lt_one
  | .occ _, _, _, _, _, _ => fun x k hm _ => by simp [turnLetters] at hm
  | .read _, _, _, _, _, _ => fun x k hm _ => by simp [turnLetters] at hm
  | .select _, _, _, _, _, _ => fun x k hm _ => by simp [turnLetters] at hm
  | .identity _, _, _, _, _, _ => fun x k hm _ => by simp [turnLetters] at hm

end Plus

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr (plusDataKit X B V).R.signature [] [(plusDataKit X B V).X.letterOf a,
    (plusDataKit X B V).X.letterOf (dualLetter a)])
  (U : ℕ × ℕ → Prop)

/-- **The turn coordinates of an expression with an expansion over the data of the kit are numbered leaf by leaf.** -/
theorem plusTurnsIn_kit (c : CExpr (plusDataKit X B V).R.signature) (tb o : ℕ)
    {E : Σ u v, OExpr (plusDataKit X B V).R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (plusDataKit X B V).X ws c = some (E, ps)) :
    TurnsIn (plusDataKit X B V).X ws letterCup plusTabTurns U c tb o :=
  plusTurnsIn X (routeTyping X) (kitExtra X B V) ws letterCup U c tb o h

end Kit

end SymPlGH.Paper.Section14Record
