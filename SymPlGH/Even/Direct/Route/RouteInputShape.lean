module

public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteMergedTyping
public import SymPlGH.Even.Direct.Cut.CutOriginsRoute
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.RouteCore.RouteCoreProbe
public import SymPlGH.Even.Direct.Route.RouteTableSide

/-!
# The input values of the transports of an entry of the route

Lemmas 14.34 and 14.37 (the transport clause of the shapes of the oracle values).

The merged table of the inputs of an entry, its members read at the values of its group words, is the merged oracle of
the compact input values with their rails put back (`tableOracle_routeMerged`). At a transport whose input pieces carry
no rail and whose compact input value is a reference to a standalone node reading the source port word, the typed
input value is a reference whose port word is the typed source port word (`wordNodesFit_transport_of_inputs`, from
`typedSelL_input_shape`). The table of the input pieces of the route (`routeInputOriginTable`) lists, at every input of
the cut graph, the pieces of the source word read at its origin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed input values at the transports -/

section Inputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

omit [Fintype H] in
/-- **The merged table of an entry, read at the values of its group words, is the merged oracle** (Lemma 14.37;
`lookup_mergeTurnsW`): at every key, the compact value placed after the compressed program with the rails
of the moved pieces put back, its members read at the values of the shared words in `G ⋊ H`, then projected to `G`. -/
theorem tableOracle_routeMerged (S : SharedPositions R₀) (P₀ : DecoProgram) (tab : List (ℕ × ℕ))
    (rail : Letter → Bool) (cv : List (ℕ × DecoSel R₀ ℕ)) (origs : List (ℕ × List (KeyPiece R₀)))
    (leaf : ℕ → RT.Perms × H) (h0 : S.words[0]? = some .one) (off : ℕ) :
    tableOracle (routeMerged S P₀ tab rail cv origs).1
        (fun m => (pairValue hact hmul (routeMerged S P₀ tab rail cv origs).2 leaf m).left) off =
      (mergedOracle (compactProg S P₀) (pairValue hact hmul S.words leaf) rail
        (cv.map fun t => (t.1, t.2.shiftRefs P₀.length))
        (fun o => ((moveOrigins tab origs).lookup o).getD []) off).map fun z => z.left := by
  have hlk := lookup_mergeTurnsW (compactProg S P₀) S.words
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : RT.Perms ⋊[actHom hact hmul] H)) h0 rail
    (cv.map fun t => (t.1, t.2.shiftRefs P₀.length)) (moveOrigins tab origs) (extendsW_refl _) (extendsW_refl _) off
  rw [lookup_map_snd] at hlk
  have key : ∀ o : Option (DecoSel R₀ ℕ),
      (o.getD (.lit [])).map (fun m => (pairValue hact hmul (routeMerged S P₀ tab rail cv origs).2 leaf m).left) =
        ((o.map fun σ : DecoSel R₀ ℕ => σ.map (pairValue hact hmul (routeMerged S P₀ tab rail cv origs).2 leaf)).getD
          (.lit [] : DecoSel R₀ (RT.Perms ⋊[actHom hact hmul] H))).map fun z => z.left := by
    intro o
    cases o with
    | none => rfl
    | some σ => exact (decoSel_map_map _ _ σ).symm
  exact (key _).trans (congrArg (fun σ => σ.map fun z => z.left) hlk)

/-- **At a transport the typed input value is a reference whose port word is the typed source port word**
(Lemma 14.37; the transport clause of `ShapeAt`, from `typedSelL_input_shape`): the input value of a word
node is the merged table of the inputs read at the values of its group words (`tableOracle_routeMerged`) typed at the
left lift of the input of the node (`wordNodesFit_inLifts`); at a transport its pieces carry no rail (`htrFree`) and
its
compact input value is a reference to a standalone node reading the source port word (`htrIn`). -/
theorem wordNodesFit_transport_of_inputs (tl : Letter → H → Letter) (X : CompressedExpansion R₀.signature)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) (trLabel : ℕ)
    (S : SharedPositions R₀) (P₀ : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (origs : List (ℕ × List (KeyPiece R₀))) (leaf : ℕ → RT.Perms × H) (h0 : S.words[0]? = some .one)
    (c : CExpr R₀.signature)
    (htrFree : WordNodesFit T X (eraseDecorated (compactProg S P₀)) (fun _ J off => ∀ l s t, J = .table l s t →
      l = trLabel →
        (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = false) 1 c 0)
    (htrIn : WordNodesFit T X (eraseDecorated (compactProg S P₀)) (fun _ J off => ∀ l s t, J = .table l s t →
      l = trLabel → ∃ j g b, S.inputs.lookup off = some (.ref j g b) ∧
        pw (eraseDecorated S.extra) j (!b) = portWordAt (eraseDecorated (compactProg S P₀)) s) 1 c 0) :
    WordNodesFit T X (eraseDecorated (compactProg S P₀)) (fun ρ J off => ∀ l s t, J = .table l s t → l = trLabel →
      ∃ i g fb, tdOracleL T X.letterOf hreaders (compactProg S P₀)
          (tableOracle (routeMerged S P₀ tab rail S.inputs origs).1
            (fun m => (pairValue hact hmul (routeMerged S P₀ tab rail S.inputs origs).2 leaf m).left))
          (inLiftsC (EvenProg.inPC T X (eraseDecorated (compactProg S P₀)))
            (EvenProg.outPC T X (eraseDecorated (compactProg S P₀))) 1 c) off = .ref i g fb ∧
        pw (eraseDecorated (typedDecoProgram T X.letterOf tl (compactProg S P₀))) i (!fb) =
          typedWordAt T X.letterOf tl (portWordAt (eraseDecorated (compactProg S P₀)) s)
            (leftLift T.σ ((portWordAt (eraseDecorated (compactProg S P₀)) s).map X.letterOf) ρ)) 1 c 0 := by
  have hin := wordNodesFit_inLifts T X (eraseDecorated (compactProg S P₀))
    (inLiftsC (EvenProg.inPC T X (eraseDecorated (compactProg S P₀)))
      (EvenProg.outPC T X (eraseDecorated (compactProg S P₀))) 1 c) (nWord c) c 1 0
    (fun k _ => by rw [Nat.zero_add]) (by omega)
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 htrFree htrIn) hin)
  obtain ⟨⟨ht₁, ht₂⟩, hget, -⟩ := h
  intro l s t hJ hlab
  subst hJ
  simp only [tdOracleL]
  rw [hget, tableOracle_routeMerged hact hmul S P₀ tab rail S.inputs origs leaf h0 off]
  obtain ⟨i, g, fb, hi, hpw⟩ := typedSelL_input_shape (hreaders := hreaders) tl X hmate hdual
    (pairValue hact hmul S.words leaf) (fun z => z.left) S P₀ rail
    (fun o => ((moveOrigins tab origs).lookup o).getD []) off s
    (permLift (EvenProg.inPC T X (eraseDecorated (compactProg S P₀)) (.table l s t)) ρ) (ht₁ l s t rfl hlab)
    (ht₂ l s t rfl hlab)
  refine ⟨i, g, fb, hi, ?_⟩
  rw [hpw]
  rfl

end Inputs

/-! ## The table of the input pieces of the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The table of the input pieces of the route**: at every input of the cut graph of the respelled state, the pieces
of the source word read at the origin of its key in the tracking elimination (the table the program of the input
pieces computes, `inputOriginsReadsProgram_route`). -/
abbrev routeInputOriginTable (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    List (ℕ × List (KeyPiece (routeRd X))) :=
  (inputsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).map fun t =>
      (t.1, (((finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
        (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
        (respellState p)).2.2.1.lookup t.1).map
          (inputPieces (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel
            (respellState p))).getD [])

/-- **The strip labels of the island cores of the route are its island strips** (Lemma 14.37): a label is a strip of the
core kinds exactly when its core kind is a strip. -/
theorem coreStripL_routeCoreOf :
    coreStripL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) =
      routeStripL X := by
  funext l
  unfold coreStripL routeStripL
  cases routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l with
  | none => simp
  | some k => cases k <;> simp

end Route

end SymPlGH.Record.Direct
