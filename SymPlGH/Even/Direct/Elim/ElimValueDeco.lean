module

public import SymPlGH.Even.Direct.Elim.ElimValueTyped
public import SymPlGH.Even.Direct.Elim.ElimFrameRoute

/-!
# The typed values of the elimination of a decorated replay at an expression with its ports moved

Lemmas 13.25 and 14.37, on the instrumented elimination of Lemmas 14.23, 14.34 and 14.37.

At a terminal state the nodes of a decorated replay start a ranked elimination emptying every row (`nInv_decoNodesM`,
`rows_decoNodesM`). When they are in order for the typing at the start readers of the labels of the compiled state at
the lift one, its labels distinct, every value of the compiled state is typed at the lifts of the turn coordinates of
its word node from the root lift, its members read at leaves at the twists of their occurrences
(`typedSelLM_decoNodesFinal`). Moving the ports of the compiled expression to ports carrying the same words keeps the
twists of the occurrences (`occLifts_mapAddr`, `liftLeafTwist_mapAddr`), the start readers and the lifts of the turn
coordinates: so the values of an instrumented state equal to the compiled state are typed at the expression with its
ports moved, at the start readers of any marks with the same variable starts (`typedSelM_decoNodesFinal_moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The twists of the occurrences at moved ports -/

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the occurrences at their right lifts.** -/
theorem occLifts_mapAddr : ∀ (ρ : H) (c : CExpr R₀.signature), c.PortsMoved ws ws' f →
    CExpr.occLifts (outPC T X ws') ρ (c.mapAddr f) = CExpr.occLifts (outPC T X ws) ρ c
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl
  | _, .table _ _ _, _ => rfl
  | _, .identity _, _ => rfl
  | _, .cup _, _ => rfl
  | _, .cap _, _ => rfl
  | ρ, .comp g h, hc => by
      simp only [CExpr.mapAddr, CExpr.occLifts, occLifts_mapAddr ρ g hc.1, occLifts_mapAddr ρ h hc.2]
  | ρ, .tensor g h, hc => by
      simp only [CExpr.mapAddr, CExpr.occLifts, outPC_mapAddr T X h hc.2, occLifts_mapAddr _ g hc.1,
        occLifts_mapAddr ρ h hc.2]

/-- **Moving the ports to ports carrying the same words keeps the twists of the leaves at the lifts.** -/
theorem liftLeafTwist_mapAddr (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) :
    liftLeafTwist T (outPC T X ws') (c.mapAddr f) = liftLeafTwist T (outPC T X ws) c := by
  funext j
  unfold liftLeafTwist
  rw [occLifts_mapAddr T X 1 c hc]

end Leaves

/-! ## The compiled state of a decorated replay -/

section Deco

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (nodeMarks : MacroState → MacroVertex → StartMarks) (rdF : MacroState → ℕ × Bool → List Bool)

set_option quotPrecheck false in
local notation "FIN[" p "]" =>
  closeNodesM (Dd.progOf p).length (eliminateM (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p)
    p.1.ribbonNames.length (decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p))

/-- **Every value of the compiled state of a decorated replay is typed at the lifts of the turn coordinates of its word
node** Lemma 14.37: at a terminal state, when the frames of the decorations of the leaving segments are
entering runs of smaller rank and every node is in order for the typing at the start readers of the labels of the
compiled state at the lift one, its labels distinct, every value with its members read at leaves at the twists of
their occurrences from the root lift and at any frames is typed at the lifts of its turn coordinates from the root
lift. -/
theorem typedSelLM_decoNodesFinal {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
    {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hτ : SlotTwist T A act readers hreaders τ) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (wp : CExpr R₀.signature → List ℕ) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (p : MacroState) (terminal : TerminalState Tb p) (hpass : Dd.SegsPassage_frames p)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hS : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      StOK T X (compressWords Dd.progOf Dd.addrOf p) wp
        (routeStart T X (compressWords Dd.progOf Dd.addrOf p) (FIN[p]).1.1 (FIN[p]).2 a₀) (fun h => (pv h).right)
        (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) s)
    (hlab : ((FIN[p]).2.1.map Prod.fst).Nodup) {leafM frM : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (hlt : ∀ j, (leafM j).right = liftLeafTwist T (outPC T X (compressWords Dd.progOf Dd.addrOf p)) (FIN[p]).1.1 j) :
    ∀ t ∈ (FIN[p]).1.2.2.1,
      TypedSelLM hτ (routeStart T X (compressWords Dd.progOf Dd.addrOf p) (FIN[p]).1.1 (FIN[p]).2 a₀) pv
        (compressDeco Dd.progOf Dd.addrOf p) (lo := X.letterOf) (t.2.map fun a => a.eval leafM frM)
        (slotLift T X (compressWords Dd.progOf Dd.addrOf p) wp (FIN[p]).1 1 t.1) :=
  typedSelLM_closeNodesM_root hτ pv hmate hseg empty (Dd.entOf_dual p) (Dd.rrOf_dual p) (Dd.length_entOf p)
    p.1.ribbonNames.length _ (nInv_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p hpass) hS
    (rows_decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p terminal) hlt
    (readsAt_routeStart T X (compressWords Dd.progOf Dd.addrOf p) _ _ a₀ hlab)

/-- **The values of an instrumented state equal to the compiled state of a decorated replay are typed at the
expression with its ports moved** Lemma 14.37: under the hypotheses of
`typedSelLM_decoNodesFinal`, for an instrumented state `W` equal to the compiled state, a move of its ports to ports
of a second program carrying the same words and turn coordinates read off the words of the nodes, at every key the
value of `W` with its members read at leaves whose twists are those of the occurrences of the moved expression from
the root lift and at the frames one is typed, over the decorated program of the replay, at the lifts of the turn
coordinates of the moved expression from the root lift, at the start readers of the labels of the moved expression for
any marks with the variable starts of the compiled state. -/
theorem typedSelM_decoNodesFinal_moved {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
    {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
    {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hτ : SlotTwist T A act R₀.readerCount hreaders τ) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (wp : CExpr R₀.signature → List ℕ) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (p : MacroState) (terminal : TerminalState Tb p) (hpass : Dd.SegsPassage_frames p)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hS : ∀ s ∈ decoNodesM X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF p,
      StOK T X (compressWords Dd.progOf Dd.addrOf p) wp
        (routeStart T X (compressWords Dd.progOf Dd.addrOf p) (FIN[p]).1.1 (FIN[p]).2 a₀) (fun h => (pv h).right)
        (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p) s)
    (hlab : ((FIN[p]).2.1.map Prod.fst).Nodup)
    {W : NodeW R₀} (hW : (FIN[p]).1 = W) {mk : StartMarks} (hmk : (FIN[p]).2.1 = mk.1)
    {ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool} (wp' : CExpr R₀.signature → List ℕ)
    (hwp : ∀ e : CExpr R₀.signature, e.PortsMoved (compressWords Dd.progOf Dd.addrOf p) ws' f →
      wp' (e.mapAddr f) = wp e)
    (hc : W.1.PortsMoved (compressWords Dd.progOf Dd.addrOf p) ws' f)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hleaf : ∀ j, (leaf j).right = liftLeafTwist T (outPC T X ws') (W.1.mapAddr f) j) :
    ∀ off, TypedSelM hτ pv X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (routeStart T X ws' (W.1.mapAddr f) mk a₀)
      ((valueW W off).map (AccTerm.eval leaf fun _ => 1))
      ((slotLiftsC T X ws' wp' (outPC T X ws') 1 (W.1.mapAddr f)).getD off []) := by
  subst hW
  have hst : routeStart T X ws' ((FIN[p]).1.1.mapAddr f) mk a₀ =
      routeStart T X (compressWords Dd.progOf Dd.addrOf p) (FIN[p]).1.1 (FIN[p]).2 a₀ := by
    rw [routeStart_mapAddr T X _ hc]
    exact routeStart_marks_fst T X _ hmk.symm a₀
  rw [hst]
  refine typedSelM_valueW_moved hτ pv _ _ wp wp' hwp hc 1 ?_
  refine typedSelLM_decoNodesFinal X NT Tb Dd hpos transportLabel coreOf rail nodeMarks rdF T hτ pv wp a₀ p terminal
    hpass hmate hseg empty hS hlab (frM := fun _ => 1) fun j => ?_
  rw [hleaf j, liftLeafTwist_mapAddr T X _ hc]

end Deco

end SymPlGH.Record.Direct
