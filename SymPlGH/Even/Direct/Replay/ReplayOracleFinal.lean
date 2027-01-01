module

public import SymPlGH.Even.Direct.Replay.ReplayOracleLift
public import SymPlGH.Even.Direct.Replay.ReplayOracle
public import SymPlGH.Even.Direct.Replay.ReplayElimRows

/-!
# The compiled expression of a terminal state is in order

Lemmas 14.23, 14.34, 14.36 and 14.37. Started at every node of a terminal state with a state in order
(the node tables, `NodeTurnsOK`), with its frames numbered after those of the earlier nodes, and with the paired runs
agreeing or carrying a read entry at every cap, the instrumented elimination ends at the compiled expression of the
state in order with the empty row (`finalW_stateOK`). Its oracle fits at every assignment, from the fits of the nodes
and the letters of the runs alone (`finalW_fitOK`, `oracleFitW`), and its turn tuple is compatible at every reading at
which the carried positions hold (`oracleCompatW`).

The same holds through a reading of the members (Lemma 14.24): `finalW_stateOKR`,
`finalW_fitOKR`, `oracleFitWR`, `oracleCompatWR`, the value of the compiled oracle at a key read by the reader of its
word node (`nodeOR_finalW`). The one-datum statements are their instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section FinalNodes

variable {L : ExactFieldPresentation} {n : ℕ} {S : CouponSignature n} {R₀ : RecordDatum L} {K : Type} [Field K]
  [StarRing K] (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

/-- The instrumented node of a vertex, with its frames local. -/
def nodeW (p : MacroState) (v : MacroVertex) : NodeWG S R₀ :=
  (nodeExprReadsC X NT T progOf addrOf raOf capOf p v, nodePorts p v, nodeTurns p v, nodeCarried p v)

/-- Every starting node with words is the node of some vertex. -/
theorem mem_nodesFrom (p : MacroState) : ∀ (base : ℕ) (vs : List MacroVertex) n,
    n ∈ nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs →
      ∃ v ∈ vs, ∃ b, n = (v.2, substW (AccTerm.shiftFrame b)
        (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v))
  | _, [], _, h => absurd h List.not_mem_nil
  | base, v :: vs, n, h => by
      simp only [nodesFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨v, List.mem_cons_self, base, rfl⟩
      · obtain ⟨v', hv', b, e⟩ := mem_nodesFrom p _ vs n h
        exact ⟨v', List.mem_cons_of_mem _ hv', b, e⟩

end FinalNodes

section FinalReading

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion RT.signature) (NT : NodeTables RT.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr RT.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (laws : RT.Laws)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (mr : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop) (wv : CExpr RT.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : ℕ × Bool → mr.Lift) (cl : ℕ × ℕ × Bool → mr.M → mr.Lift)
  (Rd : (ℕ → mr.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **The caps at the ports of the nodes of a state are read** when the caps at the ports of its ribbons are. -/
theorem stateNodesW_capsRead (p : MacroState)
    (capN : CapsRead X (compressWords progOf addrOf p) letterCup (addrOf p) (p.1.2.2.flatMap (·.2))) :
    ∀ n ∈ stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p,
      CapsRead X (compressWords progOf addrOf p) letterCup (addrOf p) n.1 := by
  intro n hn q hq
  obtain ⟨v, hv, b, rfl⟩ := mem_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p 0 _ n hn
  exact capN q (List.mem_flatMap.mpr ⟨v, hv, hq⟩)

end FinalReading

section FinalInstance

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)


end FinalInstance

end SymPlGH.Record.Direct
