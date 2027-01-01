module

public import SymPlGH.Even.Direct.Cut.CutRibbonElim
public import SymPlGH.Even.Direct.Cut.CutGraphInit
public import SymPlGH.Even.Direct.Elim.ElimOwnerInLifts
public import SymPlGH.Even.Direct.Elim.ElimLifts
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.NodeCover

/-!
# The input lifts of the word nodes along the tracking elimination

Lemmas 14.22, 14.23 and 14.36, at the typed datum (Lemmas 13.25 and 14.24: in a cap, tensor or
composition the end lift computed from the outgoing word is the lift of the adjoining port).

Read a tracked node at a right lift `ρ`: every key of a word node of a vertex `v` has the input lifts there that the
word node has in the expression of `v` read at the right lift of the vertex (`KeyLiftsAt`). A rotation, read at the
right lift before it multiplied by the permutation of the word of the moved port, places the inner node after a cup and
an identity (`inLiftsC_rotNode_inner`); a cap places it first (`inLiftsC_capNode_inner`); a tensor product reads its
first factor at the left lift of the row of the second, which its expression outputs, and places the second after the
word nodes of the first. So the rotations, the tensor products and the caps keep the input lifts at the keys
(`keyLiftsAt_rot`, `keyLiftsAt_tensor`, `keyLiftsAt_cap`), and so do the elimination (`inv_eliminateC`) and its closure
(`keyLiftsAt_close`). At the tracking elimination of a terminal state, the input lifts of the compiled expression at the
lift one at a key of a word node of a vertex are those of the expression of the vertex at its right lift, the lift of
its row in the elimination (`inLiftsC_finalKt_word`). The expression of an owner is its compiled recipe followed by read
layers, which keep the input lifts and the occurrences of the recipe (`inLiftsC_nodeExprReadsC_owner`,
`leafTwAt_nodeExprReadsC_owner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The input lifts of the moves -/

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- **The inner node of a rotation has its input lifts at the left lift of the word of the rotated port**, after the
cup and the identity of the dual port. -/
theorem inLiftsC_rotNode_inner (q : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) {k : ℕ}
    (hk : k < wordCount c) :
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ (rotNode e0 addr q row c)).getD (k + 2) [] =
      (inLiftsC (inPC T X ws) (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr q) ρ) c).getD k [] := by
  have hl : k < (inLiftsC (inPC T X ws) (outPC T X ws)
      ((outPC T X ws (.identity (portAt addr q)))⁻¹ * ρ) c).length := by
    rw [length_inLiftsC, nWord_eq_wordCount]
    exact hk
  rw [show k + 2 = k + 1 + 1 from rfl]
  simp only [rotNode, rotateExpr, inLiftsC, List.append_assoc, List.cons_append, List.nil_append,
    List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ hl]
  all_goals rfl

/-- **The inner node of a cap keeps its input lifts.** -/
theorem inLiftsC_capNode_inner (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature) (ρ : H) {k : ℕ}
    (hk : k < wordCount c) :
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ (capNode e0 addr p' row c)).getD k [] =
      (inLiftsC (inPC T X ws) (outPC T X ws) ρ c).getD k [] := by
  have hl : k < (inLiftsC (inPC T X ws) (outPC T X ws) ρ c).length := by
    rw [length_inLiftsC, nWord_eq_wordCount]
    exact hk
  simp only [capNode, inLiftsC]
  rw [List.getD_append _ _ _ _ hl]

/-- **The first factor of a tensor product has its input lifts at the left lift of the output of the second.** -/
theorem inLiftsC_tensor_left (c d : CExpr R₀.signature) (ρ : H) {k : ℕ} (hk : k < wordCount c) :
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ (.tensor c d)).getD k [] =
      (inLiftsC (inPC T X ws) (outPC T X ws) (leftLift T.σ (outLettersC X ws d) ρ) c).getD k [] := by
  have hl : k < (inLiftsC (inPC T X ws) (outPC T X ws) ((outPC T X ws d)⁻¹ * ρ) c).length := by
    rw [length_inLiftsC, nWord_eq_wordCount]
    exact hk
  simp only [inLiftsC]
  rw [List.getD_append _ _ _ _ hl]
  all_goals rfl

/-- **The second factor of a tensor product keeps its input lifts**, after the word nodes of the first. -/
theorem inLiftsC_tensor_right (c d : CExpr R₀.signature) (ρ : H) (k : ℕ) :
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ (.tensor c d)).getD (k + wordCount c) [] =
      (inLiftsC (inPC T X ws) (outPC T X ws) ρ d).getD k [] := by
  have hl := length_inLiftsC (inPC T X ws) (outPC T X ws) ((outPC T X ws d)⁻¹ * ρ) c
  simp only [inLiftsC]
  rw [show k + wordCount c = (inLiftsC (inPC T X ws) (outPC T X ws) ((outPC T X ws d)⁻¹ * ρ) c).length + k by
    rw [hl, nWord_eq_wordCount]; omega, getD_append_length_add]

end Moves

/-! ## Moved ports -/

section MovedPorts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the input lifts of the word nodes.** -/
theorem inLiftsC_mapAddr : ∀ (ρ : H) (c : CExpr R₀.signature), c.PortsMoved ws ws' f →
    inLiftsC (inPC T X ws') (outPC T X ws') ρ (c.mapAddr f) = inLiftsC (inPC T X ws) (outPC T X ws) ρ c
  | ρ, .comp g h, hc => by
      show inLiftsC (inPC T X ws') (outPC T X ws') ρ (g.mapAddr f) ++
          inLiftsC (inPC T X ws') (outPC T X ws') ρ (h.mapAddr f) = _
      rw [inLiftsC_mapAddr ρ g hc.1, inLiftsC_mapAddr ρ h hc.2]
      rfl
  | ρ, .tensor g h, hc => by
      show inLiftsC (inPC T X ws') (outPC T X ws') ((outPC T X ws' (h.mapAddr f))⁻¹ * ρ) (g.mapAddr f) ++
          inLiftsC (inPC T X ws') (outPC T X ws') ρ (h.mapAddr f) = _
      rw [outPC_mapAddr T X h hc.2, inLiftsC_mapAddr _ g hc.1, inLiftsC_mapAddr ρ h hc.2]
      rfl
  | ρ, .table l s t, hc => by
      show [[permLift (inPC T X ws' ((CExpr.table l s t).mapAddr f)) ρ]] = _
      rw [inPC_mapAddr T X _ hc]
      rfl
  | ρ, .identity q, hc => by
      show [[permLift (inPC T X ws' ((CExpr.identity q).mapAddr f)) ρ]] = _
      rw [inPC_mapAddr T X _ hc]
      rfl
  | ρ, .cup q, hc => by
      show [[permLift (inPC T X ws' ((CExpr.cup q).mapAddr f)) ρ]] = _
      rw [inPC_mapAddr T X _ hc]
      rfl
  | ρ, .cap q, hc => by
      show [[permLift (inPC T X ws' ((CExpr.cap q).mapAddr f)) ρ]] = _
      rw [inPC_mapAddr T X _ hc]
      rfl
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl

end MovedPorts

/-! ## The input lifts at the keys -/

section Keys

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

/-- **A tracked node whose keys of word nodes have the input lifts `W`** at the right lift `ρ`: its expression outputs
its row, its keys are word nodes of its expression, and at every key of the word node `k` of the vertex `v` the input
lifts of the expression read at `ρ` are `W v k`. -/
structure KeyLiftsAt (W : ℕ → ℕ → List H) (ρ : H) (z : List (ℕ × Bool) × NodeKt R₀) : Prop where
  out : OutOK X ws addr z.1 (exprNodeW R₀ z.2.1)
  keys : KeysOK z.2
  lifts : ∀ t ∈ z.2.2.2.1, ∀ v k, t.2 = KeyOrigin.word v k →
    (inLiftsC (inPC T X ws) (outPC T X ws) ρ z.2.1).getD t.1 [] = W v k

variable {T X ws addr} {W : ℕ → ℕ → List H}

/-- **A rotation keeps the input lifts at the keys**, read at the right lift before it multiplied by the permutation
of the word of the moved port. -/
theorem keyLiftsAt_rot {e0 : ℕ} (empty : ws.word e0 = []) (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R₀)
    (ρ : H) (h : KeyLiftsAt T X ws addr W (leftLift T.σ (portWordLetters X ws addr q) ρ) (q :: row, x)) :
    KeyLiftsAt T X ws addr W ρ (row ++ [q], rotNodeKt e0 addr q row x) := by
  refine ⟨outOK_rot (segs := fun _ => []) (x := exprNodeW R₀ x.1) empty, keysOK_rotNodeKt e0 addr q row h.keys, ?_⟩
  intro t ht v k ho
  simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at ht
  rcases ht with (rfl | ⟨t', ht', rfl⟩) | rfl
  · simp at ho
  · show (inLiftsC (inPC T X ws) (outPC T X ws) ρ (rotNode e0 addr q row x.1)).getD (t'.1 + 2) [] = W v k
    rw [inLiftsC_rotNode_inner T X ws e0 addr q row x.1 ρ (h.keys.1 t' ht')]
    exact h.lifts t' ht' v k ho
  · simp at ho

/-- **A tensor product keeps the input lifts at the keys**: its first factor read at the left lift of the row of the
second, the keys of the second placed after the word nodes of the first. -/
theorem keyLiftsAt_tensor (x y : List (ℕ × Bool) × NodeKt R₀) (ρ : H)
    (hx : KeyLiftsAt T X ws addr W (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x)
    (hy : KeyLiftsAt T X ws addr W ρ y) :
    KeyLiftsAt T X ws addr W ρ (x.1 ++ y.1, tensorKt x.2 y.2) := by
  have hout : outLettersC X ws y.2.1 = rowWordLetters X ws addr y.1 := hy.out
  refine ⟨outOK_tensor hx.out hy.out, keysOK_tensorKt hx.keys hy.keys, ?_⟩
  intro t ht v k ho
  simp only [tensorKt, List.mem_append, List.mem_map] at ht
  rcases ht with ht | ⟨t', ht', rfl⟩
  · show (inLiftsC (inPC T X ws) (outPC T X ws) ρ (.tensor x.2.1 y.2.1)).getD t.1 [] = W v k
    rw [inLiftsC_tensor_left T X ws x.2.1 y.2.1 ρ (hx.keys.1 t ht), hout]
    exact hx.lifts t ht v k ho
  · show (inLiftsC (inPC T X ws) (outPC T X ws) ρ (.tensor x.2.1 y.2.1)).getD (t'.1 + wordCount x.2.1) [] = W v k
    rw [inLiftsC_tensor_right T X ws x.2.1 y.2.1 ρ t'.1]
    refine hy.lifts t' ht' v k ?_
    have hs : ∀ o : KeyOrigin, o.shift (CExpr.varKinds x.2.1).length = .word v k → o = .word v k := by
      intro o h'
      cases o <;> simp_all [KeyOrigin.shift]
    exact hs _ ho

/-- **A cap keeps the input lifts at the keys.** -/
theorem keyLiftsAt_cap {e0 : ℕ} (empty : ws.word e0 = []) (NT : NodeTables R₀.signature) (Dd : ReplayDeco)
    (p : MacroState) (p' : ℕ × Bool) (z : List (ℕ × Bool) × NodeKt R₀) (ρ : H)
    (h : KeyLiftsAt T X ws addr W ρ z) :
    KeyLiftsAt T X ws addr W ρ (z.1.drop 2, capNodeKt NT Dd p e0 addr p' (z.1.drop 2) z.2) := by
  refine ⟨outOK_cap (segs := fun _ => []) (ent := fun _ => []) (x := exprNodeW R₀ z.2.1) empty,
    keysOK_capNodeKt e0 addr NT Dd p p' _ h.keys, ?_⟩
  intro t ht v k ho
  simp only [capNodeKt, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · show (inLiftsC (inPC T X ws) (outPC T X ws) ρ (capNode e0 addr p' (z.1.drop 2) z.2.1)).getD t.1 [] = W v k
    rw [inLiftsC_capNode_inner T X ws e0 addr p' _ z.2.1 ρ (h.keys.1 t ht)]
    exact h.lifts t ht v k ho
  · simp at ho

/-- **The tensor product of the nodes at the end keeps the input lifts at the keys** at the right lift one, every row
empty. -/
theorem keyLiftsAt_close {e0 : ℕ} (empty : ws.word e0 = []) :
    ∀ nodes : List (List (ℕ × Bool) × NodeKt R₀), (∀ s ∈ nodes, s.1 = [] ∧ KeyLiftsAt T X ws addr W 1 s) →
      KeyLiftsAt T X ws addr W 1 ([], closeNodesKt e0 nodes)
  | [], _ => by
      refine ⟨?_, ⟨fun t ht => absurd ht List.not_mem_nil, List.nodup_nil⟩,
        fun t ht => absurd ht List.not_mem_nil⟩
      show outLettersC X ws (CExpr.identity (S := R₀.signature) (e0, false)) = rowWordLetters X ws addr []
      simp [outLettersC, portWordAt, empty, rowWordLetters, rowWord]
  | x :: rest, h => by
      obtain ⟨hx1, hx⟩ := h x List.mem_cons_self
      have hr := keyLiftsAt_close empty rest fun s hs => h s (List.mem_cons_of_mem _ hs)
      have hx' : KeyLiftsAt T X ws addr W (leftLift T.σ (rowWordLetters X ws addr ([] : List (ℕ × Bool))) 1) x := by
        simpa [rowWordLetters, rowWord] using hx
      have ht := keyLiftsAt_tensor x ([], closeNodesKt e0 rest) 1 hx' hr
      rw [hx1] at ht
      exact ht

end Keys

/-! ## The read layers of an owner -/

section Reads

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ)
  (addr : ℕ → ℕ) (row : List (ℕ × Bool))

/-- **The occurrences of a node before its read layers keep their lifts.** -/
theorem getD_occLifts_withReads (ρ : H) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    {j : ℕ}, j < (CExpr.varKinds c).length →
      (CExpr.occLifts outP ρ (withReads letter endOf e0 addr row pieces c)).getD j none =
        (CExpr.occLifts outP ρ c).getD j none
  | [], _, _, _ => rfl
  | st :: rest, c, j, hj => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      split_ifs with hin
      · rw [getD_occLifts_withReads ρ rest _ (by simp only [CExpr.varKinds, List.length_append]; omega)]
        show (CExpr.occLifts outP ρ c ++ _).getD j none = _
        rw [List.getD_append _ _ _ _ (by rw [CExpr.length_occLifts]; exact hj)]
      · exact getD_occLifts_withReads ρ rest c hj

end Reads

section Owners

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (p : MacroState) {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

/-- **The word nodes of the compiled recipe of an owner keep their input lifts in the expression of the owner.** -/
theorem inLiftsC_nodeExprReadsC_owner {v : MacroVertex} {r : Recipe} (hv : v.1 = .inr r) (ρ : H) {k : ℕ}
    (hk : k < nWord (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r)) :
    (inLiftsC (inPC TL X (Dd.words p)) (outPC TL X (Dd.words p)) ρ
        (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v)).getD k [] =
      (inLiftsC (inPC TL X (Dd.words p)) (outPC TL X (Dd.words p)) ρ
        (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r)).getD k [] := by
  have hC := nodeExprC_owner (NT := NT) (T := T) (progOf := Dd.progOf) (addrOf := Dd.addrOf) (raOf := Dd.raOf)
    (cutsAtOf := Dd.cutsAt) p v r hv
  unfold nodeExprReadsC
  rw [getD_inLiftsC_withReads _ _ _ _ _ _ _ ρ _
    (nodeExprC NT T p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) (decoCapOf NT Dd p) v)
    (by rw [hC]; exact hk), hC]

/-- **The leaves of the compiled recipe of an owner keep their twists in the expression of the owner**, at every
right lift. -/
theorem leafTwAt_nodeExprReadsC_owner {v : MacroVertex} {r : Recipe} (hv : v.1 = .inr r) (ρ : H) {j : ℕ}
    (hj : j < (CExpr.varKinds (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r)).length) :
    leafTwAt TL X (Dd.words p) (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v) ρ j =
      leafTwAt TL X (Dd.words p) (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) ρ j := by
  have hC := nodeExprC_owner (NT := NT) (T := T) (progOf := Dd.progOf) (addrOf := Dd.addrOf) (raOf := Dd.raOf)
    (cutsAtOf := Dd.cutsAt) p v r hv
  simp only [leafTwAt, nodeExprReadsC]
  rw [getD_occLifts_withReads _ _ _ _ _ _ ρ _
    (nodeExprC NT T p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) (decoCapOf NT Dd p) v)
    (by rw [hC]; exact hj), hC]

end Owners

/-! ## The tracking elimination of a state -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)

/-- **The input lifts of the word node `k` of the vertex `v`** in its expression, read at the lift of its row in the
elimination of the oracle projection of the starting nodes (the right lift of the vertex, Lemma 14.24). -/
def vertexInLifts (v k : ℕ) : List H :=
  (inLiftsC (inPC TL X (compressWords Dd.progOf Dd.addrOf p)) (outPC TL X (compressWords Dd.progOf Dd.addrOf p))
    (elimLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
      (Dd.entOf p) p.1.ribbonNames.length ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW)
      (vertexAt p v).2)
    (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v))).getD k []

/-- **The input lifts at the keys of the tracking elimination of a terminal state** (Lemmas 14.22, 14.23 and 14.36);
Lemmas 13.25 and 14.24: at a key of the word node `k` of the vertex `v`, the input lifts of the
compiled expression at the
lift one are those of the expression of the vertex at the lift of its row in the elimination, when the expressions of
the vertices output their rows. -/
theorem inLiftsC_finalKt_word (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (hout : ∀ v < p.1.2.2.length, OutOK X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (vertexAt p v).2
      (exprNodeW R (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)))) :
    ∀ off v k, (off, KeyOrigin.word v k) ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1 →
      (inLiftsC (inPC TL X (compressWords Dd.progOf Dd.addrOf p)) (outPC TL X (compressWords Dd.progOf Dd.addrOf p))
          1 (finalKt X NT T Dd hpos transportLabel coreOf rail p).1).getD off [] =
        vertexInLifts X NT T Dd hpos transportLabel coreOf rail p TL v k := by
  have hnd : ((initC X NT T Dd hpos transportLabel coreOf rail p).flatMap Prod.fst).Nodup := by
    rw [← flatMap_fst_mapSnd (fun c : NodeC R => c.2.2)]
    show (((initC X NT T Dd hpos transportLabel coreOf rail p).map projK).flatMap Prod.fst).Nodup
    rw [initC_projK, ← flatMap_fst_mapSnd Prod.fst, trackNodes_map]
    simpa [drawingNodes, List.flatMap_map] using hP
  -- the starting nodes
  have hinit : ∀ n ∈ initC X NT T Dd hpos transportLabel coreOf rail p,
      KeyLiftsAt TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
        (vertexInLifts X NT T Dd hpos transportLabel coreOf rail p TL)
        (elimLift TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.segsOf p) (Dd.progOf p).length (Dd.addrOf p)
          (Dd.entOf p) p.1.ribbonNames.length ((initC X NT T Dd hpos transportLabel coreOf rail p).map projW) n.1)
        (projK n) := by
    intro n hn
    have hK := initC_projK X NT T Dd hpos transportLabel coreOf rail p
    have hm : projK n ∈ trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
      rw [← hK]; exact List.mem_map_of_mem hn
    obtain ⟨v, hv, hnv⟩ := List.mem_map.mp hm
    have hv' : v < p.1.2.2.length := List.mem_range.mp hv
    have hrow : n.1 = (vertexAt p v).2 := (congrArg Prod.fst hnv).symm
    have hexpr : (projK n).2.1 =
        nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v) := by
      rw [← hnv]
    refine ⟨?_, ?_, ?_⟩
    · show OutOK X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) n.1 (exprNodeW R (projK n).2.1)
      rw [hrow, hexpr]
      exact hout v hv'
    · rw [← hnv]
      exact keysOK_kNodeOf X NT T Dd hpos transportLabel coreOf rail p v (vertexAt p v)
    · intro t ht v' k' ho
      have ht' : t ∈ (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map
          (fun t => (t.1, KeyOrigin.word v t.1)) := by
        rw [← hnv] at ht
        exact ht
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht'
      simp only [KeyOrigin.word.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      rw [hrow, hexpr]
      rfl
  -- the elimination and its closure
  have hall := inv_eliminateC (NT := NT) (Dd := Dd) (p := p) (segs := Dd.segsOf p) (ent := Dd.entOf p)
    (KeyLiftsAt TL X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
      (vertexInLifts X NT T Dd hpos transportLabel coreOf rail p TL))
    (fun q row x ρ h => keyLiftsAt_rot empty q row x ρ h) (fun x y ρ hx hy => keyLiftsAt_tensor x y ρ hx hy)
    (fun p' z ρ _ h => keyLiftsAt_cap empty NT Dd p p' z ρ h) p.1.ribbonNames.length _ hnd hinit
  have hrows : ∀ n ∈ runC X NT T Dd hpos transportLabel coreOf rail p, n.1 = [] := by
    intro n hn
    have hm : mapSnd Prod.fst (projW n) ∈ ((runC X NT T Dd hpos transportLabel coreOf rail p).map projW).map
        (mapSnd Prod.fst) := List.mem_map_of_mem (List.mem_map_of_mem hn)
    rw [runC, (eliminateC_proj NT Dd p _ _ _ _ _ _).1, eliminateW_map, initC_projW, stateNodesW_map] at hm
    exact rows_eliminate_terminal T p hT _ _ _ _ hm
  have hcl := keyLiftsAt_close (T := TL) (X := X) (ws := compressWords Dd.progOf Dd.addrOf p) (addr := Dd.addrOf p)
    (W := vertexInLifts X NT T Dd hpos transportLabel coreOf rail p TL) (e0 := (Dd.progOf p).length) empty
    ((runC X NT T Dd hpos transportLabel coreOf rail p).map projK)
    (fun s hs => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
      exact ⟨hrows n hn, hall n hn⟩)
  intro off v k hk
  rw [finalKt_eq] at hk ⊢
  exact hcl.lifts _ hk v k rfl

end Final

end CutGraph

end SymPlGH.Record.Direct
