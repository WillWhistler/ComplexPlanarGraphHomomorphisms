module

public import SymPlGH.Even.Direct.NodeDecoMembers

/-!
# The nodes of a terminal state with the decorations of their ports as members

Lemmas 14.34, 14.36 and 14.37. The members of the runs of a node
are the decorations of the segments of its ports relative to the node, every entering run its own frame, or the unit
at a read run (`nodePortsDeco`). An instrumented state in order stays in order when its members are replaced by
members of the same values (`elimStateOK_ports_congr`): the nodes of a terminal state, in order with the members
threaded through their recipes (`nodes_stateOK`), are in order with the decorations, which the recipes thread
(`nodes_stateOK_deco`). A node is ranked with the decorations when the decoration of a leaving segment is the frame of
the entering run of its strand, of smaller rank (`nodes_rank_deco`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Members of the same values -/

section Congr

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool))
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end Congr

/-! ## The nodes of a state -/

section DecoNodes

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (rdOf : MacroState → ℕ × Bool → List Bool)

/-- **The members of the runs of a node from the decorations** (Lemma 14.34): every entering run is its own
frame, or the unit at a read run (`rdOf`); every other run carries the decoration of its segment relative to the
node. -/
def nodePortsDeco (p : MacroState) (v : MacroVertex) : List (List AccTerm) :=
  enterFrames (portSegsAt (segsAt p) (addrOf p)) (rdOf p) 0 v.2 (runsDeco (segsAt p) (addrOf p) (memOf p v) v.2)

/-- **The members of the read cups and tables of a node**: those of its recipe read off the decorations. -/
def cwDecoOf (p : MacroState) (v : MacroVertex) : ℕ → List AccTerm :=
  match v.1 with
  | .inl _ => fun _ => []
  | .inr recipe => cwAt NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p)
      (segsAt p) (memOf p v) recipe 0

/-- **The members of the occurrence outputs of a node**: those of its recipe read off the decorations. -/
def cvDecoOf (p : MacroState) (v : MacroVertex) : ℕ → List AccTerm :=
  match v.1 with
  | .inl _ => fun _ => []
  | .inr recipe => cvAt NT (compressWords progOf addrOf p) (raOf p) (cutsAtOf p)
      (segsAt p) (memOf p v) recipe 0

variable (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ)

/-- **The nodes of a terminal state are ranked with the decorations** (Lemma 14.34): every entering run is its
own frame, or the unit at a read run, and the frames of the decoration of a leaving segment are entering runs of smaller
rank (the passage rule of the stored segments). -/
theorem nodes_rank_deco (p : MacroState)
    (hsegsOf : ∀ e, segsOf p e = segPairs (segsAt p (addrOf p e)))
    (hent : ∀ q, entOf p q = (portSegsAt (segsAt p) (addrOf p) q).map fun s => !s.2.2.1)
    (hpass : ∀ v ∈ p.1.2.2, ∀ (k : ℕ) (q : ℕ × Bool), v.2[k]? = some q → ∀ (i : ℕ) s,
      (portSegsAt (segsAt p) (addrOf p) q)[i]? = some s →
      s.2.2.1 = true → ∀ j ∈ AccTerm.frames (memOf p v s), ∃ k' q' i', v.2[k']? = some q' ∧
        i' < (segsOf p q'.1).length ∧ j = runIndex (segsOf p) v.2 k' i' ∧ (entOf p q').getD i' false = true ∧
          rr p q' i' < rr p q i) :
    ∀ v ∈ p.1.2.2, NodeRankAbsR (entOf p) (rr p) (segsOf p) (rdOf p) v.2
      (nodePortsDeco addrOf segsAt memOf rdOf p v) := by
  intro v hv
  have hlen : ∀ q : ℕ × Bool, (segsOf p q.1).length = (portSegsAt (segsAt p) (addrOf p) q).length := by
    intro q
    rw [hsegsOf, length_portSegsAt]
    simp [segPairs]
  refine nodeRank_enterFrames (entOf p) (rr p) (segsOf p) (portSegsAt (segsAt p) (addrOf p)) (rdOf p) v.2 _ hent hlen
    (forall₂_runsDeco (segsAt p) (addrOf p) (memOf p v) v.2) fun k q hq i hi hl j hj => ?_
  have hi' : i < (portSegsAt (segsAt p) (addrOf p) q).length := by rw [← hlen]; exact hi
  obtain ⟨s, hs⟩ : ∃ s, (portSegsAt (segsAt p) (addrOf p) q)[i]? = some s := ⟨_, List.getElem?_eq_getElem hi'⟩
  have hd : s.2.2.1 = true := by
    rw [hent, List.getD_eq_getElem?_getD, List.getElem?_map, hs] at hl
    simpa using hl
  rw [runsDeco_getD (segsAt p) (addrOf p) (memOf p v) hq hs] at hj
  exact hpass v hv k q hq i s hs hd j hj

variable (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R) (sm : Fin R.letters → Bool)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end DecoNodes

end SymPlGH.Record.Direct
