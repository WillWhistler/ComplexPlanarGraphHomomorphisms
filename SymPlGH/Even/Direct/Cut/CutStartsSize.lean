module

public import SymPlGH.Even.Direct.Cut.CutStartsProgram
public import SymPlGH.Even.Direct.Core.CoreWordTables

/-!
# The sizes of the listed starts and reads

Theorem 14.1 and Lemma 14.23 (every coupon
not of list `1` sits at a listed type of its label).

The starts at a coupon node are at most the bound on its ports per port, the reads at a port, and so its reset reads, at
most the strand starts (`length_readList_le`), so the listed starts are at most the bound plus the strand starts per
port, with the cuts and the legs (`length_startsList_le`). At a terminal state of the route every coupon node is old,
an old label is not of
list `1`, and a typed coupon node sits at a listed type of its label, so the ports of the coupon nodes of the respelled
state are bounded by the longest listed type of an old label (`couponBound`, `portLen_coupon_route`). At the route the
program of the starts with this bound lists the starting ends with their representatives, the reset reads given by its
program of labels (`startsProgram_route`), and their number is polynomial (`length_startsList_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (sSB)

namespace CutGraph

/-! ## Counting -/

/-- The length of `f a` is at most the length of the flat map over a list containing `a`. -/
theorem length_le_flatMap {α β : Type} {l : List α} {a : α} (h : a ∈ l) (f : α → List β) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
      rw [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)

/-! ## The sizes of the lists -/

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The bound on the ports of the coupon nodes at the route** (Theorem 14.1): the longest listed type of an old
label. -/
def couponBound : ℕ :=
  (((routeTable X (routeTyping X)).oldLabels.flatMap (routeTyping X).types).map fun t => t.2.length).foldr max 0

/-- **The ports of the coupon nodes at the route are bounded** (Theorem 14.1 and Lemma 14.34): at
the respelled terminal state a
coupon node is a node of the state, old, of a label not of list `1`, at a listed type of its label. -/
theorem portLen_coupon_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen (respellState p) q ≤ couponBound X := by
  intro v' hv' l hl q hq
  have wf := hT.wellFormed
  obtain ⟨v, hv, -, ⟨l', -, hvv⟩ | ⟨recipe, r', -, hr', -, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p wf.recipes) v' hv'
  · subst hvv
    have hold : l ∈ (routeTable X (routeTyping X)).oldLabels := by
      rcases hT.oldNodes v' hv with ⟨l0, hl0, e⟩ | ⟨r0, e, -⟩
      · rw [hl] at e
        rw [Sum.inl.inj e]
        exact hl0
      · rw [hl] at e
        exact absurd e Sum.inl_ne_inr
    have htype := typed.1 _ (mem_macroTypedCoupons_node hv hl) (routeTyping_listOne X (Or.inl hold))
    have hlen : portLen (respellState p) q = (portWord (macroWord p.1) q).length := by
      unfold portLen portWord
      rw [respellState_macroWord p wf.addresses]
      split_ifs
      · rw [length_dualWord]
      · rfl
    rw [hlen]
    refine (length_le_flatMap hq _).trans (CoreProg.WrapData.le_foldr_max ?_)
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨l, hold, htype⟩)
  · rw [hr'] at hl
    exact absurd hl Sum.inr_ne_inl

/-- **At the route the program of the starts lists the starting ends with their representatives** (Lemma 14.34): at the
respelled terminal state, with the bound of the route on the ports of the coupon nodes, the reset reads given by the
program of labels. -/
theorem startsProgram_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (nsP : Program StIn (List StrandStart) stInB (listBitEncoding sSB)) (cutsR : List ((ℕ × ℕ) × StartRep))
    (legsR : List (CEnd × StartRep)) :
    (startsProgram (couponBound X) nsP).run (respellState p, (cutsR, legsR)) =
      startsRepList (nsP.run (respellState p, (cutsR, legsR))) (respellState p) cutsR legsR :=
  startsProgram_spec (startsFacts_route X hT hprobes typed hlabels hLC).ports (portLen_coupon_route X hT typed)
    nsP cutsR legsR

end Route

end CutGraph

end SymPlGH.Record.Direct
