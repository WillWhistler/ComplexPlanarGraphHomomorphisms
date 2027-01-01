module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurns

/-!
# The public chains of the public coordinates at a context of `D⁺` (Section 14.10, Lemma 14.47; Lemmas 14.37,
14.47)

At every closed record of the run of Lemma 14.23, at a context whose first filling is `D⁺`, a public turn coordinate
carried by a letter of a common subterm with no word node that is a leaf of its own on a colour run is reached from a
reader of its start variable by a chain whose move follows its value (`pubChains_concrete`, from
`publicHcoord_concrete`): the premise `hch` of `hpub_of_public`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Concrete

open SymPlGH.TwoSorted SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐐𝐗" => (plusDataKit X (routeBlocks X) (routeBanks X)).X
set_option hygiene false in
local notation "𝐭𝐝" => turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X)
  (concReaders X) (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
    (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
  (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r) (𝐃𝐩) 0

/-- **The public chains of the public coordinates at a context of `D⁺`** (Lemma 14.47; the premise `hch` of
`hpub_of_public`): at every closed record of the run of Lemma 14.23, at a context whose first filling is `D⁺` none of
whose common subterms holds a word node that is a leaf of its own on a colour run, a public coordinate `m₀` carried by
a letter of a common subterm is reached from a reader of its start variable by a chain whose move follows its value at
the names (`publicHcoord_concrete`). -/
theorem pubChains_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (a₀ : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters) (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (hlen : ps.length = (CExpr.varKinds (𝐃𝐩)).length)
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (hy : ∀ (v : ℕ) (a' : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters),
      (CExpr.varKinds (𝐃𝐩))[v]? = some (some a') →
      ∃ yv : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))), y[v]? = some yv ∧
        yv.val < (plusDataKit X (routeBlocks X) (routeBanks X)).R.readerCount a')
    (Kc : SiteCtx (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) (hL : Kc.fillL = 𝐃𝐩)
    (hnc : ∀ xl : ℕ × ℕ, Kc.OffAt 0 xl.1 → ∀ e ∈ wordNodesFrom (𝐃𝐩) 0 0, ∀ i,
      LeafTurn (R₀ := (plusDataKit X (routeBlocks X) (routeBanks X)).R) (𝐰𝐬) plusTabTurns e.2.1 e.2.2 xl i →
        ¬ Record.ColourHead (concreteCat X) (recordKit X Cp.tagPeriod) r e) :
    ∀ (xl : ℕ × ℕ) (m₀ : ℕ), Kc.OffAt 0 xl.1 → (xl, m₀) ∈ turnLetters (𝐐𝐗) (𝐰𝐬) (concCup X) plusTabTurns Kc.fillL 0 0 →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters)
        (is : Fin ((plusTDatum X (routeTyping X) (concExtra X)).readerCount xs)),
        (x₀, svOf (𝐭𝐝) m₀) ∈ varLetters Kc.fillL 0 0 ∧ LetterChainOK (𝐰𝐬) (plusPasses (𝐰𝐬)) Kc.fillL x₀ s xl ∧
        coordKind (concTL X) (outPC (concTL X) (𝐐𝐗) (𝐰𝐬)) a₀ (𝐃𝐩) ps (ps.getD (svOf (𝐭𝐝) m₀) 0) = .reader xs ∧
        (y[svOf (𝐭𝐝) m₀]?).map Fin.val = some is.val ∧
        (plusTDatum X (routeTyping X) (concExtra X)).letterSort a =
          (plusTDatum X (routeTyping X) (concExtra X)).letterSort xs ∧
        Follows (chainTransport (concTL X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
            (plusAct X (routeTyping X) (concExtra X)) (inPC (concTL X) (𝐐𝐗) (𝐰𝐬)) (outPC (concTL X) (𝐐𝐗) (𝐰𝐬))
            (𝐐𝐗) (𝐰𝐬) 1 Kc.fillL y s)
          (turnValue (Equiv.Perm (ClassVariant D DL DR C)) (plusTau X (routeTyping X) (concExtra X))
            (leafBase (Record.publicN (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r))
            (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r) (𝐭𝐝)
            (Record.publicLeaf (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y) m₀) a a' := by
  intro xl m₀ hx hm
  rw [hL] at hm ⊢
  obtain ⟨x₀, s, xs, a, a', is, h1, h2, -, h4, h5, h6, h7⟩ :=
    publicHcoord_concrete X S h lifts a₀ ps hps hlen y hy hm (hnc xl hx)
  exact ⟨x₀, s, xs, a, a', is, h1, h2, h4, h5, h6, h7⟩

end Concrete

end SymPlGH.Paper.Section14Record
