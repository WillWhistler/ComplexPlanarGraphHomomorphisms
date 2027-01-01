module

public import SymPlGH.Paper.Section14PlusC3FrontLook
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusDiscFrontVarsReads

/-!
# The front variables of the key of a paired disc (proof of Lemma 14.36, Rule 3 of the fold)

At a key whose disc is a pairing of a closing (or of a rotation) that is not capped, with the data of its disc at its
position, the front variables of the key of the paired disc (`plusKeyFrontVars`, at the position followed by `compL`)
are those of the key with the coordinates `closeCoords` (`rotTermCoords`) of the readers of the pairing inserted after
the letters of `Lw`, up to the length of the front of the paired disc (`plusKeyFrontVars_close_inner`,
`plusKeyFrontVars_rotate_inner`): the hypothesis on the front variables of `plusKeyDiscSum_close_pair` and
`plusKeyDiscSum_rotate_pair`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  (runWs X Cp r₀) (runText X Cp r₀)


theorem subArity_sigma_compL {u v u' v' : List (Fin (𝐔).letters)} {e : Expr (𝐔).signature u v}
    {e' : Expr (𝐔).signature u' v'} (h : (⟨u, v, e⟩ : Σ u v, Expr (𝐔).signature u v) = ⟨u', v', e'⟩) :
    subArity e [Step.compL] = subArity e' [Step.compL] := by
  cases h
  rfl

set_option maxHeartbeats 4000000 in
/-- **The front variables of the key of the disc paired by a closing** that is not capped: those of the key with the
coordinates of the readers of the cap inserted after the letters of `Lw`, up to the length of the front. -/
theorem plusKeyFrontVars_close_inner (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    (Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) {k : PlusDiscKey X}
    (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))} {qp : ℕ × Bool}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : leaf (.pairing da Lw Y Rw pp) = false) (hpp : pp.expr = .cap qp)
    {hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)} {d : PlusDiscAtData X r₀ t} (hd : d.Valid hidt k)
    {u : List (Fin (𝐔).letters)}
    (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ ((WordNode.dualWord (portWordAt (runWs X Cp r₀) qp) ++
      portWordAt (runWs X Cp r₀) qp).map 𝐥𝐨 ++ Rw.map 𝐥𝐨)))
    (hE : (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
      ⟨u, _, closeTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (runWs X Cp r₀) qp) eD⟩) :
    ∃ m, plusKeyFrontVars X r₀ t.E leaf Δ (k.2.1 ++ [Step.compL]) =
      (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1)
        (closeCoords (𝐔) 𝐥𝐨 (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (portWordAt (runWs X Cp r₀) qp) eD d.o)).take m := by
  refine ⟨dFrontLen List.length da, ?_⟩
  rw [hk] at hm
  unfold plusKeyFrontVars
  rw [frontVarsAt_pairing_inner leaf _ Δ hm hl, List.length_map]
  congr 2
  obtain ⟨ho, -⟩ := hd.2.offAt_append []
  obtain ⟨-, hs⟩ := hd.2.offAt_append [Step.compL]
  rw [List.append_nil, offAt_nil] at ho
  have hs' : subArity d.e [Step.compL] = Expr.arity eD := (subArity_sigma_compL X hE).trans (subArity_nil eD)
  simp only [plusCapV, hpp]
  unfold closeCoords
  congr 1
  funext j
  show j + (subArity t.E (k.2.1 ++ [Step.compL]) + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 4 +
    offAt t.E k.2.1) = j + (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 4 + d.o)
  rw [ho, hs, hs']
  omega

set_option maxHeartbeats 4000000 in
/-- **The front variables of the key of the disc paired by a rotation** that is not capped: those of the key with the
coordinates of the readers of the expanded pairing inserted after the letters of `Lw`, up to the length of the front. -/
theorem plusKeyFrontVars_rotate_inner (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    (Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) {k : PlusDiscKey X}
    (hm : (k.1, k.2.1) ∈ discPrunedFamily leaf Δ)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hl : leaf (.pairing da Lw Y Rw pp) = false)
    (hnc : ∀ q, pp.expr ≠ CExpr.cap q)
    {hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)} {d : PlusDiscAtData X r₀ t} (hd : d.Valid hidt k)
    {u : List (Fin (𝐔).letters)}
    (eD : Expr (𝐔).signature u (Lw.map 𝐥𝐨 ++ (rotWord (𝐔) 𝐥𝐨 (WordNode.dualWord Y) ++ Rw.map 𝐥𝐨)))
    (hE : (⟨d.u, d.v, d.e⟩ : Σ u v, Expr (𝐔).signature u v) =
      ⟨u, _, rotTermE (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (WordNode.dualWord Y) eD⟩) :
    ∃ m, plusKeyFrontVars X r₀ t.E leaf Δ (k.2.1 ++ [Step.compL]) =
      (pairFront (Lw.map 𝐥𝐨).length (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1)
        (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) (Lw.map 𝐥𝐨) (Rw.map 𝐥𝐨) (WordNode.dualWord Y) eD d.o)).take m := by
  refine ⟨dFrontLen List.length da, ?_⟩
  rw [hk] at hm
  unfold plusKeyFrontVars
  rw [frontVarsAt_pairing_inner leaf _ Δ hm hl, List.length_map]
  congr 2
  obtain ⟨ho, -⟩ := hd.2.offAt_append []
  obtain ⟨-, hs⟩ := hd.2.offAt_append [Step.compL]
  rw [List.append_nil, offAt_nil] at ho
  have hs' : subArity d.e [Step.compL] = Expr.arity eD := (subArity_sigma_compL X hE).trans (subArity_nil eD)
  simp only [plusCapV]
  unfold rotTermCoords
  congr 1
  funext j
  show j + (subArity t.E (k.2.1 ++ [Step.compL]) + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 3 +
    offAt t.E k.2.1) = j + (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature (Lw.map 𝐥𝐨)) + 3 + d.o)
  rw [ho, hs, hs']
  omega

end SymPlGH.Paper.Section14Record
