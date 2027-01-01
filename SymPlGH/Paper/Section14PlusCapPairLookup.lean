module

public import SymPlGH.Paper.Section14PlusCapRotateRun
public import SymPlGH.Paper.Section14PlusCapPairCases

/-! # The cap reader of an actual row in the root entries -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run mapWithProgram mapWithProgram_run idxOfProgram
  idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)

set_option maxHeartbeats 1300000

local notation "𝐋" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The legs of the expansion. -/
local notation "rleg" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
/-- The entries of the nodes read at their own. -/
local notation "𝐄𝐱" => Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
/-- The map of the entries of the nodes read at their own. -/
local notation "𝐌𝐱" => extMapAll rotateM closeM detachedM
local notation "𝐌" => Record.letterMapD' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 𝐌𝐱 𝐜𝐃
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐨𝐫" => Record.childOff 𝐂 𝐊 r i [Step.compR, Step.compR, Step.tens_l] o
local notation "𝐏" => (concreteCat X).ports r.program c₁
local notation "𝐘" => (concreteCat X).pws r.program ps
local notation "𝐪𝐬" => Section14Composite.leafPorts 𝐂 r.program (𝐘)


local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐐" => (p ++ [Step.compR, Step.tens_r, Step.tens_l])
local notation "𝐏𝐫" => (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐄" => (Record.letterEs' 𝐂 𝐊 r 𝐋 (plusSeamCands X) 𝐄𝐱 r.rootNode 0).1
local notation "𝐕" => plusCapV 𝐂 r.program (𝐡𝐝) tD.E p (.pairing d Lw Y Rw pp)
local notation "𝐩𝐩" => (Disc.pairing d Lw Y Rw pp).term (plusKinds 𝐂 r.program)

theorem c1Cap_cover_entry {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {Q : List Step} {ℓ : ℕ × ℕ} {a b : ℕ}
    (he : ∃ e ∈ 𝐄, e.1 ++ e.2.2.1 = Q ∧ e.2.2.2 = (ℓ.1,.ext rotOneTag [ℓ.2,a,b])) :
    𝐌 ℓ = (compressedBase (𝐜𝐃) Q 0 + a, b) := by
  obtain ⟨c, hcx⟩ := c1_plusAt_root H h
  have hs : (r.plusAt 𝐂 (rleg) 𝐊 r.rootNode).isSome := by rw [hcx]; rfl
  obtain ⟨e,he,hp,hk⟩ := he
  exact LetterReadAt.one (c1_hext 𝐌𝐱) (c1_root_apart_run X H h rotateM closeM detachedM hs)
    (extMapAll_hg rotateM closeM detachedM) ⟨e,he,by rw [hp],hk⟩

theorem c1Cap_close_at_index {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (lm : ℕ × ℕ → ℕ × ℕ) {ℓ : ℕ × ℕ}
    (hv : ∃ w b a, (ℓ.1, CExpr.cap (w,b)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < 𝐂.n0 r.program ∧
      (portWordAt (𝐰) (w,b))[ℓ.2]? = some a ∧ 𝐂.isColour a = false)
    {Q : List Step} {qp : ℕ × Bool} {i : ℕ}
    (hp : compressedSub (𝐜𝐃) Q = some (.cap qp))
    (hi : i < 2 * (portWordAt (𝐰) qp).length)
    (hm : lm ℓ = (compressedBase (𝐜𝐃) Q 0,c1CapFold (portWordAt (𝐰) qp).length i)) :
    C1CapResult X S x t tD Z lm ℓ (offAt tD.E Q + (3*i+3)) := by
  refine ⟨hv, ?_⟩
  obtain ⟨w,b,a,hcap,hw,ha,hcol⟩ := hv
  let n := (portWordAt (𝐰) qp).length
  let j := c1CapFold n i
  obtain ⟨hj,hij⟩ := c1CapFold_cases hi
  have hk : n - 1 - j < n := by change j < n at hj; omega
  obtain ⟨hc₁,hc₂,ht₁,ht₂⟩ := plusCap_turn_pair X (hE := tD.hE) hp hk
  change lm ℓ = (compressedBase (𝐜𝐃) Q 0, j) at hm
  change i = n - 1 - j ∨ i = n + j at hij
  have hj' : n - 1 - (n - 1 - j) = j := by change j < n at hj; omega
  have hd : 2 * n - 1 - (n - 1 - j) = n + j := by change j < n at hj; omega
  rw [hj', ← hm] at ht₁ ht₂
  rcases hij with h₁|h₂
  · rw [h₁]
    exact c1Cap_witOnN X S h t tD Z lm (ℓ := ℓ) hcap hw ha hcol hc₁ ht₁
  · rw [h₂, ← hd]
    exact c1Cap_witOnN X S h t tD Z lm (ℓ := ℓ) hcap hw ha hcol hc₂ ht₂


local notation "𝐧" => (portWordAt (𝐰) (w,true)).length
local notation "𝐣" => c1CapFold (𝐘).length i
local notation "𝐥" => c1CapGroupLetter 𝐂 r.program ps o (𝐣)

/-- A closing with a covering row at the path of its cap. -/
theorem c1Cap_close_lookup {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {p : List Step} {d : Disc Letter (Section14Composite.Piece 𝐏𝐫)} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece 𝐏𝐫} {o i jD : ℕ}
    (hp : compressedSub (𝐜𝐃) p = some (flatten 𝐂 r.program (𝐩𝐩)))
    (hL : 𝐂.Listed Lw)
    {w : ℕ} (hq : pp.expr = .cap (w,true))
    (he : ∀ j < 𝐧, ∃ e ∈ 𝐄, e.1 ++ e.2.2.1 = 𝐐 ∧ e.2.2.2 = (o,.ext rotOneTag [j,0,j]))
    (hi : (𝐕)[i]? = some jD)
    (hv : ∀ j < 𝐧, ∃ a, (o, CExpr.cap (w,true)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < 𝐂.n0 r.program ∧
      (portWordAt (𝐰) (w,true))[j]? = some a ∧ 𝐂.isColour a = false) :
    C1CapResult X H.concrete x t tD Z (𝐌) (o,c1CapFold 𝐧 i) jD := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [c1Cap_close_length 𝐂 r.program (𝐡𝐝) hq] at hlt
  have hshift := c1Cap_plusCapV_close 𝐂 r.program (𝐡𝐝) hp tD.hE hL hq hlt
  have hj := (c1CapFold_cases hlt).1
  obtain ⟨a, hcap, hw, ha, hcol⟩ := hv _ hj
  have hm := c1Cap_cover_entry X H h tD rotateM closeM detachedM (ℓ := (o,c1CapFold 𝐧 i))
    (a := 0) (b := c1CapFold 𝐧 i) (Q := 𝐐) (he _ hj)
  rw [Nat.add_zero] at hm
  have hpc : compressedSub (𝐜𝐃) 𝐐 = some (.cap (w,true)) := by
    rw [compressedSub_append _ hp]
    simp [Disc.term, flatten, compressedSub, hq]
  rw [Option.some.inj (hi.symm.trans hshift)]
  exact c1Cap_close_at_index X H.concrete h t tD Z (𝐌) (ℓ := (o,c1CapFold 𝐧 i))
    ⟨w,true,a,hcap,hw,ha,hcol⟩ hpc hlt hm

/-- A rotation or a rotated map with a covering row at the path of its spelled cap. -/
theorem c1Cap_group_lookup {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (Z : plusTextTupleOf t.hE → Prop)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {p : List Step} {d : Disc Letter (Section14Composite.Piece 𝐏𝐫)} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece 𝐏𝐫} {o i jD : ℕ}
    (hp : compressedSub (𝐜𝐃) p = some (flatten 𝐂 r.program (𝐩𝐩)))
    (hL : 𝐂.Listed Lw)
    (hs : (∃ qp, pp.expr = CExpr.cap qp) ∨
      ((∀ qp, pp.expr ≠ CExpr.cap qp) ∧
        pp.expr = 𝐂.capPorts r.program (Section14Composite.leafPorts 𝐂 r.program (WordNode.dualWord Y)) ∧
        𝐂.Listed (WordNode.dualWord Y)))
    {ps : List (ℕ × Bool)} (hq : pp.expr = 𝐂.capPorts r.program 𝐪𝐬)
    (he : ∀ y j, capGroupIndex (portLens (𝐰) ps) o y = some j → ∃ e ∈ 𝐄, e.1 ++ e.2.2.1 = 𝐐 ∧
      e.2.2.2 = (y.1,.ext rotOneTag [y.2,capSlotBase 𝐂 r.program 𝐪𝐬 j,0]))
    (hi : (𝐕)[i]? = some jD)
    (hv : ∀ {m j : ℕ} {qp : ℕ × Bool} {z : Letter},
      (m, CExpr.cap qp) ∈ leavesFrom (𝐂.capPorts r.program ps) o →
      (portWordAt (𝐰) qp)[j]? = some z →
        (m, CExpr.cap qp) ∈ leavesFrom (𝐜𝐭) 0 ∧ qp.1 < 𝐂.n0 r.program ∧ 𝐂.isColour z = false) :
    C1CapResult X H.concrete x t tD Z (𝐌) (𝐥) jD := by
  have hY := pws_listedW 𝐂 r.program (runRecordFacts H h).wordsListed ps
  have hc : ∀ a, (𝐗).cap a = some (readCap (𝐗).letterOf (letterCapOf (𝐗).letterOf (𝐡𝐝)) a) :=
    fun a => congrArg some (wordCapAt_noRail a)
  obtain ⟨hj,hjD⟩ := c1Cap_plusCapV_lookup 𝐂 r.program (𝐡𝐝) hp tD.hE hL hc hs hq hY hi
  obtain ⟨hg, ⟨w,b⟩, a, hleaf, ha, -⟩ := c1Cap_group_leaf 𝐂 r.program ps o (𝐣) hj
  obtain ⟨hcap,hw,hcol⟩ := hv hleaf ha
  have hm := c1Cap_cover_entry X H h tD rotateM closeM detachedM (ℓ := 𝐥) (Q := 𝐐)
    (a := capSlotBase 𝐂 r.program 𝐪𝐬 (𝐣)) (b := 0) (he _ _ hg)
  have hpc : compressedSub (𝐜𝐃) 𝐐 = some (𝐂.capPorts r.program 𝐪𝐬) := by
    rw [compressedSub_append _ hp]
    simp [Disc.term, flatten, compressedSub, hq]
  obtain ⟨r₁,r₂⟩ := c1Cap_result_both X H.concrete h t tD Z (𝐌) (ℓ := 𝐥)
    ⟨w,b,a,hcap,hw,ha,hcol⟩ hY hj hpc hm
  rcases hjD with rfl|rfl
  · exact r₁
  · exact r₂


end SymPlGH.Paper.Section14Record
