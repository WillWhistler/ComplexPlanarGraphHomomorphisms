module

public import SymPlGH.Paper.Section14PlusWrapBandCupsTop
public import SymPlGH.Paper.Section14PlusWrapBandTopDec
public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Paper.Section14PlusWrapBandInnerKeyOn
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerAtOn

/-!
# The top label of a wrap by a band is the top label of the wrapped disc (proof of Lemma 14.36, Rule 2)

At a wrap by a band standing in the closed expression of a text, the nested read cups carry the top label `1` (the
cups of the ports are free of occurrences, `plusBand_cupsTop_full`), and the labelling of the root is decorated, so the
top label of the expansion of the wrap at the labels of a tuple of `Inv` is the top label of the wrapped disc at its
labels (`plusBand_wrap_top`, through `plusDecorated_bandX_top`). At the keys: the top label of the key of the wrap is
the top label of the key of the wrapped disc at the position followed by `wrapSteps`, at any lift and station
(`plusKeyDiscSumOn_band_top`), the keys top of the codes (`keyTop`) of a wrap and of its wrapped disc agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000

local notation "𝐰𝐄" => plusBandX X (routeTyping X) (concExtra X) Xs ed

local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊))

/-- **The nested read cups of a band carry the top label `1`** at a wrap by a band standing in the closed expression,
where the compressed expression is the flattened wrap. -/
theorem plusBand_cupsTop_full {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻} (hp : compressedSub c p = some (𝐖𝐜))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    Expr.top (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs) (lab z).2.1.2.2 = 1 := by
  let K := concreteCat X
  let R := r.program
  let I := fun ys => K.idPorts R (Section14Composite.leafPorts K R ys)
  let b := flatten K R (da.term (plusKinds K R))
  let G := CExpr.tensor (CExpr.identity (S := (𝐔).signature) (K.emptyAddr R,false))
    (K.cupPorts R (Section14Composite.leafPorts K R Xs))
  rw [Disc.term, dualStr_eq] at hp
  change compressedSub c p = some (.comp G (.comp (.tensor (I Xs) (I (WordNode.dualWord Xs)))
    (.tensor (I Xs) (.tensor b (I (WordNode.dualWord Xs)))))) at hp
  have hsub : compressedSub c (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Xs)) := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) _ hp).trans ?_
    simp only [compressedSub, G]
    rfl
  have hq : DiscAt (𝐓𝐋𝐔).σ (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs) (fun z => (lab z).2.1.2.2) ρ
      (𝐰𝐄) lab [Step.compL, Step.tens_r] _ _ _ := DiscAt.compL (DiscAt.tensR (DiscAt.here _))
  have ht := (plusRootLab_topCL hsub (DiscAt.trans hq ha) z).2
  rw [← ht]
  exact topCL_occFree _ _ _ _ (plusAct_unit X (routeTyping X) (concExtra X)) _ (bandCup_free (𝐂) r.program _) _ _

/-- **The top label of a wrap by a band is the top label of the wrapped disc** at the labels of a tuple of `Inv`, at a
wrap standing in the closed expression (the labelling of the root being decorated, its hidden readers named). -/
theorem plusBand_wrap_top {r : Record} {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} {words : List GroupWordNode}
    {dflt : (s : Fin (plusLayout (le_refl _) (𝐗) ws hE words).starts) →
      Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size ((plusLayout (le_refl _) (𝐗) ws hE words).code s))}
    (hh : PlusHiddenNamed ws hE words dflt hid) (z : 𝒵) (hz : plusInv (le_refl _) (𝐗) ws hE words z)
    {p : List Step} {Xs : Word} {da : 𝔻} (hp : compressedSub c p = some (𝐖𝐜))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    Expr.top (𝐰𝐄) (lab z) = Expr.top ed (bandInner (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs ed (lab z)) :=
  plusDecorated_bandX_top (𝐫𝐜) Xs ed ρ lab
    (plusDecorated_discAt ha (plusRootLab_decorated hid hh)) hz (plusBand_cupsTop_full X z hp ha)

end SymPlGH.Paper.Section14Record
