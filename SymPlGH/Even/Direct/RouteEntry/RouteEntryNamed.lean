module

public import SymPlGH.Even.Direct.Route.RouteShapeAtRoute
public import SymPlGH.Even.Direct.Route.RouteEnvWalks
public import SymPlGH.Even.Direct.Route.RouteFamData

/-!
# The node words read by the island cores of the walk of the route carry the names of the datum

Lemmas 14.36 and 14.37 (the island probes read the node words of the cores on letters
of the datum), Lemma 14.37 (access to the word program: the compilation reads the words only at the ports of its
expression), Lemma 14.34, at the expression of an entry of the walk of the route at an
input over its compressed program.

At the respelled final state of the replay the ribbon words are old and the owners read words of old letters and of
the letters of the strands, names of the key data; every port of the expression of the walk sits at an address of the
compressed program carrying such a word (`routeEntry_named`, from `routeExpr_addrsIn_named` at the final state). So
every token of the local coupons, the leaves and the strip coupons reached from the root reads node words on the names
(`routeEntry_hnLoc`, `routeEntry_hnLeaf`, `routeEntry_hnStrip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false
set_option hygiene false

attribute [local irreducible] routeFamPf routeFamCf CExpr.AddrsIn

/-- The final states of the replay of the design of the route. -/
local notation "𝐩" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
/-- The readers of the letters of the route are positive. -/
local notation "𝐡𝐩" => routeReaders_pos X (routeML X)
/-- The table pieces of the letters of the route. -/
local notation "𝐓𝐏" => letterSrcTablePieces (transportLabel := (routeTable X (routeTyping X)).transportLabel)
  (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (routeTableSide X).NT.listOne
/-- The compressed programs of the walks. -/
local notation "𝐏𝐟" => routeFamPf X 𝐩 𝐡𝐩 (fun _ => 𝐓𝐏) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
  (routeEnvS X d Cp finite)
/-- The expressions of the walks. -/
local notation "𝐜𝐟" => routeFamCf X 𝐩 𝐡𝐩 (routeEnvS X d Cp finite)
/-- The names of the key data of the route. -/
local notation "NMS" => (routeKeyData X (routeTyping X)).names

/-- **Every port of the expression of the walk of the route sits at an address of its compressed program carrying a
word on the names of the key data** (Lemmas 14.36 and 14.37): `routeExpr_addrsIn_named` at the final state of the
replay, with the keys of the walk (`routeEnvS_ok`) and the pieces of the cut graph as the shared positions. -/
theorem routeEntry_named (x : Input D) :
    CExpr.AddrsIn (NamedW NMS (eraseDecorated (𝐏𝐟 x))) (𝐜𝐟 x) := by
  have hT := routeFinal_terminal X d Cp finite x
  have hpr := routeFinal_probes X d Cp finite x
  have hty := routeFinal_typed X d Cp finite x
  have hl := routeFinal_ownerLabels X d Cp finite x
  have hLC := routeFinal_labelComponents X d Cp finite x
  have hS := routeEnvS_ok X d Cp finite x hT hpr hty hl
  generalize hp : ((routeDesignAt X d Cp finite).replay.run x).1 = p at hT hpr hty hl hLC hS
  have h := routeExpr_addrsIn_named X hT hpr hty hl hLC 𝐡𝐩 hS
    (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) 𝐡𝐩
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (respellState p) 𝐓𝐏 (routeEnvSs X d Cp finite x) (routeEnvRd X d Cp finite x)).build
  subst hp
  kernel_exact h

/-- **The local coupons of the island cores of the walk read node words on the names** (the field `hnLoc`). -/
theorem routeEntry_hnLoc (x : Input D) (closeL localL : ℕ → Bool) :
    ∀ (f g : CExpr (routeRd X).signature) q v, EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f g) q v →
      isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, TokNamed NMS (eraseDecorated (𝐏𝐟 x)) t := by
  kernel_exact tokNamed_addrs_local (routeEntry_named X d Cp finite x) closeL localL

/-- **The leaves of the island cores of the walk read node words on the names** (the field `hnLeaf`). -/
theorem routeEntry_hnLeaf (x : Input D) (leafL : ℕ → Bool) :
    ∀ (s : CExpr (routeRd X).signature) q v, EvenProg.SubAt (𝐜𝐟 x) 0 0 s q v → isLeafC leafL s = true →
      ∀ t ∈ s.tokens, TokNamed NMS (eraseDecorated (𝐏𝐟 x)) t := by
  kernel_exact tokNamed_addrs_leaf (routeEntry_named X d Cp finite x) leafL

/-- **The strip coupons of the island cores of the walk read node words on the names** (the field `hnStrip`). -/
theorem routeEntry_hnStrip (x : Input D) (stripL : ℕ → Bool) :
    ∀ (f : CExpr (routeRd X).signature) w₁ (C : CExpr (routeRd X).signature) w₂ q v,
      EvenProg.SubAt (𝐜𝐟 x) 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ t ∈ f.tokens, TokNamed NMS (eraseDecorated (𝐏𝐟 x)) t := by
  kernel_exact tokNamed_addrs_strip (routeEntry_named X d Cp finite x) stripL

end Route

end SymPlGH.Record.Direct
