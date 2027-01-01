module

public import SymPlGH.Paper.Section14PlusColourKeyDiscOn
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn

/-!
# The discs of the keys with the colour summands summed, at their front variables, at a closed text (Lemma 14.36)

As `plusKeyDiscSum_facts_frontVars` of `Section14PlusColourKeyDisc`, at a closed text `t : ClosedTextOn X ws c` of any
compressed expression `c`: the facts of the disc of every key of the list of the fold with the colour summands summed
and its front numbers at its front variables (`plusKeyDiscSumOn_facts_frontVars`), for any valid disc whose listed discs
have fronts of old letters (`plusKeyDiscSumOn_facts_frontVars_partsAt`: for the disc of a node).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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


/-! ## The data of a disc with the colour readers replaced -/


variable {words : List GroupWordNode}
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text with the colour summands summed**
(Lemma 14.36, with Lemmas 13.17, 14.43, 14.47, 14.50, 14.55): as `plusKeyDiscZOn_facts_frontVars`, at the discs with the
readers at the colour turns `cq` replaced by identities. -/
theorem plusKeyDiscSumOn_facts_frontVars
    (fv : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c → PlusDiscKey X →
      List ℕ)
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hold : ∀ e ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
        (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))),
      ∀ a ∈ e.1.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hkinds : PlusFrontVarsKindsOn X r₀ t k.2.2.1
      ((k.1.front (plusKinds (concreteCat X) r₀.program)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (fv r₀ t k)) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscSumOn X (plusRouteHidOn X)
        (fun r₀ {_ _} t k => plusFrontVarNumsOn X r₀ t (plusRouteHidOn X r₀ t) (fv r₀ t k))
        dfl cq r₀ t k (words := words)).Facts N := by
  have holdk := hold k hk
  obtain ⟨δ, p, ω⟩ := k
  have hfam := mem_family_of_mem_plusDiscList hk
  obtain ⟨hsub, hvδ⟩ := Disc.family_sub (plusKinds (concreteCat X) r₀.program) Δ hv _ hfam
  obtain ⟨hreach, hoff⟩ := plusKey_reached_offset X _ hk
  have hdδ := partsDen_at_sub hdΔ hsub
  have hex := plusDiscAtDataOn_exists X r₀ t (δ, p, ω) (plusRouteHidOn X r₀ t)
    (Δ.term (plusKinds (concreteCat X) r₀.program)) hR hsub hws
  refine ⟨hex, plusKeyDiscSumOn_facts X (plusRouteHidOn X) _ dfl cq r₀ t (δ, p, ω) hex N
    (plusRouteHidOn_named X r₀ t (dfl r₀ t)) hreach
    (plusKey_lift_eq_on X hws (plusRouteHidOn X r₀ t) h hR hdΔ
      (Disc.term_typed (plusKinds (concreteCat X) r₀.program) Δ hv).1 hsub hoff)
    (plusKey_port_le_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ (hN _ hfam)) ?_ ?_⟩
  · intro d hd tw htw y hy
    obtain ⟨l', a, ha, hya⟩ := mem_selWord_lo (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) _ _ y hy
    rw [htw, (plusKey_port_front_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ _ hd).2] at ha
    rw [hya]
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l' a
      (plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun m hm => hm) holdk a ha)
  · intro d hd
    rw [(plusKey_port_front_on X hws (plusRouteHidOn X r₀ t) h hdδ hvδ d hd).2]
    exact plusReadsNamedOn_frontVars X r₀ t (plusRouteHidOn X r₀ t) (dfl r₀ t)
      (plusRouteHidOn_named X r₀ t (dfl r₀ t)) ω.1 _ _ hkinds

set_option maxHeartbeats 4000000 in
/-- **The facts of the disc of every key of the list of the fold at a closed text with the colour summands summed, for
the disc of a node** (Lemma 14.36): `plusKeyDiscSumOn_facts_frontVars` when `Δ` is the disc of a node `i` of the
record with a front of old letters. -/
theorem plusKeyDiscSumOn_facts_frontVars_partsAt
    (fv : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → ClosedTextOn X ws c → PlusDiscKey X →
      List ℕ)
    (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature) {kit : RecordKit}
    {i : ℕ} (hi : i < r₀.exprs.length) (hwt : r₀.WellTyped kit) (hwo : (concreteCat X).WiresOld)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hΔ : (Record.partsAt (concreteCat X) leg kit r₀ i).disc = some Δ)
    (hv : Δ.Valid (plusKinds (concreteCat X) r₀.program))
    (hf : ∀ a ∈ Δ.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (hdΔ : PartsDen (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program)))
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) r₀.program))) = some (⟨[], [], t.E⟩, t.ps))
    {N : ℕ} (hN : ∀ e ∈ Δ.family, e.1.port.length ≤ N) {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ (readCapLeaf fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
      (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (plusKinds (concreteCat X) r₀.program)))))
    (hkinds : PlusFrontVarsKindsOn X r₀ t k.2.2.1
      ((k.1.front (plusKinds (concreteCat X) r₀.program)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (fv r₀ t k)) :
    (∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusRouteHidOn X r₀ t) k) ∧
      (plusKeyDiscSumOn X (plusRouteHidOn X)
        (fun r₀ {_ _} t k => plusFrontVarNumsOn X r₀ t (plusRouteHidOn X r₀ t) (fv r₀ t k))
        dfl cq r₀ t k (words := words)).Facts N :=
  plusKeyDiscSumOn_facts_frontVars X dfl cq fv r₀ t hws h hv
    (fun _ he => (partsAt_plusDiscList_old (concreteCat X) leg hwo hwt hi hΔ hv hf he).1) hdΔ hR hN hk hkinds

end SymPlGH.Paper.Section14Record
