module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn

/-!
# The readers at the front variables of the keys, at a closed text (proof of Lemma 14.36)

As the keys of `Section14PlusDiscFrontVarsKeys`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression
`c` over the program of the record: `plusFrontVarsKindsOn_iff` (`PlusFrontVarsKindsOn` is `FrontKinds` at the closed
expression of the text) and `plusFrontVarsKindsOn_keys` (the readers at the front variables of every key are the letters
of the front of its disc at their lifts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)

section Keys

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

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

/-- **`PlusFrontVarsKindsOn` is `FrontKinds` at the closed expression of the text**, read at the lift `1`. -/
theorem plusFrontVarsKindsOn_iff (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (ρ : Equiv.Perm 𝐕) :
    ∀ (ls : List (Fin (𝐔).letters)) (fv : List ℕ),
      PlusFrontVarsKindsOn X r₀ t ρ ls fv ↔ FrontKinds (𝐓𝐋𝐔) t.E 1 ρ ls fv
  | [], _ => Iff.rfl
  | b :: w, fv => by
      simp only [PlusFrontVarsKindsOn, FrontKinds]
      rw [plusFrontVarsKindsOn_iff r₀ t ρ w fv.tail]

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

set_option maxHeartbeats 4000000 in
/-- **The readers at the front variables of every key are the letters of the front of its disc at their lifts**
(Lemmas 13.17, 14.44, in the proof of Lemma 14.36): for a valid disc of parts `Δ` with empty front, whose parts denote
values and whose pairings are closings or rotations, with its term expanded to the closed expression of the text, every
key of the list of the fold satisfies `PlusFrontVarsKindsOn` at its lift, the letters of the front of its disc, and its
front variables. -/
theorem plusFrontVarsKindsOn_keys (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE)
    (leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps))
    {k : PlusDiscKey X}
    (hk : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))))) :
    PlusFrontVarsKindsOn X r₀ t k.2.2.1 ((k.1.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf)
      (plusKeyFrontVars X r₀ t.E leaf Δ k.2.1) := by
  subst hws
  obtain ⟨δ, p, ω⟩ := k
  have hmem := (mem_plusDiscList.mp hk).1
  have hoff := (plusKey_reached_offset X _ hk).2
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w =
      some (readCap (plusLo X (routeTyping X) (concExtra X))
        (letterCapOf (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  have hc := plusCapKinds (concreteCat X) r₀.program (𝐡𝐝) hcap (𝐓𝐋𝐔)
    (fun a => routeLifted_σ_lo_dual (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
      (tablePerm_dual D DL DR C X.fixed X.finite) a) h hv hd hp hR 1
  have hk' := frontVarsAt_kinds (𝐓𝐋𝐔) t.E 1 (𝐊 r₀) (plusX X (routeTyping X) (concExtra X)).letterOf leaf _ Δ hv
    hfront hc hmem
  rw [plusFrontVarsKindsOn_iff]
  have hρ : plusRho (𝐊 r₀) (𝐓𝐋𝐔).σ (plusX X (routeTyping X) (concExtra X)).letterOf (Δ.term (𝐊 r₀)) 1 p = ω.1 := by
    rw [hoff]; exact mul_one _
  rw [← hρ]
  exact hk'

end Keys

end SymPlGH.Paper.Section14Record
