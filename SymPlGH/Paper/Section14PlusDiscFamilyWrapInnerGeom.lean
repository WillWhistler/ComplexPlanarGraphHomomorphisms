module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerAt
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The front numbers of the disc inside a wrap by one letter (Lemma 14.51, proof of Lemma 14.36)

The offset, the length of the front and the front of the inner disc of a wrap by one letter (`plusWrap1_inner_offset`,
`plusWrap1_inner_length`, `plusWrap1_inner_front`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


theorem pathOffset_wrap_inner {W A : Type} (K : Kinds W A) {n : ℕ} {H : Type} [Group H]
    (σ : Fin n → H) (lo : W → Fin n) (t : Term W A) {p : List Step} {q X : List W}
    {chi : Term W A} {d : Disc W A} (hsub : t.sub p = some ((Disc.wrap q X chi d).term K)) :
    pathOffset (termStepLift K σ lo t) (p ++ wrapSteps) =
      leftLift σ ((dualStr K X).map lo) (pathOffset (termStepLift K σ lo t) p) := by
  have hps : p ++ wrapSteps = ((p ++ [Step.compR]) ++ [Step.compR] ++ [Step.tens_r]) ++ [Step.tens_l] := by
    simp [wrapSteps]
  have hsub' : t.sub ((p ++ [Step.compR]) ++ [Step.compR] ++ [Step.tens_r] ++ [Step.tens_r]) =
      some (.ident (dualStr K X)) := by
    rw [show (p ++ [Step.compR]) ++ [Step.compR] ++ [Step.tens_r] ++ [Step.tens_r] =
      p ++ [Step.compR, Step.compR, Step.tens_r, Step.tens_r] by simp, sub_path hsub]; simp [Disc.term, Term.sub]
  have hrho : plusRho K σ lo t 1 (p ++ wrapSteps) =
      leftLift σ ((dualStr K X).map lo) (plusRho K σ lo t 1 p) := by
    rw [hps, plusRho_append_tens_l K σ lo t 1 _ hsub', plusRho_append_of_ne K σ lo t 1 _ (by decide),
      plusRho_append_of_ne K σ lo t 1 _ (by decide), plusRho_append_of_ne K σ lo t 1 _ (by decide)]
    rfl
  simpa only [plusRho, mul_one] using hrho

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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝐃𝐰" => plusWrap1EM X (routeTyping X) (concExtra X)


local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
theorem plusWrap1_inner_offset (r₀ : Record) {Δ : 𝐃} (hv : Δ.Valid (𝐊 r₀)) {leaf : 𝐃 → Bool}
    {x : Letter} {da : 𝐃} {p : List Step}
    (hm : (Disc.wrap [] [x] (.ident [x]) da, p) ∈ discPrunedFamily leaf Δ) :
    pathOffset (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))) (p ++ wrapSteps) =
      leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] (pathOffset (plusRootStepLift X r₀ (Δ.term (𝐊 r₀))) p) := by
  have hs := (Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)).1
  exact pathOffset_wrap_inner (𝐊 r₀) (𝐓𝐋𝐔).σ (𝐥𝐨) (Δ.term (𝐊 r₀))
    (q := []) (X := [x]) (chi := .ident [x]) (d := da) (p := p) hs

set_option maxHeartbeats 4000000 in
theorem plusWrap1_inner_length (r₀ : Record) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : 𝐃} (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    {leaf : 𝐃 → Bool} {x : Letter} {da : 𝐃} {p : List Step}
    (hm : (Disc.wrap [] [x] (.ident [x]) da, p) ∈ discPrunedFamily leaf Δ)
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀)
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd)) :
    vd.length = dFrontLen List.length da := by
  obtain ⟨hs,hv'⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)
  change (Δ.term (𝐊 r₀)).sub p = some ((Disc.wrap [] [x] (.ident [x]) da).term (𝐊 r₀)) at hs
  have hs' : (Δ.term (𝐊 r₀)).sub (p ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hs]; simp [Disc.term, Term.sub, wrapSteps]
  have hda := partsDen_at_sub hd hs'
  have hva : da.Valid (𝐊 r₀) := hv'.1
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hda hva
  have hx := Option.some.inj (he.symm.trans h₀)
  have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) := congrArg (fun y => y.1.2.1) hx
  rw [hvd, List.length_map, dFrontLen_length (𝐊 r₀)]

set_option maxHeartbeats 4000000 in
theorem plusWrap1_inner_front (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝐃} {leaf : 𝐃 → Bool}
    {x : Letter} {da : 𝐃} {p : List Step}
    (hm : (Disc.wrap [] [x] (.ident [x]) da, p) ∈ discPrunedFamily leaf Δ)
    (vd : List (Fin (𝐔).letters)) (hl : vd.length ≤ dFrontLen List.length da) (z : PlusTextTuple X r₀ t) :
    frontOfNums vd (plusFrontVarNums X r₀ t hidt (plusKeyFrontVars X r₀ t.E leaf Δ (p ++ wrapSteps)) z) =
      frontOfNums vd (fun m => plusFrontVarNums X r₀ t hidt (plusKeyFrontVars X r₀ t.E leaf Δ p) z (1 + m)) := by
  exact wrapInnerFront leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) t.E) Δ hm vd hl
    (plusPresNum (runWs X Cp r₀) t.hE hidt z)


end SymPlGH.Paper.Section14Record
