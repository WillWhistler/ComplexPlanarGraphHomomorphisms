module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerGeomOn

/-!
# The front numbers of the disc inside a wrap by a band, at a closed text (proof of Lemma 14.36, Rule 2)

At a wrap `.wrap [] Xs (.ident Xs) da` by a band of the pruned family of `Δ`, the front of the expansion of `da` has
the length of the front of `da` (`plusBand_inner_length_on`), and the numbers of the front of the disc inside, at the
position followed by `wrapSteps`, are those of the front of the wrap `|Xs|` places further
(`plusBand_inner_front_on`).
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
/-- **The front of the expansion of the disc inside a wrap by a band has the length of its front.** -/
theorem plusBand_inner_length_on (r₀ : Record) {ws : WordProgram}
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : 𝐃} (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    {leaf : 𝐃 → Bool} {Xs : List Letter} {da : 𝐃} {p : List Step}
    (hm : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily leaf Δ)
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd)) :
    vd.length = dFrontLen List.length da := by
  subst hws
  obtain ⟨hs,hv'⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)
  change (Δ.term (𝐊 r₀)).sub p = some ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊 r₀)) at hs
  have hs' : (Δ.term (𝐊 r₀)).sub (p ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hs]; simp [Disc.term, Term.sub, wrapSteps]
  have hda := partsDen_at_sub hd hs'
  have hva : da.Valid (𝐊 r₀) := hv'.1
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hda hva
  have hx := Option.some.inj (he.symm.trans h₀)
  have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) := congrArg (fun y => y.1.2.1) hx
  rw [hvd, List.length_map, dFrontLen_length (𝐊 r₀)]

set_option maxHeartbeats 4000000 in
/-- **The numbers of the front of the disc inside a wrap by a band** are those of the front of the wrap past the left
letters of the band. -/
theorem plusBand_inner_front_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝐃} {leaf : 𝐃 → Bool}
    {Xs : List Letter} {da : 𝐃} {p : List Step}
    (hm : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily leaf Δ)
    (vd : List (Fin (𝐔).letters)) (hl : vd.length ≤ dFrontLen List.length da) (z : t.Tuple) :
    frontOfNums vd (plusFrontVarNumsOn X r₀ t hidt (plusKeyFrontVars X r₀ t.E leaf Δ (p ++ wrapSteps)) z) =
      frontOfNums vd (fun m => plusFrontVarNumsOn X r₀ t hidt (plusKeyFrontVars X r₀ t.E leaf Δ p) z
        (m + Xs.length)) := by
  refine (wrapInnerFront leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) t.E) Δ hm vd hl
    (plusPresNum ws t.hE hidt z)).trans ?_
  exact congrArg (frontOfNums vd) (funext fun m => by rw [Nat.add_comm]; rfl)

end SymPlGH.Paper.Section14Record
