module

public import SymPlGH.Paper.Section14PlusWrapBandKeyTop

/-!
# The top label of the key of a wrap by a band is that of the key of the wrapped disc (proof of Lemma 14.36, Rule 2)

At a key of a wrap by a band standing in the closed expression of a text, with the colour summands summed, the top
label at the labels a tuple of `Inv` names is the top label of the key of the wrapped disc at the position followed by
`wrapSteps`, at any lift and station (`plusKeyDiscSumOn_band_top`): the top labels `keyTop` of the codes of a wrap and
of its wrapped disc agree (Rule 2, `top_bandNext` along the band).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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
/-- The read cups of the letters. -/
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
/-- The offset of the wrapped disc of a band. -/
local notation "𝐨𝐟𝐟" Xs => bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)


set_option maxHeartbeats 8000000 in
/-- **The top label of the key of a wrap by a band is the top label of the key of the wrapped disc** (Rule 2, Lemma
14.51): at a key `kw` whose disc stands in the closed expression of the text as the expansion `plusBandX Xs ed` of the
wrap (with labels `lab`, exterior word `W`, coordinate `o`), where the compressed expression is the flattened wrap, the
labelling of the root being decorated (its hidden readers named), the top label of `kw` at the labels a tuple of `Inv`
names is that of the key of the wrapped disc `da` at the position followed by `wrapSteps`, at any lift and station. -/
theorem plusKeyDiscSumOn_band_top (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (hh : PlusHiddenNamed ws t.hE words (dfl r₀ t) (hid r₀ t)) (kw : PlusDiscKey X) (Xs : List Letter) (da : 𝐃)
    {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) {pd pw : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (W : List (Fin (𝐔).letters)) (o : ℕ)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
    (hwv : (⟨[], _, plusBandX X (routeTyping X) (concExtra X) Xs ed, pw, W, o, lab⟩ : PlusDiscAtDataOn X r₀ t).Valid
      (hid r₀ t) kw)
    (hp : compressedSub c kw.2.1 =
      some (flatten (concreteCat X) r₀.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊 r₀))))
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) {z : t.Tuple} {ℓ : PlusTextLabOn t}
    (hzI : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    (hz : plusLab ws t.hE z = some ℓ) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t kw (words := words)).top ℓ =
      (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (da, kw.2.1 ++ wrapSteps, ς, c₂) (words := words)).top ℓ := by
  have hexw : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) kw := ⟨_, hwv⟩
  let di : PlusDiscAtDataOn X r₀ t :=
    ⟨[], vd, ed, pd, ([] ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs) ++ W, (𝐨𝐟𝐟 Xs) + o,
      fun z => bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐫𝐜) Xs ed (lab z)⟩
  have hdi : di.Valid (hid r₀ t) (da, kw.2.1 ++ wrapSteps, ς, c₂) := by
    refine ⟨he, ?_⟩
    have h := (bandInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ (𝐫𝐜) Xs ed lab (leftLift (𝐓𝐋𝐔).σ W 1)).trans hwv.2
    rw [h.lift] at h
    exact h
  have hexi : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, kw.2.1 ++ wrapSteps, ς, c₂) := ⟨di, hdi⟩
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl cq hexw hz, plusKeyDiscSumOn_top_of X hid frZ dfl cq hexi hz,
    plusDiscAt_valid_unique_on X hexw.choose_spec hwv, plusDiscAt_valid_unique_on X hexi.choose_spec hdi]
  exact plusBand_wrap_top X hh z hzI hp hwv.2

end SymPlGH.Paper.Section14Record
