module

public import SymPlGH.Paper.Section14PlusBandFacMatch
public import SymPlGH.Paper.Section14PlusWrapRightTrans
public import SymPlGH.Paper.Section14PlusC1BandCupOwn

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


open SymPlGH.Complexity.TM2ThreadedListFold
local notation "𝐒𝐞" => plusSeamFrZ X (Cp := Cp)
variable (words : List GroupWordNode)
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
      ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x


local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := plusTD_laws X (routeTyping X) (concExtra X))
  (mat := routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K)) (A := plusTwist X (routeTyping X) (concExtra X))
  (𝐓𝐋𝐔) (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)

set_option maxHeartbeats 4000000 in
/-- The word of the expanded inner disc at a band entry is the word of its front. -/
theorem plusBand_front_at_entry {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {Xs : List Letter} {da : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
      (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd)) :
    vd = (da.front (𝐊 r)).map (𝐥𝐨) := by
  obtain ⟨hp, hv, hd, -⟩ := plusSeamListKey_facts X H h (List.getElem_mem ht)
  rw [hk] at hv hd
  have hs : ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊 r)).sub wrapSteps = some (da.term (𝐊 r)) := by
    simp [Disc.term, Term.sub, wrapSteps]
  obtain ⟨_, _, h₀⟩ := expandVars_at_disc hp (partsDen_at_sub hd hs) hv.1
  exact congrArg (fun y => y.1.2.1) (Option.some.inj (he.symm.trans h₀))

include dfl in
set_option maxHeartbeats 12000000 in
/-- The selected word and inside lift of the text give the labels of the band at the root with seams. -/
theorem plusBandLabelsAt_of_table (hmc : H.concrete.pieces.MapCosts)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {Xs : List Letter} {da : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    {Yn : ℕ} {u : List (ℕ × ℕ) × ℕ}
    (hen : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, u))
    {κ : Equiv.Perm (ClassVariant D DL DR C)}
    (hκ : κ = wordPerm (𝐓𝐋𝐔).σ ((da.front (𝐊 r)).map (𝐥𝐨)))
    (l : List (PlusWrapRawR X)) {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝}
    (hz : plusFoldDom X H.concrete words x z)
    (htext : plusTextNamedOf X (fun r tT zT =>
      ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Xs da Yn u fv ∧
        l = WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X)
          (plusWrapSel X Xs (frontOfNums (Xs.map fun y => 𝐥𝐨 (dualLetter y))
            (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
              (Xs.length + (da.front (𝐊 r)).length + (Xs.length - 1 - m))))) κ)
      (plusFoldText X H.concrete x) z) :
    PlusBandLabelsAt X H (𝐒𝐞) s₁ x ((𝐋' x)[t]) Xs da l z := by
  obtain ⟨wlP, htl, hown⟩ := plusWrapCupLetter_exists X H hmc
  unfold PlusBandLabelsAt
  refine plusTextNamedOf_mono_dom X words _ _ (plusFoldText X H.concrete x) z hz (fun r' tT hx zT hzT hG => ?_) htext
  obtain rfl := plusFoldText_record X H h hx
  obtain ⟨fv, hfv, hl⟩ := hG
  intro ℓT hlab zD hzD _ vd ed pd lab W o he _
  have heq := plusWrap_htransR X H words s₁ (fun r t => dfl r t.toOn) wlP htl hown
    x r' root h t ht Xs da hk Yn u hen tT hx zT hzT fv hfv ℓT hlab zD hzD vd ed pd he
  unfold plusCrossLabels
  rw [heq, plusBand_front_at_entry X H h ht hk he, ← hκ]
  exact hl

private theorem band_labels_nil {G : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop}
    (hG : ∀ r t z, G r t z) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)), o.isSome → ∀ z, plusTextNamedOf X G o z
  | some ⟨r, t⟩, _, z => hG r t z

set_option maxHeartbeats 4000000 in
theorem plusBandLabelsAt_nil {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (k : PlusDiscKey X) (da : 𝐃𝐱)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    PlusBandLabelsAt X H (𝐒𝐞) s₁ x k [] da [] z := by
  have ho : (plusFoldText X H.concrete x).isSome := by rw [plusFoldText_isSome, h]; rfl
  unfold PlusBandLabelsAt
  refine band_labels_nil X ?_ _ ho z
  intros
  rfl


end SymPlGH.Paper.Section14Record
