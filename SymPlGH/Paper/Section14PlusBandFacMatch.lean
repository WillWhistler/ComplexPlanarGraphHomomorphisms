module

public import SymPlGH.Paper.Section14PlusBandFacFold
public import SymPlGH.Paper.Section14PlusWrapRawMatchRd
public import SymPlGH.Paper.Section14PlusKeyGatePlan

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
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐊𝐓" => fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x
  ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)


set_option maxHeartbeats 4000000 in
theorem plusBand_next_of_matches (l : List (PlusWrapRawR X)) (vd : List (Fin (𝐔).letters))
    (Xs : List Letter) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x)) × 𝐏))
    (hraw : List.Forall₂ (PlusWrapRawR.Matches X) l (bandLetterData vd Xs tL tRr ps))
    (hL : tL.length = Xs.length) (hRr : tRr.length = Xs.length) (hps : ps.length = Xs.length)
    (s : 𝐎) :
    threadNext (plusWrapLetterNextR X) l s =
      (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr s.1, bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr s.1 s.2) := by
  by_cases hne : Xs ≠ []
  · exact (threadNext_rawR X _ _ hraw s).trans (threadNext_bandLetterData _ _ Xs s.1 tL tRr s.2 ps hne hL hRr hps)

  have hem := not_not.mp hne
  subst hem
  have he : l = [] := List.eq_nil_of_length_eq_zero hraw.length_eq
  have hr : tRr = [] := List.eq_nil_of_length_eq_zero hRr
  rw [he, hr]
  rfl

set_option maxHeartbeats 16000000 in
/-- The state after matching a band gives the required inner slots, including the empty band. -/
theorem plusWrapBandSlotsAt_of_match
    {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter}
    {da : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames)
    (l : List (PlusWrapRawR X)) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hspec : PlusWrapBandRawAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da l z) :
    PlusWrapBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da
      (threadNext (plusWrapLetterNextR X) l ((𝐋' x)[t]).2.2) z := by
  unfold PlusWrapBandRawAt at hspec
  refine plusWrapBandSlotsAt_of_lift_seam_at X H s₁ ht hk hold _ z ?_
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r tT _ zT hs => ?_) z hspec
  intro ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  have hR := hs ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  have hRl := frontOfNums_length_eq (Xs.map fun x => 𝐥𝐨 (dualLetter x))
    (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - m)))
  rw [List.length_map] at hRl
  have hLl := frontOfNums_length_eq (bandLeftW (𝐥𝐨) Xs) (plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD)
  rw [bandLeftW, List.length_map] at hLl
  have hn := plusBand_next_of_matches X l vd Xs _ _ _ hR hLl hRl
    (bandStageData_length _ _ Xs _ _ _ hRl) ((𝐋' x)[t]).2.2
  rw [hn]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The semantic labels of a band agree with the table reading at each reading of the tuple. -/
def PlusBandLabelsAt (x : Input D) (k : PlusDiscKey X) (Xs : List Letter) (da : 𝐃𝐱) (l : List (PlusWrapRawR X)) :
    (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop :=
  plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
    plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
    plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
    PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
    ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
      (lab : (rd x r tT).tD.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
      (W : List (Fin (𝐔).letters)) (o : ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (da.term (𝐊 r))) = some (⟨[], vd, ed⟩, pd) →
      DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 (rd x r tT).tD.E
          (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD)) k.2.1 W o
          (leftLift (𝐓𝐋𝐔).σ W 1) →
      l = plusCrossLabels X vd Xs (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r (rd x r tT).tD k zD (Xs.length + vd.length + (Xs.length - 1 - m)))))
    (plusFoldText X H.concrete x)

set_option maxHeartbeats 12000000 in
theorem plusBandRawAt_of_labels {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length) {Xs : List Letter}
    {da : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    (l : List (PlusWrapRawR X)) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hl : PlusBandLabelsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da l z) :
    PlusWrapBandRawAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) Xs da l z := by
  unfold PlusWrapBandRawAt
  unfold PlusBandLabelsAt at hl
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r tT hx₀ zT hs => ?_) z hl
  intro ℓT hlab zD hzD hdD vd ed pd lab W o he hD
  rw [hs ℓT hlab zD hzD hdD vd ed pd lab W o he hD]
  by_cases hne : Xs ≠ []
  · exact plusWrapRaw_matches_seam X H s₁ hx₀ ht hk hne hdD vd ed pd lab W o he hD _ rfl
  have hem := not_not.mp hne
  subst hem
  exact List.Forall₂.nil

end SymPlGH.Paper.Section14Record
