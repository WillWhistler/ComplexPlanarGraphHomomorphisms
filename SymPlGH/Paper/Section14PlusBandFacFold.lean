module

public import SymPlGH.Paper.Section14PlusBandFacRootAll
public import SymPlGH.Paper.Section14PlusWrapCrossNilHval
public import SymPlGH.Paper.Section14PlusTablePairCode
public import SymPlGH.Paper.Section14PlusWrapFamilyHwAll
public import SymPlGH.Paper.Section14PlusDirCanon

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


local notation "𝐊𝐓" => fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x
  ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)


private theorem band_named_pair (P Q : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝),
      plusTextNamedOf X P o z → plusTextNamedOf X Q o z →
      plusTextNamedOf X (fun r t zT => P r t zT ∧ Q r t zT) o z
  | none, _, hp, _ => hp
  | some ⟨_, _⟩, _, hp, hq => ⟨hp, hq⟩

set_option maxHeartbeats 4000000 in
/-- The semantic labels of a band agree with the data of its letters at each reading of the tuple. -/
def PlusWrapBandRawAt (x : Input D) (k : PlusDiscKey X) (Xs : List Letter) (da : 𝐃𝐱) (l : List (PlusWrapRawR X)) :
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
      List.Forall₂ (PlusWrapRawR.Matches X) l (bandLetterData vd Xs
        (frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r (rd x r tT).tD k zD))
        (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r (rd x r tT).tD k zD (Xs.length + vd.length + (Xs.length - 1 - m))))
        ((𝐒𝐃) Xs (dropReads (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) ed) k.2.2.1
          (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
            (fun m => frZ r (rd x r tT).tD k zD (Xs.length + vd.length + (Xs.length - 1 - m))))
          ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed
            (plusBandQ X r (ws := runWs X Cp r) (c := (rd x r tT).c) Xs o) (lab zD))))))
    (plusFoldText X H.concrete x)

local notation "𝐢" => plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps) ω
local notation "𝐬" => ((𝐋' x)[t]).2.2

set_option maxHeartbeats 20000000 in
/-- Both row conditions of the band table at an entry of the fold, including tuples with no named labels. -/
theorem plusWrapBand_fac_close (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {Xs : List Letter} {da : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da)
    {ω : 𝐎} (hω : ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x da (((𝐋' x)[t]).2.1 ++ wrapSteps))
    {nR nP : ℕ} (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
    (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hdir : Set.range (plusDirCanonP X Cf finite N) ⊆ Set.range dirs) (hzero : 0 ∈ Set.range dirs)
    (l : List (PlusWrapRawR X)) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hz : plusFoldDom X H.concrete words x z)
    (hW : PlusWrapBandSlotsAt X H frZ s₁ x ((𝐋' x)[t]) Xs da ω z)
    (hraw : PlusWrapBandRawAt X H frZ s₁ x ((𝐋' x)[t]) Xs da l z) :
    (∀ g, tops g = 𝐊𝐓 x (𝐢) z → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) l (𝐬)) (𝐕 x (𝐢) z)) ∧
    ∀ g, tops g = 𝐊𝐓 x (𝐢) z → ∀ j < l.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) l (𝐬)).drop j) (𝐕 x (𝐢) z)) ∈ Set.range dirs := by
  obtain ⟨hlt, hi⟩ := plusWrap_inner_get' X H x ht hk hω
  rcases hn : plusFoldNames X H.concrete x z with _ | ℓ
  · have h0 : ∀ t', 𝐕 x t' z = 0 := fun t' => by
      unfold plusGateVal
      rw [hn]
    rw [h0, h0]
    refine ⟨fun g _ => ⟨1, one_ne_zero, by rw [map_zero, smul_zero]⟩, ?_⟩
    intro g _ j _
    rw [map_zero, lineDir_zero]
    exact hzero
  rw [plusWrap_gateVal_entry X H words frZ dfl s₁ ht hn, plusWrap_gateVal_entry X H words frZ dfl s₁ hlt hn]
  have hK : ∀ t' (ht' : t' < (𝐋' x).length), 𝐊𝐓 x t' z = plusTextPermOf X (fun r t k ℓ => plusRootTopOn X frZ dfl r
      (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words)) (plusFoldText X H.concrete x) ((𝐋' x)[t']) ℓ := by
    intro t' ht'
    show plusKeyTopAt X frZ dfl H.concrete rd x _ z (words := words) = _
    rw [plusKeyTopAt_of_names X frZ dfl H.concrete rd x _ z hn, List.getD_eq_getElem _ _ ht']
  rw [hK _ hlt, hi]
  unfold PlusWrapBandSlotsAt at hW
  unfold PlusWrapBandRawAt at hraw
  have hWz := band_named_pair X _ _ _ z hW hraw
  obtain ⟨r, tT, hx₀, zT, ℓT, hinvT, hlab, hG, heq, heqT⟩ :=
    plusWrapText_of_names₂ X H words _ (plusRootReadVal X frZ dfl rd x (words := words))
      (fun r t k ℓ => plusRootTopOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words)) x hz hn hWz
  rw [heq, heq, heqT]
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r tT hx₀ zT ℓT hinvT hlab
  have hs := hG.1 ℓT hlab zD hzD hdD
  have hr := hG.2 ℓT hlab zD hzD hdD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  exact plusRootRead_band_fac_all X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd
    (hmem _ (List.getElem_mem ht)) hk hzD hdD ω.1 ω.2 hs dirs tops Cf finite N hdir l hr


end SymPlGH.Paper.Section14Record
