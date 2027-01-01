module

public import SymPlGH.Paper.Section14PlusWrapCrossTopFold
public import SymPlGH.Paper.Section14PlusConsRead
public import SymPlGH.Paper.Section14PlusConsTop
public import SymPlGH.Paper.Section14PlusWrapCrossLabelsLink
public import SymPlGH.Paper.Section14PlusKeyXcnDone
public import SymPlGH.Paper.Section14PlusKeyTerminalRows

/-! # The factorisation slots at the selected crossing table -/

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
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X (𝐒𝐞) dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X (𝐒𝐞) dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐊𝐓" => fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (𝐒𝐞) dfl H.concrete rd x
  ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)

local notation "𝐬" => ((𝐋' x)[t]).2.2
local notation "𝐧𝐬" => threadNext (plusWrapLetterNextR X) l (𝐬)
local notation "𝐢" => plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps) (𝐧𝐬)
local notation "𝐝𝐢𝐫" => plusDirsSucc (plusDirCanonP X Cf finite N)

/-- The data of the letters read off the selected word of a string `Y` with the right numbers `tR` at the inside lift
`κ`. -/
local notation "𝐛𝐬" Y:arg tR:arg κ:arg =>
  WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Y tR) κ


attribute [local irreducible] routeKeyData plusCore plusTD

set_option maxHeartbeats 9000000 in
/-- Assemble the gate, the labels and the terminal station at the same selected front. -/
theorem plusWrap_cons_facSlots (hdomR : PlusWrapDomLink X H words s₁)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {p Xs : List Letter} {x₀ : Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {d : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d) (hp : p ≠ [])
    {Yn : ℕ} {u : List (ℕ × ℕ) × ℕ}
    (hen : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, u))
    {κ : Equiv.Perm (ClassVariant D DL DR C)}
    (hκ : κ = wordPerm (𝐓𝐋𝐔).σ ((d.front (𝐊 r)).map (𝐥𝐨)))
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} (hz : plusFoldDom X H.concrete words x z)
    (hv : 𝐕 x t z ≠ 0)
    {tR : TSel (𝐫𝐝)} (hR : tR.letters = (x₀ :: Xs).map (fun y => 𝐥𝐨 (dualLetter y)))
    (htr : plusTextNamedOf X (fun r tT zT =>
      ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r (x₀ :: Xs) d Yn u fv ∧
        tR = frontOfNums ((x₀ :: Xs).map fun y => 𝐥𝐨 (dualLetter y))
          (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
            ((x₀ :: Xs).length + (d.front (𝐊 r)).length + ((x₀ :: Xs).length - 1 - m))))
      (plusFoldText X H.concrete x) z)
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hg : tops g = 𝐊𝐓 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
      (threadNext (plusWrapLetterNextR X) (𝐛𝐬 (x₀ :: Xs) tR κ) ((𝐋' x)[t]).2.2)) z) :
    PlusWrapCrossFacSlotsAt X H words (𝐒𝐞) s₁ x ((𝐋' x)[t]) p chi d x₀ Xs tops g
      (𝐛𝐬 (x₀ :: Xs) tR κ) (threadNext (plusWrapLetterNextR X) (𝐛𝐬 (x₀ :: Xs) tR κ) ((𝐋' x)[t]).2.2) z := by
  have hsh := (plusRunList'_getElem_wrapKind_port X H.concrete (plusSeamCands X) h t ht hk).resolve_left
    (fun h => hp h.1) |>.2
  have hold := plusWrapEntry_string_old X H h ht hk
  have hnext := plusWrap_labels_next X κ (x₀ :: Xs) tR ((𝐋' x)[t]).2.2 hold hR
  have hmem := plusWrap_labels_mem X H h ht hk hold hR κ
  have htTop := plusWrapCrossCons_top X H words (𝐒𝐞) dfl s₁ hdomR ht hk
    (fun _ _ r' _ hT => (plusFoldText_record X H h hT) ▸ hsh) hmem z hz
  have htop := plusWrap_cons_key_top X H words dfl s₁ ht hv (hg.trans htTop.symm)
  have htrans : PlusWrapCrossRightTrans X H words s₁ := plusWrapCrossRightTrans_run X H words s₁ (fun r t => dfl r t.toOn)
  unfold PlusWrapCrossFacSlotsAt
  refine plusTextNamedOf_of_two X _ _ _ (plusFoldText X H.concrete x) (fun r' tT hT zT hcar hg' => ?_) z htr htop
  obtain rfl := plusFoldText_record X H h hT
  obtain ⟨fv, hfv, htR⟩ := hcar
  intro hinv ℓT hlab zD hzD hdom
  have hnum := htrans h ht hk hsh hen hT zT hinv hfv ℓT hlab zD hzD
  refine ⟨plusRootRead_cons_inSlots X H words dfl s₁ h ht hk hp (tT := tT) zD hzD hdom ?_ tops g
    (hg' ℓT hlab), ?_⟩
  · rw [hnum, ← htR, hnext]
    exact ⟨rfl, rfl⟩
  · rintro vd ⟨up, ed, pd, he⟩
    have hvd : vd = (d.front (𝐊 r')).map (𝐥𝐨) := by
      obtain ⟨hP, hv', hd, -⟩ := plusSeamListKey_facts X H h (List.getElem_mem ht)
      rw [hk] at hv' hd
      have hs : ((Disc.wrap p (x₀ :: Xs) chi d).term (𝐊 r')).sub wrapSteps = some (d.term (𝐊 r')) := by
        simp [Disc.term, Term.sub, wrapSteps]
      obtain ⟨_, _, h₀⟩ := expandVars_at_disc hP (partsDen_at_sub hd hs) hv'.1
      exact congrArg (fun y => y.1.2.1) (Option.some.inj (he.symm.trans h₀))
    rw [plusCrossLabels_of_table X H words s₁ htrans h ht hk hsh hen hT zT hinv hfv ℓT hlab zD hzD vd hvd κ
      (by rw [hκ, hvd]), ← htR]


end SymPlGH.Paper.Section14Record
