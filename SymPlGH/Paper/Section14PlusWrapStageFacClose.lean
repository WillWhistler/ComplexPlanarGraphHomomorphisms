module

public import SymPlGH.Paper.Section14PlusBandFacParts
public import SymPlGH.Paper.Section14PlusWrapCrossCloseStage
public import SymPlGH.Paper.Section14PlusWrapRotNilKind

/-!
# Lemma 14.36 at the table of `D⁺`: the value and the directions of the wraps at the entries of the fold

The facts `hfac` and `hclose` of the branches of the wraps of the choice (Rule 2 of the proof of Lemma 14.36, Lemma
14.51 applied once for each letter from the outside in, Lemma 14.56), at the front numbers `plusSeamFrZ` and the padded
canonical directions extended by the zero row, with the data `l` of the letters read off the selected word of the
string at the inside lift:

* at an entry with the empty port (a band, or a wrap of a rotation with identity sides, `plusWrapKind_by_port`):
  `plusWrap_band_facClose`, from the bands by `plusWrapBand_hfac_parts` and from the wraps of a rotation with identity
  sides by `PlusWrapRotNilFacClose`;
* at a crossing wrap by a nonempty string: `plusWrap_cons_facClose`, from `plusWrapCrossBand_hfac_stage` and
  `plusWrapCrossBand_hclose_stage`.
-/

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

/-- **The facts `hfac` and `hclose` at the entries of the wraps of rotations with identity sides** (Rule 2 of the proof
of Lemma 14.36, Lemma 14.51 along the band of the port): at an entry `.wrap [] Y (rotChi none none q) d` with a key
`(Yn, u)`, the inside lift `κ` the lift of the front of the wrapped disc, at a tuple of the domain, with right numbers
`tR` carried as at a band (`PlusWrapRightCarriers`), at every code of the top label of the entry of the wrapped disc
at the state at the inside, the value of the entry is a nonzero multiple of the composite of the maps of the letters at
the value there, and the composites after the first `j` letters have their directions among the padded canonical
directions extended by the zero row. -/
def PlusWrapRotNilFacClose {nP : ℕ} (tops : Fin nP → 𝐏) (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) (N : ℕ) : Prop :=
  ∀ {x : Input D} {r : Record} {root : ℕ}, (H.concrete.pieces.run x).outcome = some (r, root) →
  ∀ {t : ℕ} (ht : t < (𝐋' x).length) {Y : List Letter} {q' : ℕ × Bool} {d : 𝐃𝐱},
    ((𝐋' x)[t]).1 = .wrap [] Y (rotChi (concreteCat X) r.program none none q') d →
    ∀ {Yn : ℕ} {u : List (ℕ × ℕ) × ℕ},
    (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, u) →
    ∀ {κ : Equiv.Perm (ClassVariant D DL DR C)}, κ = wordPerm (𝐓𝐋𝐔).σ ((d.front (𝐊 r)).map (𝐥𝐨)) →
    ∀ {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝}, plusFoldDom X H.concrete words x z →
    ∀ {tR : TSel (𝐫𝐝)}, tR.letters = Y.map (fun y => 𝐥𝐨 (dualLetter y)) →
    plusTextNamedOf X (fun r tT zT =>
      ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Y d Yn u fv ∧
        tR = frontOfNums (Y.map fun y => 𝐥𝐨 (dualLetter y))
          (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
            (Y.length + (d.front (𝐊 r)).length + (Y.length - 1 - m))))
      (plusFoldText X H.concrete x) z →
    (∀ g, tops g = 𝐊𝐓 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
        (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
          (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z)) ∧
    ∀ g, tops g = 𝐊𝐓 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
        (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z → ∀ j < (𝐛𝐬 Y tR κ).length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2).drop j)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
          (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z)) ∈
        Set.range (plusDirsSucc (plusDirCanonP X Cf finite N))

set_option maxHeartbeats 16000000 in
/-- **The facts `hfac` and `hclose` at the entries of the wraps with the empty port** (Rule 2 of the proof of Lemma
14.36, Lemma 14.51 along the band): an entry `.wrap [] Y χ d` is a band or a wrap of a rotation with identity sides
(`plusRunList'_getElem_wrapKind_port`); at a band the facts are `plusWrapBand_hfac_parts`, at a wrap of a rotation with
identity sides they are `PlusWrapRotNilFacClose`. -/
theorem plusWrap_band_facClose (hdomR : PlusWrapDomLink X H words s₁) (hmc : H.concrete.pieces.MapCosts)
    {nP : ℕ} (tops : Fin nP → 𝐏) (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (hrot : PlusWrapRotNilFacClose X H words dfl s₁ tops Cf finite N)
    {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ} (ht : t < (𝐋' x).length)
    {Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {d : 𝐃𝐱} (hk : ((𝐋' x)[t]).1 = .wrap [] Y chi d)
    {Yn : ℕ} {u : List (ℕ × ℕ) × ℕ}
    (hen : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, u))
    {κ : Equiv.Perm (ClassVariant D DL DR C)}
    (hκ : κ = wordPerm (𝐓𝐋𝐔).σ ((d.front (𝐊 r)).map (𝐥𝐨)))
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} (hz : plusFoldDom X H.concrete words x z)
    {tR : TSel (𝐫𝐝)} (hR : tR.letters = Y.map (fun y => 𝐥𝐨 (dualLetter y)))
    (htr : plusTextNamedOf X (fun r tT zT =>
      ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Y d Yn u fv ∧
        tR = frontOfNums (Y.map fun y => 𝐥𝐨 (dualLetter y))
          (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
            (Y.length + (d.front (𝐊 r)).length + (Y.length - 1 - m))))
      (plusFoldText X H.concrete x) z) :
    (∀ g, tops g = 𝐊𝐓 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
        (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
          (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z)) ∧
    ∀ g, tops g = 𝐊𝐓 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
        (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z → ∀ j < (𝐛𝐬 Y tR κ).length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
        (fun b o => plusWrapLetterMapTR X tops b o g) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2).drop j)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
          (threadNext (plusWrapLetterNextR X) (𝐛𝐬 Y tR κ) ((𝐋' x)[t]).2.2)) z)) ∈
        Set.range (plusDirsSucc (plusDirCanonP X Cf finite N)) := by
  rcases plusRunList'_getElem_wrapKind_port X H.concrete (plusSeamCands X) h t ht hk with
    ⟨-, hchi | ⟨q', hchi, -⟩⟩ | ⟨hp, -⟩
  · subst hchi
    exact plusWrapBand_hfac_parts X H words dfl s₁ hdomR hmc h ht hk hen hκ tops Cf finite N hz hR htr
  · subst hchi
    exact hrot h ht hk hen hκ hz hR htr
  · exact absurd rfl hp

set_option maxHeartbeats 16000000 in
/-- **The facts `hfac` and `hclose` at the entries of the crossing wraps by a nonempty string** (Rule 2 of the proof
of Lemma 14.36, Lemma 14.51 along the string, Lemma 14.s.crossing, Lemma 14.56): at an entry `.wrap p Y χ d` with
`Y ≠ []` (`PlusCrossChiShape`), data `l` of the letters, the station `st` of the entry and a station `ω` of the wrapped
disc at the position followed by `wrapSteps`, for every top code `g` of the value `kt` at which the facts of the gate
and the data `l` hold at the tuples of the disc of the root (`PlusWrapCrossFacSlotsAt` at `ω`), the value of the entry
is a nonzero multiple of the composite of the maps `plusCrossLetterMapTR` of `l` at the value of the entry of the
wrapped disc at `ω`, and the composites after the first `j` letters have their directions among the padded canonical
directions extended by the zero row. -/
theorem plusWrap_cons_facClose (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {d : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap p Y chi d) (hY : Y ≠ [])
    (hshape : ∀ z, plusFoldDom X H.concrete words x z → ∀ r tT, plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      PlusCrossChiShape (concreteCat X) r.program p chi Y)
    {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} (hz : plusFoldDom X H.concrete words x z)
    (l : List (PlusWrapRawR X)) (st ω : 𝐎) (hst : st = ((𝐋' x)[t]).2.2)
    (hω : ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d (((𝐋' x)[t]).2.1 ++ wrapSteps))
    {nP : ℕ} (tops : Fin nP → 𝐏) (kt : 𝐏) (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (hW : ∀ x₀ Xs, Y = x₀ :: Xs → ∀ g, tops g = kt →
      PlusWrapCrossFacSlotsAt X H words (𝐒𝐞) s₁ x ((𝐋' x)[t]) p chi d x₀ Xs tops g l ω z) :
    (∀ g, tops g = kt → ∃ a : 𝐊𝐤, a ≠ 0 ∧
      𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
          (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g) l st)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps) ω) z)) ∧
    ∀ g, tops g = kt → ∀ j < l.length,
      lineDir 𝐊𝐤 (linComp ((threadMaps (plusWrapLetterNextR X)
          (fun b o => plusCrossLetterMapTR X tops (plusCrossShpOf X p) b o g) l st).drop j)
        (𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps) ω) z)) ∈
        Set.range (plusDirsSucc (plusDirCanonP X Cf finite (plusPortBound X + 1))) := by
  obtain ⟨x₀, Xs, rfl⟩ := List.exists_cons_of_ne_nil hY
  exact ⟨plusWrapCrossBand_hfac_stage X H words (𝐒𝐞) dfl s₁ hdomR ht hk hshape hz l st ω hst hω tops kt
      (hW x₀ Xs rfl),
    plusWrapCrossBand_hclose_stage X H words (𝐒𝐞) dfl s₁ hdomR ht hk hshape hz l st ω hst hω tops kt Cf finite
      (hW x₀ Xs rfl)⟩

end SymPlGH.Paper.Section14Record
