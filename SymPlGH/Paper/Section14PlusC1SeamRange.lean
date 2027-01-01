module

public import SymPlGH.Paper.Section14PlusC1SeamFoldVals
public import SymPlGH.Paper.Section14PlusDirectionsPlusCong

/-!
# The directions of the values of the keys of the list at the root with seams (Lemma 14.56, in the proof of Lemma 14.36)

The value of the disc of a key whose facts hold at a bound `N` of the ports has its direction among the directions
`plusDir N` of the expansion (`PlusKeyDiscZOn.val_mem_plusDir`). So at the tuples of the domain of the fold, the value with
the root gate of a key of the list at the root with seams whose disc has these facts at the closed text of the data of
the root has its direction among any directions containing those of the expansion (`plusGateVal_seam_dir`): the
premise `hrange` of `PlusC1StepPremises`, from the values alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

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
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The pieces of the discs of the keys. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐀𝐏" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))





/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X S (plusSeamCands X) x
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

/-- **The direction of the value of the disc of a key with its facts is a direction of the expansion** (Lemma 14.56). -/
theorem PlusKeyDiscZOn.val_mem_plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    {N : ℕ} {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c}
    {words : List GroupWordNode} (K : PlusKeyDiscZOn X r₀ t words) (hK : K.Facts N) (ℓ : PlusTextLabOn t) :
    lineDir (routeLetters X).K.K (K.val ℓ) ∈ Set.range (plusDir X Cf finite N) :=
  plusDir_spec X Cf finite N K.lift K.expr (K.labK ℓ) hK.port_le (K.frontK ℓ) (K.frontK_letters ℓ)
    (hK.lines _ (K.frontK_letters ℓ)) K.station

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
  (ω₀ : 𝐎) (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)

/-- The values of the keys with the root gate, read at the data of the root, at the list at the root with seams. -/
local notation "𝐕𝐬" => plusGateVal X S (plusRunDisc' X S (plusSeamCands X)) (plusRunLeaf X)
  (plusRunStations' X S (plusSeamCands X)) ω₀
  (fun x k => plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X S x) k) topOk

set_option maxHeartbeats 4000000 in
/-- **The premise `hrange` of `PlusC1StepPremises` from the values** (Lemma 14.56): at an input with the closed text
`tT`, when the disc of the key at the position `t` of the list at the root with seams has its facts at a bound `N` of
the ports at the closed text of the data of the root, and the directions `dir` contain the directions `plusDir N` of the
expansion, the value with the root gate of the key at every tuple of the domain of the fold has its direction in `dir`. -/
theorem plusGateVal_seam_dir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) {N : ℕ}
    {r' : ℕ} (dir : Fin r' → (𝐌).PRow) (hdir : Set.range (plusDir X Cf finite N) ⊆ Set.range dir)
    {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) {t : ℕ} (ht : t < (𝐋' x).length)
    (hK : (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r (rd x r tT).tD (𝐋' x)[t]
      (words := words)).Facts N) :
    ∀ z, plusFoldDom X S words x z → lineDir (routeLetters X).K.K (𝐕𝐬 x t z) ∈ Set.range dir := by
  intro z hz
  rw [plusGateVal_seam X S frZ dfl rd ω₀ topOk hT ht z]
  obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words ((plusFoldDom_seam X S words hT z).mp hz)
  rw [hℓ]
  exact hdir (PlusKeyDiscZOn.val_mem_plusDir X Cf finite _ hK _)

end SymPlGH.Paper.Section14Record
