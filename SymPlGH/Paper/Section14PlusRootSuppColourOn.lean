module

public import SymPlGH.Paper.Section14PlusRootSuppOn
public import SymPlGH.Paper.Section14PlusLivePin

/-!
# The support of the table of a closed text at the root key, the colour summands summed (proof of Lemma 14.36)

At a closed text `t : ClosedTextOn X ws c` of the expansion of a record (the closed text of the disc of the root with
seams included), with the names of the runs read from the turns of the chains (`plusHiddenName`) and the colour turns of
the text (`plusColourCoords`): the collapse to the root labelling (`plusColourRoot_iff`) holds on `Inv` when the readers
and selections of the text read unsummed letters and its turn coordinates off the colour turns have chains
(`plusLiftedTable_ne_zero_iff_rootColourOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## A disc at the position `[]` is the whole expression -/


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
local notation "𝐦" => routeMat (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The readers are at most the labels. -/
local notation "𝐡𝐥𝐞" => plusReaders_le X (routeTyping X) (concExtra X)
/-- The record of a closed expression in the labelled frame. -/
local notation "𝐭𝐰" => twRecord (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫))

/-- **The names of the runs of a closed text**, read from the turns of the chains. -/
abbrev plusHidOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c) :
    t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃) :=
  plusHiddenName ws t.hE (plusDiscTurns ws t.hE)

/-- **The colour turns of a closed text of the expansion of a record.** -/
abbrev plusColourCoordsOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (_t : ClosedTextOn X ws c) :
    ℕ → Bool :=
  plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ws c

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 4000000 in
/-- **The entry of the table of a closed text at a tuple of `Inv` naming labels, read at the root key with the colour
summands summed at the colour turns** (Lemma 14.36; NR3; Lemma 14.55 (b)): when the readers and selections of the text
read unsummed letters and its turn coordinates off the colour turns have chains, at a key at `[]` at the station
`(1, c₀)` standing in the closed expression. -/
theorem plusLiftedTable_ne_zero_iff_rootColourOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (plusHidOn X r₀ t) k) (hk : k.2.1 = [])
    (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock))
    (hread : ∀ (o : ℕ) (a : Fin (𝐔).letters), (o, CExpr.read a) ∈ leavesFrom c 0 →
      plusSm X (routeTyping X) (concExtra X) a = false)
    (hsel : ∀ (o : ℕ) (ls : List (Fin (𝐔).letters)), (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls,
      plusSm X (routeTyping X) (concExtra X) a = false)
    (hlinked : ∀ (m : ℕ) (hm : m < (wordCoords ws (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) ws) c).length),
      plusColourCoordsOn X r₀ t ((wordCoords ws (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) ws) c)[m]) = false →
        (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome)
    {z : t.Tuple} {ℓ : PlusTextLabOn t}
    (hi : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z)
    (hz : plusLab ws t.hE z = some ℓ) :
    plusLiftedTable ws t.hE z ≠ 0 ↔
      Expr.top ((𝐔).toMirrors (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k
          (words := words)).expr)
          ((𝐔).labelsToMirrors (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k
            (words := words)).expr
            ((plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k (words := words)).labK ℓ)) = 1 ∧
        (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k (words := words)).val ℓ ≠ 0 :=
  plusLiftedTable_ne_zero_iff_rootKeyOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k hex hk hω
    (plusColourCoords_vars X (routeTyping X) (concExtra X) t.hE) hz
    (plusColourRoot_iff (concreteCat X) r₀.program (plusReaders_le X (routeTyping X) (concExtra X)) words hi hz
      hread hsel hlinked)

end SymPlGH.Paper.Section14Record
