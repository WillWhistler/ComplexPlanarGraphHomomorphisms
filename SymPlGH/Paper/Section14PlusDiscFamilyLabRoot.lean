module

public import SymPlGH.Paper.Section14PlusDiscFamilyLabPin
public import SymPlGH.Paper.Section14PlusFoldRootRead

/-!
# The support bridge from the decoded labels (Lemma 14.36)

An input of the original domain which passes the checks of the bridge
need only give a labelling of the second text. The root evaluation uses
only the decoded blocks of this labelling.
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


/-! ## The top label and the value of the root key -/

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

set_option maxHeartbeats 4000000 in
/-- The colour test of the second text from its label alone. -/
theorem plusLiftedTable_ne_zero_iff_rootColourOn_lab (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature}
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
    (plusColourRoot_iff_lab (concreteCat X) r₀.program (plusReaders_le X (routeTyping X) (concExtra X)) hz
      hread hsel hlinked)

set_option maxHeartbeats 4000000 in
/-- Pull the root test back along the bridge via its labelling. -/
theorem plusLiftedTable_ne_zero_iff_rootKeyPull_lab (r₀ : Record) {wsT : WordProgram} {cT : CExpr (𝐔).signature}
    {ET : Expr (𝐔).signature [] []} {psT : List ℕ}
    {hT : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) wsT cT = some (⟨[], [], ET⟩, psT)}
    {ws : WordProgram} {c : CExpr (𝐔).signature} (tD : ClosedTextOn X ws c) (B : PlusTextBridge hT tD.hE)
    (hE1 : B.E1 words) (relabel : (Fin psT.length → Fin (textLabelCount 𝐓𝐃)) → PlusTextLabOn tD)
    (hrel : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) wsT hT words z → plusLab wsT hT z = some ℓ →
        plusLab ws tD.hE (B.tuple z) = some (relabel ℓ))
    (k : PlusDiscKey X) (hex : ∃ d : PlusDiscAtDataOn X r₀ tD, d.Valid (plusHidOn X r₀ tD) k) (hk : k.2.1 = [])
    (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock))
    (hread : ∀ (o : ℕ) (a : Fin (𝐔).letters), (o, CExpr.read a) ∈ leavesFrom c 0 →
      plusSm X (routeTyping X) (concExtra X) a = false)
    (hsel : ∀ (o : ℕ) (ls : List (Fin (𝐔).letters)), (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls,
      plusSm X (routeTyping X) (concExtra X) a = false)
    (hlinked : ∀ (m : ℕ) (hm : m < (wordCoords ws (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) ws) c).length),
      plusColourCoordsOn X r₀ tD ((wordCoords ws (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) ws) c)[m]) = false →
        (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome)
    {z : plusTextTupleOf hT} {ℓ : Fin psT.length → Fin (textLabelCount 𝐓𝐃)}
    (hi : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) wsT hT words z)
    (hz : plusLab wsT hT z = some ℓ) :
    plusLiftedTable wsT hT z ≠ 0 ↔
      B.ok z ∧ plusRootTopOn X frZ dfl r₀ tD k (relabel ℓ) = 1 ∧ plusRootValOn X frZ dfl r₀ tD k (relabel ℓ) ≠ 0 := by
  have hy := hrel z ℓ hi hz
  rw [PlusTextBridge.supp_iff_of_e1 hE1 z]
  constructor
  · rintro ⟨-, hok, hd⟩
    exact ⟨hok, (plusLiftedTable_ne_zero_iff_rootColourOn_lab X frZ dfl r₀ tD k hex hk hω hread hsel hlinked
      hy).mp hd⟩
  · rintro ⟨hok, h⟩
    exact ⟨hi, hok, (plusLiftedTable_ne_zero_iff_rootColourOn_lab X frZ dfl r₀ tD k hex hk hω hread hsel hlinked
      hy).mpr h⟩


variable {X} in
set_option maxHeartbeats 1000000 in
/-- Root facts needed to read support through the labelling. -/
structure PlusRootRead.LabFacts {r : Record} {t : PlusClosedText X Cp r} (ρ : PlusRootRead X r t)
    (words : List GroupWordNode) (k : PlusDiscKey X) : Prop where
  e1 : ρ.B.E1 words
  rel : ∀ (z : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
    plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
    plusLab (runWs X Cp r) t.hE z = some ℓ → plusLab (runWs X Cp r) ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ)
  ex : ∃ d : PlusDiscAtDataOn X r ρ.tD, d.Valid (plusHidOn X r ρ.tD) k
  key : k.2.1 = []
  station : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock)
  read : ∀ (o : ℕ) (a : Fin (𝐔).letters), (o, CExpr.read a) ∈ leavesFrom ρ.c 0 →
    plusSm X (routeTyping X) (concExtra X) a = false
  sel : ∀ (o : ℕ) (ls : List (Fin (𝐔).letters)), (o, CExpr.select ls) ∈ leavesFrom ρ.c 0 → ∀ a ∈ ls,
    plusSm X (routeTyping X) (concExtra X) a = false
  linked : ∀ (m : ℕ) (hm : m < (wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
      (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) ρ.c).length),
    plusColourCoordsOn X r ρ.tD ((wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
      (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) ρ.c)[m]) = false →
      (plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) ρ.c m).isSome


set_option maxHeartbeats 4000000 in
/-- The root input to the gate theorem with a labelling of the second text. -/
theorem plusFold_hrootv_rootRead_lab (S : Section14Concrete X Cp)
    (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t) (key : Input D → PlusDiscKey X)
    (hf : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → (rd x r t).LabFacts words (key x)) :
    ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z → plusFoldNames X S x z = some ℓ →
      (plusFoldTable X S x z ≠ 0 ↔ plusTextNamedOf X (plusRootReadNamed X rd x) (plusFoldText X S x) z ∧
        plusTextTopOf X (plusRootReadTop X frZ dfl rd key x) (plusFoldText X S x) ℓ ∧
        plusTextValOf X (plusRootReadVal X frZ dfl rd x) (plusFoldText X S x) (key x) ℓ ≠ 0) :=
  plusFold_hrootv_of X S words (plusRootReadNamed X rd) (plusRootReadTop X frZ dfl rd key)
    (plusRootReadVal X frZ dfl rd) key fun x r t hx _ _ hi hz =>
      plusLiftedTable_ne_zero_iff_rootKeyPull_lab X frZ dfl r (rd x r t).tD (rd x r t).B (hf x r t hx).e1
        (rd x r t).relabel (hf x r t hx).rel (key x) (hf x r t hx).ex (hf x r t hx).key
        (hf x r t hx).station (hf x r t hx).read (hf x r t hx).sel (hf x r t hx).linked hi hz

end SymPlGH.Paper.Section14Record
