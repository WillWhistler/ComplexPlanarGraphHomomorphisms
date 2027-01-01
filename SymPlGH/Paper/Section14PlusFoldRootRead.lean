module

public import SymPlGH.Paper.Section14PlusRootSuppColourOn
public import SymPlGH.Paper.Section14PlusTextDiscBridge
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSet

/-!
# The support of the table of an input read at the root of the disc with seams (proof of Lemma 14.36)

Along a bridge with `E1` from the closed text of the expansion `T` to a closed text `tD` (the closed text of the disc of
the root with seams), the entry of `T` at a tuple of `Inv` naming the labels `ℓ` does not vanish exactly when the tuple
carries the forced names, and the top label of the disc of the root key of `tD` at the labels `relabel ℓ` is `1` and
its value there does not vanish (`plusLiftedTable_ne_zero_iff_rootKeyPull`): E1 reads the support of `T` at the
support of `tD`, which the collapse to the root labelling reads at the root key
(`plusLiftedTable_ne_zero_iff_rootColourOn`).

At the inputs (`plusFold_hrootv_rootRead`): with the data `PlusRootRead` of the root at the closed text of every input
(the closed text `tD`, the bridge and the labels `relabel`) and their facts `PlusRootRead.Facts` at the key of each
input, the field `hrootv` of the fold with the root gate holds with the forced names `B.ok` (`plusRootReadNamed`), the top
label (`plusRootReadTop`) and the value (`plusRootReadVal`) of the root key.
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

/-- **The top label of the disc of a key** of a closed text, the colour summands summed, at labels of the text. -/
abbrev plusRootTopOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (ℓ : PlusTextLabOn t) : 𝐏 :=
  Expr.top ((𝐔).toMirrors (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k
      (words := words)).expr)
    ((𝐔).labelsToMirrors (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k
      (words := words)).expr
      ((plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k (words := words)).labK ℓ))

/-- **The value of the disc of a key** of a closed text, the colour summands summed, at labels of the text. -/
abbrev plusRootValOn (r₀ : Record) {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    (k : PlusDiscKey X) (ℓ : PlusTextLabOn t) : (𝐌).PRow :=
  (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r₀ t k (words := words)).val ℓ

set_option maxHeartbeats 4000000 in
/-- **The entry of `T` read at the root key of `tD`** (Lemma 14.36; Lemma 14.55 (b)): along a bridge with `E1`, when
the tuples of `Inv` of `T` naming `ℓ` name `relabel ℓ` at `tD`, the tuples of `Inv` with the forced names map into
`Inv` of `tD`, and the readers and selections of `tD` read unsummed letters and its turn coordinates off the colour
turns have chains, at a key at `[]` at the station `(1, c₀)` standing in the closed expression of `tD`. -/
theorem plusLiftedTable_ne_zero_iff_rootKeyPull (r₀ : Record) {wsT : WordProgram} {cT : CExpr (𝐔).signature}
    {ET : Expr (𝐔).signature [] []} {psT : List ℕ}
    {hT : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) wsT cT = some (⟨[], [], ET⟩, psT)}
    {ws : WordProgram} {c : CExpr (𝐔).signature} (tD : ClosedTextOn X ws c) (B : PlusTextBridge hT tD.hE)
    (hE1 : B.E1 words) (relabel : (Fin psT.length → Fin (textLabelCount 𝐓𝐃)) → PlusTextLabOn tD)
    (hrel : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) wsT hT words z → plusLab wsT hT z = some ℓ →
        plusLab ws tD.hE (B.tuple z) = some (relabel ℓ))
    (hinv : ∀ z : plusTextTupleOf hT, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) wsT hT words z →
      B.ok z → plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws tD.hE words (B.tuple z))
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
    exact ⟨hok, (plusLiftedTable_ne_zero_iff_rootColourOn X frZ dfl r₀ tD k hex hk hω hread hsel hlinked
      (hinv z hi hok) hy).mp hd⟩
  · rintro ⟨hok, h⟩
    exact ⟨hi, hok, (plusLiftedTable_ne_zero_iff_rootColourOn X frZ dfl r₀ tD k hex hk hω hread hsel hlinked
      (hinv z hi hok) hy).mpr h⟩

/-! ## The field `hrootv` at the closed texts of the inputs -/

/-- **The forced names at a closed text**, none without one. -/
def plusTextNamedOf (G : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop) :
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) → (Fin (plusTextArity X o) → Fin 𝐝) → Prop
  | some ⟨r, t⟩ => G r t
  | none => fun _ => False

/-- **A condition on the labels of a closed text**, none without one. -/
def plusTextTopOf (G : (r : Record) → (t : PlusClosedText X Cp r) → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) →
    Prop) : (o : Option (Σ r : Record, PlusClosedText X Cp r)) → PlusTextLabels X o → Prop
  | some ⟨r, t⟩ => G r t
  | none => fun _ => False

/-- **A value at a key and the labels of a closed text**, zero without one. -/
def plusTextValOf {κ Vf : Type} [Zero Vf]
    (G : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Vf) :
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) → κ → PlusTextLabels X o → Vf
  | some ⟨r, t⟩ => G r t
  | none => fun _ _ => 0

/-- **The field `hrootv` at a closed text** from the entries of its table on `Inv` at the tuples naming labels. -/
theorem plusText_hrootv_of (words : List GroupWordNode) {κ Vf : Type} [Zero Vf]
    (Gn : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop)
    (Gt : (r : Record) → (t : PlusClosedText X Cp r) → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Prop)
    (Gv : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Vf)
    (k : κ) : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)),
    (∀ r t, o = some ⟨r, t⟩ → ∀ (z : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      plusLab (runWs X Cp r) t.hE z = some ℓ →
        (plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 ↔ Gn r t z ∧ Gt r t ℓ ∧ Gv r t k ℓ ≠ 0)) →
    ∀ (z : Fin (plusTextArity X o) → Fin 𝐝) (ℓ : PlusTextLabels X o), plusTextDom X words o z →
      plusTextNames X o z = some ℓ →
        (plusTextTable X o z ≠ 0 ↔ plusTextNamedOf X Gn o z ∧ plusTextTopOf X Gt o ℓ ∧ plusTextValOf X Gv o k ℓ ≠ 0)
  | none, _, _, _, _, hn => by simp [plusTextNames] at hn
  | some ⟨r, t⟩, h, z, ℓ, hd, hn => h r t rfl z ℓ hd hn

/-- **The field `hrootv` at the inputs** from the entries of the tables of their closed texts. -/
theorem plusFold_hrootv_of (S : Section14Concrete X Cp) (words : List GroupWordNode) {κ Vf : Type} [Zero Vf]
    (Gn : Input D → (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop)
    (Gt : Input D → (r : Record) → (t : PlusClosedText X Cp r) → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Prop)
    (Gv : Input D → (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) →
      Vf)
    (key : Input D → κ)
    (h : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (z : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      plusLab (runWs X Cp r) t.hE z = some ℓ →
        (plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 ↔ Gn x r t z ∧ Gt x r t ℓ ∧ Gv x r t (key x) ℓ ≠ 0)) :
    ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z → plusFoldNames X S x z = some ℓ →
      (plusFoldTable X S x z ≠ 0 ↔ plusTextNamedOf X (Gn x) (plusFoldText X S x) z ∧
        plusTextTopOf X (Gt x) (plusFoldText X S x) ℓ ∧ plusTextValOf X (Gv x) (plusFoldText X S x) (key x) ℓ ≠ 0) :=
  fun x => plusText_hrootv_of X words (Gn x) (Gt x) (Gv x) (key x) (plusFoldText X S x) (h x)

/-! ## The data of the root at the closed texts -/

set_option maxHeartbeats 1000000 in
/-- **The data of the root at a closed text of the expansion of a record**: a closed text `tD` (of the disc of the
root with seams), a bridge from the closed text to `tD`, and the labels of `tD` at the labels of the closed text. -/
structure PlusRootRead (r : Record) (t : PlusClosedText X Cp r) where
  c : CExpr (𝐔).signature
  tD : ClosedTextOn X (runWs X Cp r) c
  B : PlusTextBridge t.hE tD.hE
  relabel : (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → PlusTextLabOn tD

variable {X} in
set_option maxHeartbeats 1000000 in
/-- **The facts of the data of the root** at a key: `E1`, the labels of `tD` at the tuples naming labels, `Inv` of
`tD` at the tuples of `Inv` with the forced names, the key at `[]` at the station `(1, c₀)` standing in the closed
expression of `tD`, and the readers, selections and turn coordinates of `tD`. -/
structure PlusRootRead.Facts {r : Record} {t : PlusClosedText X Cp r} (ρ : PlusRootRead X r t)
    (words : List GroupWordNode) (k : PlusDiscKey X) : Prop where
  e1 : ρ.B.E1 words
  rel : ∀ (z : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
    plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
    plusLab (runWs X Cp r) t.hE z = some ℓ → plusLab (runWs X Cp r) ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ)
  inv : ∀ z : plusTextTupleOf t.hE,
    plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z → ρ.B.ok z →
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) ρ.tD.hE words (ρ.B.tuple z)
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

/-- **The forced names of the data of the root** at an input. -/
abbrev plusRootReadNamed (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
    (x : Input D) (r : Record) (t : PlusClosedText X Cp r) : plusTextTupleOf t.hE → Prop :=
  (rd x r t).B.ok

/-- **The top label of the root key of the data of the root is `1`**, at the key of an input. -/
abbrev plusRootReadTop (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
    (key : Input D → PlusDiscKey X) (x : Input D) (r : Record) (t : PlusClosedText X Cp r)
    (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) : Prop :=
  plusRootTopOn X frZ dfl r (rd x r t).tD (key x) ((rd x r t).relabel ℓ) = 1

/-- **The value of a key of the data of the root** at an input. -/
abbrev plusRootReadVal (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)
    (x : Input D) (r : Record) (t : PlusClosedText X Cp r) (k : PlusDiscKey X)
    (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) : (𝐌).PRow :=
  plusRootValOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ)

set_option maxHeartbeats 4000000 in
/-- **The field `hrootv` of the fold with the root gate** (Lemma 14.36): with the data of the root at the closed text
of every input and its facts at the key of the input, the entry of the table of an input at a tuple of `Inv` naming
labels does not vanish exactly when the tuple carries the forced names of the bridge, the top label of the root key
at the labels of the disc is `1` and its value there does not vanish. -/
theorem plusFold_hrootv_rootRead (S : Section14Concrete X Cp)
    (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t) (key : Input D → PlusDiscKey X)
    (hf : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → (rd x r t).Facts words (key x)) :
    ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z → plusFoldNames X S x z = some ℓ →
      (plusFoldTable X S x z ≠ 0 ↔ plusTextNamedOf X (plusRootReadNamed X rd x) (plusFoldText X S x) z ∧
        plusTextTopOf X (plusRootReadTop X frZ dfl rd key x) (plusFoldText X S x) ℓ ∧
        plusTextValOf X (plusRootReadVal X frZ dfl rd x) (plusFoldText X S x) (key x) ℓ ≠ 0) :=
  plusFold_hrootv_of X S words (plusRootReadNamed X rd) (plusRootReadTop X frZ dfl rd key)
    (plusRootReadVal X frZ dfl rd) key fun x r t hx _ _ hi hz =>
      plusLiftedTable_ne_zero_iff_rootKeyPull X frZ dfl r (rd x r t).tD (rd x r t).B (hf x r t hx).e1
        (rd x r t).relabel (hf x r t hx).rel (hf x r t hx).inv (key x) (hf x r t hx).ex (hf x r t hx).key
        (hf x r t hx).station (hf x r t hx).read (hf x r t hx).sel (hf x r t hx).linked hi hz

end SymPlGH.Paper.Section14Record
