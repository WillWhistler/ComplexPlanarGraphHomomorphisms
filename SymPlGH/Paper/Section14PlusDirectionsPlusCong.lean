module

public import SymPlGH.Paper.Section14PlusDirectionsPlusTop
public import SymPlGH.Paper.Section14PlusDiscLinkDisc
public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSet

/-!
# The direction classes of the discs of `D⁺` are label congruences (proof of Lemma 14.36)

A key of the list of the discs of `D⁺` is read, at a closed text, as a disc at a right lift and a station: an expression
`Δ` of the untyped datum of the expansion, a front `ω` of line letters, and a labelling of `Δ` by the labels of the
variables of the text (`PlusKeyDisc`). Its value at the labels is the station row of the image of `Δ` in the signature
with mirrors (`PlusKeyDisc.val`, `plusDiscVal`); its top label is the top label of the image of `Δ` at the labels
(`plusKeyTop`, `plusTopOf`). The code of a value is the pair of the top label and the index of its direction in the one list of
directions of the expansion (Lemma 14.56, `plusDir`), `plusDirCodeC`.

When the labelling of every disc is decorated on `Inv` and its values lie in the selected part of the front
(`PlusKeyDisc.Facts`), the ring of four discs (Lemma 14.55) gives that the map sending
a tuple of `R_{Δ,ω}` to the code of its value is a label congruence (`plusDirMap_labelCongruence`, the field `congDisc`
of the fold): the relation 'same value' is preserved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open SymPlGH.Core (LabelCongruence)

attribute [local instance] Classical.propDecidable

/-- **A label congruence passes to a part of its support and to a map that agrees with it on a preserved set**
containing the part. -/
theorem labelCongruence_transport {D' Q : Type*} {n : ℕ} {op : D' → D' → D' → D'}
    {Sup Sup' Inv : (Fin n → D') → Prop} {f g : (Fin n → D') → Q} (h : LabelCongruence op Sup g)
    (hsub : ∀ z, Sup' z → Sup z) (hInvS : ∀ z, Sup' z → Inv z) (hInv : PreservesRelation op Inv)
    (hfg : ∀ z, Inv z → f z = g z) : LabelCongruence op Sup' f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  show f (fun i => op (a i) (b i) (c i)) = f (fun i => op (a' i) (b' i) (c' i))
  rw [hfg a (hInvS a ha), hfg a' (hInvS a' ha')] at e₁
  rw [hfg b (hInvS b hb), hfg b' (hInvS b' hb')] at e₂
  rw [hfg c (hInvS c hc), hfg c' (hInvS c' hc')] at e₃
  rw [hfg _ (hInv a b c (hInvS a ha) (hInvS b hb) (hInvS c hc)),
    hfg _ (hInv a' b' c' (hInvS a' ha') (hInvS b' hb') (hInvS c' hc'))]
  exact h a b c a' b' c' (hsub a ha) (hsub b hb) (hsub c hc) (hsub a' ha') (hsub b' hb') (hsub c' hc') e₁ e₂ e₃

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
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-! ## The disc of a key at a closed text -/

/-- The labels of the variables of a closed text. -/
abbrev PlusTextLab (r₀ : Record) (t : PlusClosedText X Cp r₀) : Type :=
  Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))

/-- The tuples of positions of the table of a closed text. -/
abbrev PlusTextTuple (r₀ : Record) (t : PlusClosedText X Cp r₀) : Type :=
  Fin (∑ j, (𝐓𝐋𝐔).textWidth (𝐥𝐰) (le_refl _) t.E
    (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE) j) → Fin 𝐝

set_option maxHeartbeats 1000000 in
/-- **The disc of a key at a closed text** (Lemma 14.36, the list of the discs): a right lift and a station, an
expression `Δ : u → v` of the untyped datum of the expansion with a selected front of the letters `v`, and the labelling
of `Δ` by the labels of the variables of the text (`labK`) and by the tuples of the table (`labZ`), with the default
free labels of the layout of the text. -/
structure PlusKeyDisc (r₀ : Record) (t : PlusClosedText X Cp r₀) (words : List GroupWordNode) where
  lift : Equiv.Perm 𝐕
  station : Fin (𝐌).blocks
  u : List (Fin (𝐔).letters)
  v : List (Fin (𝐔).letters)
  expr : Expr (𝐔).signature u v
  front : TSel (𝐫𝐝)
  front_letters : front.letters = v
  labK : PlusTextLab X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) expr
  labZ : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) expr
  dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
    Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s))

variable {X} in
/-- **The value of the disc of a key at the labels of the text**: the station row of the image of `Δ` in the signature
with mirrors (the value `val_Δ(z, ω)` of Lemma 14.56). -/
def PlusKeyDisc.val {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    (K : PlusKeyDisc X r₀ t words) (ℓ : PlusTextLab X r₀ t) : (𝐌).PRow :=
  stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) K.lift ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))
    K.front K.front_letters K.station

/-- **The top label read from a code of the labels of a text**: the slot permutation of the code, `1` off the codes of
slot permutations. -/
def plusTopDecode (c : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))) : 𝐏 :=
  (Expr.decodePerm (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) c).getD 1

theorem plusTopDecode_code (g : 𝐏) :
    plusTopDecode X (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) g) = g := by
  unfold plusTopDecode
  rw [Expr.decodePerm_code]
  rfl

variable {X} in
/-- **The facts of the disc of a key** at a common bound `N` of the ports: the station is reached at the lift; the port
has at most `N` letters; the letters of the front are lines; the labellings agree at the labels a tuple names; and the
labelling by the tuples is decorated on `Inv` (Lemma 14.55), with its values in the selected part of the front. -/
structure PlusKeyDisc.Facts {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    (K : PlusKeyDisc X r₀ t words) (N : ℕ) : Prop where
  reach : (𝐓𝐋𝐔).Reached (𝐌) K.lift K.station
  port_le : K.u.length ≤ N
  lines : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) K.front (leftLift (𝐓𝐋𝐔).σ K.v K.lift), (𝐌).isLine y.1
  names : ∀ z ℓ, plusLab (runWs X Cp r₀) t.hE z = some ℓ → K.labZ z = K.labK ℓ
  decorated : PlusDecorated (runWs X Cp r₀) t.hE words K.dflt K.lift ((𝐔).toMirrors K.expr)
    (fun z => (𝐔).labelsToMirrors K.expr (K.labZ z))
  selected : ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z →
    SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ K.u K.lift) K.lift
        ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labZ z)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) K.front (leftLift (𝐓𝐋𝐔).σ K.v K.lift))

/-! ## The values, the top labels and the codes at the inputs -/

variable {DiscKey : Type} {words : List GroupWordNode}
  (Kd : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → DiscKey → PlusKeyDisc X r₀ t words)

/-- **The value of the disc of a key at the labels of a closed text**, `0` without a closed text. -/
def plusKeyVal : (o : Option (Σ r : Record, PlusClosedText X Cp r)) → DiscKey → PlusTextLabels X o → (𝐌).PRow
  | some ⟨r₀, t⟩, k, ℓ => (Kd r₀ t k).val ℓ
  | none, _, _ => 0

/-- **The top label of the disc of a key at the labels of a closed text**: the top label of the image of `Δ` in the
signature with mirrors at the labels, `1` without a closed text. -/
def plusKeyTop : (o : Option (Σ r : Record, PlusClosedText X Cp r)) → DiscKey → PlusTextLabels X o → 𝐏
  | some ⟨r₀, t⟩, k, ℓ => Expr.top ((𝐔).toMirrors (Kd r₀ t k).expr)
      ((𝐔).labelsToMirrors (Kd r₀ t k).expr ((Kd r₀ t k).labK ℓ))
  | none, _, _ => 1

variable (S : Section14Concrete X Cp)

/-- **The value of the disc of a key at an input** (the map `discVal` of the sets of the discs, `plusDiscSet`). -/
def plusDiscVal (x : Input D) (k : DiscKey) (ℓ : PlusTextLabels X (plusFoldText X S x)) : (𝐌).PRow :=
  plusKeyVal X Kd (plusFoldText X S x) k ℓ

/-- **The top label of the disc of a key at an input** (the map `topOf` of the codes, `dirCodeOfKeys`). -/
def plusTopOf (x : Input D) (k : DiscKey) (ℓ : PlusTextLabels X (plusFoldText X S x)) : 𝐏 :=
  plusKeyTop X Kd (plusFoldText X S x) k ℓ

/-! ## The one list of directions of the expansion (Lemma 14.56) -/

theorem plusDirections_exists (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    ∃ (r : ℕ) (dir : Fin r → (𝐌).PRow), Function.Injective dir ∧
      ∀ (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
        (μ : Expr.Labels 𝐏 (𝐫𝐝) e), u.length ≤ N → ∀ (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
          (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1) → ∀ c : Fin (𝐌).blocks,
            lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
              ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ Set.range dir :=
  plusStationRow_directions_toMirrors X (routeTyping X) (concExtra X) Cf finite
    (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) N

/-- **The number of directions of the expansion** at ports of at most `N` letters (Lemma 14.56). -/
def plusDirR (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) : ℕ :=
  (plusDirections_exists X Cf finite N).choose

/-- **The directions of the expansion** at ports of at most `N` letters (Lemma 14.56): one list for all the station
rows of all the discs. -/
def plusDir (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    Fin (plusDirR X Cf finite N) → (𝐌).PRow :=
  (plusDirections_exists X Cf finite N).choose_spec.choose

theorem plusDir_injective (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    Function.Injective (plusDir X Cf finite N) :=
  (plusDirections_exists X Cf finite N).choose_spec.choose_spec.1

theorem plusDir_spec (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) e) (hu : u.length ≤ N) (tw : TSel (𝐫𝐝)) (hw : tw.letters = v)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1) (c : Fin (𝐌).blocks) :
    lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
      ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ Set.range (plusDir X Cf finite N) :=
  (plusDirections_exists X Cf finite N).choose_spec.choose_spec.2 ρ e μ hu tw hw hl c

/-- The number of direction codes is positive. -/
instance plusNDir_neZero (r : ℕ) : NeZero ((r + 1) * Fintype.card 𝐏) :=
  ⟨Nat.mul_ne_zero (Nat.succ_ne_zero r) (@Fintype.card_ne_zero _ _ ⟨1⟩)⟩

/-- **The code of the direction of a value of the disc of a key at an input** (the map `dirCodeC` of the fold): the
pair of the top label of the disc and the index of the direction of the value in the
list of the directions of the expansion. -/
def plusDirCodeC (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    (x : Input D) → DiscKey → PlusTextLabels X (plusFoldText X S x) → (𝐌).PRow →
      Fin ((plusDirR X Cf finite N + 1) * Fintype.card 𝐏) :=
  dirCodeOfKeys (plusDir X Cf finite N) (plusTopOf X Kd S)

/-! ## The direction classes are label congruences -/

/-- **At a closed text, the code of the direction of the value of a key is a label congruence of its set `R`**
(Lemma 14.36, 'same value' preserved, from the ring of four discs, Lemma 14.55). -/
theorem plusKey_text_congruence (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (k : DiscKey) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)),
      (∀ r₀ t, o = some ⟨r₀, t⟩ → (Kd r₀ t k).Facts N) →
      LabelCongruence φ (fun z => plusTextDom X words o z ∧
          ∃ ℓ, plusTextNames X o z = some ℓ ∧ plusKeyVal X Kd o k ℓ ≠ 0)
        (fun z => (plusTextNames X o z).elim 0
          fun ℓ => dirCodeSucc (plusDir X Cf finite N) (plusKeyTop X Kd o k ℓ) (plusKeyVal X Kd o k ℓ))
  | none, _ => by
      intro a b c a' b' c' _ _ _ _ _ _ _ _ _
      have e : Core.tupleTernaryOperation φ a b c = Core.tupleTernaryOperation φ a' b' c' :=
        funext fun i => Fin.elim0 i
      rw [e]
  | some ⟨r₀, t⟩, hK => by
      have F := hK r₀ t rfl
      set Kk := Kd r₀ t k with hKk
      set Inv := plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words with hInvDef
      set labM : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors Kk.expr) :=
        fun z => (𝐔).labelsToMirrors Kk.expr (Kk.labZ z) with hlabM
      set 𝔓 := fun z => discP (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) (labM z)
        with h𝔓
      set val := fun z => stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) Kk.lift ((𝐔).toMirrors Kk.expr) (labM z)
        Kk.front Kk.front_letters Kk.station with hval
      set top := fun z => Expr.top ((𝐔).toMirrors Kk.expr) (labM z) with htop
      obtain ⟨m, Υ, ρ, h₁, h₂, h₃, h₄⟩ := lemma_14_55_expansion Cf finite
        (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) hmal hfam (runWs X Cp r₀) t.hE words Kk.dflt Kk.lift
        F.reach ((𝐔).toMirrors Kk.expr) labM F.decorated
      let Rg : RingData (twPlanarFamily (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
          (𝐥𝐰)) (𝐀) (plusAct X (routeTyping X) (concExtra X))) (op := φ) Inv 𝔓
          (routeLetters X).K.complexEmbedding m := ⟨Υ, ρ, h₁, h₂, h₃, h₄⟩
      have finite' := plusFamily_rays_finite Cf finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) (𝐝 * 𝐝)
      have hInv : PreservesRelation φ Inv := plusInv_preserved (le_refl _) _ _ t.hE hmal hfam words
      have pos : ∀ z, Inv z → SymPlGH.Evaluation.Odd.Overlap.IsGram (𝔓 z) := fun z _ =>
        discP_isGram (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station _ (labM z)
      have hL : ∀ g, ValOpLink (K := (routeLetters X).K.K) (fun z => Inv z ∧ top z = g) val 𝔓 := fun g =>
        stationRow_valOpLink (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌𝐋) (plusTwist_laws X (routeTyping X) (concExtra X))
          Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) Kk.front Kk.front_letters (fun z => Inv z ∧ top z = g) labM g
          (fun z hz => hz.2) F.lines (fun z hz => F.selected z hz.1)
      have hlink := link_of_valOpLink finite' pos Rg val top hL
      have hx : ∀ z, lineDir (routeLetters X).K.K (val z) ∈ Set.range (plusDir X Cf finite N) := fun z =>
        plusDir_spec X Cf finite N Kk.lift Kk.expr (Kk.labZ z) F.port_le Kk.front Kk.front_letters F.lines Kk.station
      have hcode : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' →
          (dirCodeSucc (plusDir X Cf finite N) (top z) (val z) = dirCodeSucc (plusDir X Cf finite N) (top z') (val z') ↔
            top z = top z' ∧ lineDir (routeLetters X).K.K (val z) = lineDir (routeLetters X).K.K (val z')) :=
        fun z z' _ _ => dirCodeSucc_eq_iff (plusDir_injective X Cf finite N) (hx z) (hx z')
      have hTop : LabelCongruence φ (discSupport Inv 𝔓) top :=
        plusTop_labelCongruence (runWs X Cp r₀) t.hE words hmal hfam Kk.dflt Kk.lift ((𝐔).toMirrors Kk.expr) labM
          F.decorated (discSupport Inv 𝔓) (fun z hz => hz.1)
      have main := code_congruence finite' hfam hInv pos Rg val top (dirCodeSucc (plusDir X Cf finite N)) hcode hlink
        hTop
      refine labelCongruence_transport main ?_ (fun z hz => hz.1) hInv ?_
      · rintro z ⟨hz, ℓ, hn, hv⟩
        refine ⟨hz, ((hL (top z)).ne z ⟨hz, rfl⟩).mp ?_⟩
        have e : val z = Kk.val ℓ := by
          simp only [hval, hlabM, PlusKeyDisc.val]
          rw [F.names z ℓ hn]
        rw [e]
        exact hv
      · intro z hz
        obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r₀) t.hE words hz
        change (plusLab (runWs X Cp r₀) t.hE z).elim 0 _ = _
        rw [hℓ]
        change dirCodeSucc (plusDir X Cf finite N) (Expr.top ((𝐔).toMirrors Kk.expr)
          ((𝐔).labelsToMirrors Kk.expr (Kk.labK ℓ))) (Kk.val ℓ) = _
        simp only [htop, hval, hlabM, PlusKeyDisc.val]
        rw [F.names z ℓ hℓ]
        rfl

variable (discKeys : Input D → List DiscKey) (dflt : DiscKey)

/-- **The direction classes of the discs of `D⁺` are taken of label congruences** (the field `congDisc` of the fold,
Lemma 14.36): at every input and every entry of the list of the discs whose disc has its facts at the closed text of
the input, the code of the direction of the value (`plusDiscDirCode` at `plusDirCodeC`) is a label congruence of the set `R`
of the entry (`plusDiscSet`). -/
theorem plusDirMap_labelCongruence (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (x : Input D) (i : ℕ)
    (hK : ∀ r₀ t, plusFoldText X S x = some ⟨r₀, t⟩ → (Kd r₀ t ((discKeys x).getD i dflt)).Facts N) :
    LabelCongruence φ (plusDiscSet X S words (plusDiscVal X Kd S) x ((discKeys x).getD i dflt))
      (plusDiscDirCode X S (plusDiscVal X Kd S) (plusDirCodeC X Kd S Cf finite N) discKeys dflt x i) := by
  have e : plusDiscDirCode X S (plusDiscVal X Kd S) (plusDirCodeC X Kd S Cf finite N) discKeys dflt x i =
      fun z => (plusTextNames X (plusFoldText X S x) z).elim 0 fun ℓ =>
        dirCodeSucc (plusDir X Cf finite N) (plusKeyTop X Kd (plusFoldText X S x) ((discKeys x).getD i dflt) ℓ)
          (plusKeyVal X Kd (plusFoldText X S x) ((discKeys x).getD i dflt) ℓ) := by
    funext z
    cases hn : plusFoldNames X S x z with
    | none =>
        unfold plusDiscDirCode
        rw [hn]
        change (0 : Fin _) = (plusFoldNames X S x z).elim 0 _
        rw [hn]
        rfl
    | some ℓ =>
        rw [plusDiscDirCode_of_names X S _ _ _ _ hn]
        change _ = (plusFoldNames X S x z).elim 0 _
        rw [hn]
        rfl
  rw [e]
  exact plusKey_text_congruence X Kd Cf finite N hmal hfam _ (plusFoldText X S x) hK

end SymPlGH.Paper.Section14Record
