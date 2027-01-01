module

public import SymPlGH.Paper.Section14PlusKeyDiscZCong
public import SymPlGH.Paper.Section14PlusKeyDiscOn

/-!
# The direction classes of the discs at the front numbers of the tuples, at a closed text (proof of Lemma 14.36)

As `Section14PlusKeyDiscZCong`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:

* `PlusKeyDiscZOn`, `PlusKeyDiscZOn.val`, `PlusKeyDiscZOn.Facts`: the disc of a key with the numbers of its front at the
  labels of the text and at the tuples, its value and its facts;
* `plusKeyZOn_text_congruence`: the code of the direction of its value is a label congruence;
* `PlusKeyDiscZOn.toZ`: at the closed text of the expansion of a record, the disc of a key of `Section14PlusKeyDiscZCong`,
  with the same value and facts (`PlusKeyDiscZOn.toZ_val`, `PlusKeyDiscZOn.Facts.toZ`).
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

/-! ## The disc of a key with its front numbers at the tuples -/

set_option maxHeartbeats 1000000 in
/-- **The disc of a key at a closed text, with the numbers of its front at the tuples** (Lemma 14.36, the list of the
discs; the value of a disc is read at the numbers that the runs carry at its front, Section 14.10): as `PlusKeyDisc`,
with the front numbers given at the labels of the text (`frontK`) and at the tuples (`frontZ`). -/
structure PlusKeyDiscZOn (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    (t : ClosedTextOn X ws c) (words : List GroupWordNode) where
  lift : Equiv.Perm 𝐕
  station : Fin (𝐌).blocks
  u : List (Fin (𝐔).letters)
  v : List (Fin (𝐔).letters)
  expr : Expr (𝐔).signature u v
  frontK : PlusTextLabOn t → TSel (𝐫𝐝)
  frontK_letters : ∀ ℓ, (frontK ℓ).letters = v
  frontZ : t.Tuple → TSel (𝐫𝐝)
  frontZ_letters : ∀ z, (frontZ z).letters = v
  labK : PlusTextLabOn t → Expr.Labels 𝐏 (𝐫𝐝) expr
  labZ : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) expr
  dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
    Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s))

variable {X} in
/-- **The value of the disc of a key at the labels of the text**, at the numbers of its front at the labels: the
station row of the image of `Δ` in the signature with mirrors (`val_Δ(z, ω)`). -/
def PlusKeyDiscZOn.val {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} {words : List GroupWordNode}
    (K : PlusKeyDiscZOn X r₀ t words) (ℓ : PlusTextLabOn t) : (𝐌).PRow :=
  stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) K.lift ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))
    (K.frontK ℓ) (K.frontK_letters ℓ) K.station

variable {X} in
/-- **The facts of the disc of a key with its front numbers at the tuples**: the station is reached; the port has at
most `N` letters; the letters of the front are lines; the labellings and the front numbers agree at the labels a tuple
names; the labelling by the tuples is decorated on `Inv` (Lemma 14.55), with its values in the selected part of the
front at the numbers of the tuple. -/
structure PlusKeyDiscZOn.Facts {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} {words : List GroupWordNode}
    (K : PlusKeyDiscZOn X r₀ t words) (N : ℕ) : Prop where
  reach : (𝐓𝐋𝐔).Reached (𝐌) K.lift K.station
  port_le : K.u.length ≤ N
  lines : ∀ tw : TSel (𝐫𝐝), tw.letters = K.v →
    ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ K.v K.lift), (𝐌).isLine y.1
  names : ∀ z ℓ, plusLab ws t.hE z = some ℓ → K.labZ z = K.labK ℓ ∧ K.frontZ z = K.frontK ℓ
  decorated : PlusDecorated ws t.hE words K.dflt K.lift ((𝐔).toMirrors K.expr)
    (fun z => (𝐔).labelsToMirrors K.expr (K.labZ z))
  selected : ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z →
    SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ K.u K.lift) K.lift
        ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labZ z)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (K.frontZ z) (leftLift (𝐓𝐋𝐔).σ K.v K.lift))


/-! ## The direction classes are label congruences -/

set_option maxHeartbeats 4000000 in
/-- **At a closed text, the code of the direction of the value of a key, at the numbers of its front at the tuples,
is a label congruence of its set `R`** (Lemma 14.36, 'same value' preserved, from the ring of four discs, Lemma 14.55).
-/
theorem plusKeyZOn_text_congruence {words : List GroupWordNode} (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) {r₀ : Record} {ws : WordProgram}
    {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c} (K : PlusKeyDiscZOn X r₀ t words) (F : K.Facts N) :
    LabelCongruence φ (fun z => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ K.val ℓ ≠ 0)
      (fun z => (plusLab ws t.hE z).elim 0
        fun ℓ => dirCodeSucc (plusDir X Cf finite N)
          (Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))) (K.val ℓ)) := by
  set Kk := K with hKk
  set Inv := plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words with hInvDef
  set labM : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors Kk.expr) :=
    fun z => (𝐔).labelsToMirrors Kk.expr (Kk.labZ z) with hlabM
  set 𝔓 := fun z => discP (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) (labM z)
    with h𝔓
  set val := fun z => stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) Kk.lift ((𝐔).toMirrors Kk.expr) (labM z)
    (Kk.frontZ z) (Kk.frontZ_letters z) Kk.station with hval
  set top := fun z => Expr.top ((𝐔).toMirrors Kk.expr) (labM z) with htop
  obtain ⟨m, Υ, ρ, h₁, h₂, h₃, h₄⟩ := lemma_14_55_expansion Cf finite
    (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) hmal hfam ws t.hE words Kk.dflt Kk.lift
    F.reach ((𝐔).toMirrors Kk.expr) labM F.decorated
  let Rg : RingData (twPlanarFamily (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
      (𝐥𝐰)) (𝐀) (plusAct X (routeTyping X) (concExtra X))) (op := φ) Inv 𝔓
      (routeLetters X).K.complexEmbedding m := ⟨Υ, ρ, h₁, h₂, h₃, h₄⟩
  have finite' := plusFamily_rays_finite Cf finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X)) (𝐝 * 𝐝)
  have hInv : PreservesRelation φ Inv := plusInv_preserved (le_refl _) _ _ t.hE hmal hfam words
  have pos : ∀ z, Inv z → SymPlGH.Evaluation.Odd.Overlap.IsGram (𝔓 z) := fun z _ =>
    discP_isGram (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) Kk.lift Kk.station _ (labM z)
  have hL : ∀ g, ValOpLink (K := (routeLetters X).K.K) (fun z => Inv z ∧ top z = g) val 𝔓 := fun g =>
    stationRow_valOpLink₂ (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌𝐋) (plusTwist_laws X (routeTyping X) (concExtra X))
      Kk.lift Kk.station ((𝐔).toMirrors Kk.expr) (fun z => Inv z ∧ top z = g) labM g
      (fun z hz => hz.2) Kk.frontZ Kk.frontZ_letters (fun z => F.lines (Kk.frontZ z) (Kk.frontZ_letters z))
      (fun z hz => F.selected z hz.1)
  have hlink := link_of_valOpLink finite' pos Rg val top hL
  have hx : ∀ z, lineDir (routeLetters X).K.K (val z) ∈ Set.range (plusDir X Cf finite N) := fun z =>
    plusDir_spec X Cf finite N Kk.lift Kk.expr (Kk.labZ z) F.port_le (Kk.frontZ z) (Kk.frontZ_letters z)
      (F.lines (Kk.frontZ z) (Kk.frontZ_letters z)) Kk.station
  have hcode : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' →
      (dirCodeSucc (plusDir X Cf finite N) (top z) (val z) = dirCodeSucc (plusDir X Cf finite N) (top z') (val z') ↔
        top z = top z' ∧ lineDir (routeLetters X).K.K (val z) = lineDir (routeLetters X).K.K (val z')) :=
    fun z z' _ _ => dirCodeSucc_eq_iff (plusDir_injective X Cf finite N) (hx z) (hx z')
  have hTop : LabelCongruence φ (discSupport Inv 𝔓) top :=
    plusTop_labelCongruence ws t.hE words hmal hfam Kk.dflt Kk.lift ((𝐔).toMirrors Kk.expr) labM
      F.decorated (discSupport Inv 𝔓) (fun z hz => hz.1)
  have main := code_congruence finite' hfam hInv pos Rg val top (dirCodeSucc (plusDir X Cf finite N)) hcode hlink
    hTop
  have hvalK : ∀ z ℓ, plusLab ws t.hE z = some ℓ → val z = Kk.val ℓ := by
    intro z ℓ hn
    obtain ⟨h1, h2⟩ := F.names z ℓ hn
    simp only [hval, hlabM, PlusKeyDiscZOn.val]
    rw [h1]
    exact stationRow_front_congr X _ _ h2 _ _ _
  refine labelCongruence_transport main ?_ (fun z hz => hz.1) hInv ?_
  · rintro z ⟨hz, ℓ, hn, hv⟩
    refine ⟨hz, ((hL (top z)).ne z ⟨hz, rfl⟩).mp ?_⟩
    rw [hvalK z ℓ hn]
    exact hv
  · intro z hz
    obtain ⟨ℓ, hℓ⟩ := plusLab_isSome ws t.hE words hz
    rw [hℓ]
    change dirCodeSucc (plusDir X Cf finite N) (Expr.top ((𝐔).toMirrors Kk.expr)
      ((𝐔).labelsToMirrors Kk.expr (Kk.labK ℓ))) (Kk.val ℓ) = _
    rw [← hvalK z ℓ hℓ]
    simp only [htop, hlabM]
    rw [(F.names z ℓ hℓ).1]
    rfl

/-! ## The closed text of the expansion of a record -/

variable {X} in
/-- At the closed text of the expansion of a record, the disc of a key with its front numbers at the tuples of
`Section14PlusKeyDiscZCong`. -/
def PlusKeyDiscZOn.toZ {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    (K : PlusKeyDiscZOn X r₀ t.toOn words) : PlusKeyDiscZ X r₀ t words :=
  ⟨K.lift, K.station, K.u, K.v, K.expr, K.frontK, K.frontK_letters, K.frontZ, K.frontZ_letters, K.labK, K.labZ,
    K.dflt⟩

theorem PlusKeyDiscZOn.toZ_val {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    (K : PlusKeyDiscZOn X r₀ t.toOn words) (ℓ : PlusTextLab X r₀ t) : K.toZ.val ℓ = K.val ℓ := rfl

theorem PlusKeyDiscZOn.Facts.toZ {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    {K : PlusKeyDiscZOn X r₀ t.toOn words} {N : ℕ} (F : K.Facts N) : K.toZ.Facts N :=
  ⟨F.reach, F.port_le, F.lines, F.names, F.decorated, F.selected⟩

end SymPlGH.Paper.Section14Record
