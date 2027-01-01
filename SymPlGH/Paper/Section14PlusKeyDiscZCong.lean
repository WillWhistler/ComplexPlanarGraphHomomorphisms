module

public import SymPlGH.Paper.Section14PlusDirectionsPlusCong
public import SymPlGH.Paper.Section14PlusKeyDiscLink

/-!
# The direction classes of the discs of `D⁺` at the front numbers of the tuples (proof of Lemma 14.36)

The value of a disc is read at the numbers that the runs carry at its front (Section 14.10, 'The value of a disc'),
and these depend on the tuple. A key of the list of the discs is read, at a closed text, as a disc whose front numbers
are given at the labels of the text and at the tuples (`PlusKeyDiscZ`). When the labelling of every disc is decorated
on `Inv`, its values lie in the selected part of the front at the numbers of the tuple, and the labellings and front
numbers agree at the labels a tuple names (`PlusKeyDiscZ.Facts`), the ring of four discs (Lemma 14.55), with the link of
values and operators at fronts depending on the tuple (`stationRow_valOpLink₂`), gives that the code of the direction
of the value is a label congruence (`plusKeyZ_text_congruence`, `plusDirMapZ_labelCongruence`).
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
structure PlusKeyDiscZ (r₀ : Record) (t : PlusClosedText X Cp r₀) (words : List GroupWordNode) where
  lift : Equiv.Perm 𝐕
  station : Fin (𝐌).blocks
  u : List (Fin (𝐔).letters)
  v : List (Fin (𝐔).letters)
  expr : Expr (𝐔).signature u v
  frontK : PlusTextLab X r₀ t → TSel (𝐫𝐝)
  frontK_letters : ∀ ℓ, (frontK ℓ).letters = v
  frontZ : PlusTextTuple X r₀ t → TSel (𝐫𝐝)
  frontZ_letters : ∀ z, (frontZ z).letters = v
  labK : PlusTextLab X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) expr
  labZ : PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) expr
  dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
    Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s))

variable {X} in
/-- **The value of the disc of a key at the labels of the text**, at the numbers of its front at the labels: the
station row of the image of `Δ` in the signature with mirrors (`val_Δ(z, ω)`). -/
def PlusKeyDiscZ.val {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    (K : PlusKeyDiscZ X r₀ t words) (ℓ : PlusTextLab X r₀ t) : (𝐌).PRow :=
  stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) K.lift ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ))
    (K.frontK ℓ) (K.frontK_letters ℓ) K.station

variable {X} in
/-- **The facts of the disc of a key with its front numbers at the tuples**: the station is reached; the port has at
most `N` letters; the letters of the front are lines; the labellings and the front numbers agree at the labels a tuple
names; the labelling by the tuples is decorated on `Inv` (Lemma 14.55), with its values in the selected part of the
front at the numbers of the tuple. -/
structure PlusKeyDiscZ.Facts {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}
    (K : PlusKeyDiscZ X r₀ t words) (N : ℕ) : Prop where
  reach : (𝐓𝐋𝐔).Reached (𝐌) K.lift K.station
  port_le : K.u.length ≤ N
  lines : ∀ tw : TSel (𝐫𝐝), tw.letters = K.v →
    ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ K.v K.lift), (𝐌).isLine y.1
  names : ∀ z ℓ, plusLab (runWs X Cp r₀) t.hE z = some ℓ → K.labZ z = K.labK ℓ ∧ K.frontZ z = K.frontK ℓ
  decorated : PlusDecorated (runWs X Cp r₀) t.hE words K.dflt K.lift ((𝐔).toMirrors K.expr)
    (fun z => (𝐔).labelsToMirrors K.expr (K.labZ z))
  selected : ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z →
    SelectedIn (𝐥𝐰) ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ K.u K.lift) K.lift
        ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labZ z)) 1 1)
      ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) (K.frontZ z) (leftLift (𝐓𝐋𝐔).σ K.v K.lift))

/-- The station row does not see the proof that the front has the letters of the expression. -/
theorem stationRow_front_congr {ρ : Equiv.Perm 𝐕} {u v : List (Fin (𝐔).letters)}
    (e : Expr (𝐔).withMirrors.signature u v) (μ : Expr.Labels 𝐏 (𝐫𝐝) e) {tw tw' : TSel (𝐫𝐝)} (h : tw = tw')
    (hw : tw.letters = v) (hw' : tw'.letters = v) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ tw hw c = stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ tw' hw' c := by
  subst h
  rfl

/-! ## The values, the top labels and the codes at the inputs -/

variable {DiscKey : Type} {words : List GroupWordNode}
  (Kd : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → DiscKey → PlusKeyDiscZ X r₀ t words)

/-- **The value of the disc of a key at the labels of a closed text**, `0` without a closed text. -/
def plusKeyValZ : (o : Option (Σ r : Record, PlusClosedText X Cp r)) → DiscKey → PlusTextLabels X o → (𝐌).PRow
  | some ⟨r₀, t⟩, k, ℓ => (Kd r₀ t k).val ℓ
  | none, _, _ => 0

/-- **The top label of the disc of a key at the labels of a closed text**, `1` without a closed text. -/
def plusKeyTopZ : (o : Option (Σ r : Record, PlusClosedText X Cp r)) → DiscKey → PlusTextLabels X o → 𝐏
  | some ⟨r₀, t⟩, k, ℓ => Expr.top ((𝐔).toMirrors (Kd r₀ t k).expr)
      ((𝐔).labelsToMirrors (Kd r₀ t k).expr ((Kd r₀ t k).labK ℓ))
  | none, _, _ => 1

variable (S : Section14Concrete X Cp)

/-- **The value of the disc of a key at an input** (the map `discVal` of the sets of the discs). -/
def plusDiscValZ (x : Input D) (k : DiscKey) (ℓ : PlusTextLabels X (plusFoldText X S x)) : (𝐌).PRow :=
  plusKeyValZ X Kd (plusFoldText X S x) k ℓ

/-- **The top label of the disc of a key at an input** (the map `topOf` of the codes). -/
def plusTopOfZ (x : Input D) (k : DiscKey) (ℓ : PlusTextLabels X (plusFoldText X S x)) : 𝐏 :=
  plusKeyTopZ X Kd (plusFoldText X S x) k ℓ

/-- **The code of the direction of a value of the disc of a key at an input** (the map `dirCodeC` of the fold). -/
def plusDirCodeCZ (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ) :
    (x : Input D) → DiscKey → PlusTextLabels X (plusFoldText X S x) → (𝐌).PRow →
      Fin ((plusDirR X Cf finite N + 1) * Fintype.card 𝐏) :=
  dirCodeOfKeys (plusDir X Cf finite N) (plusTopOfZ X Kd S)

/-! ## The direction classes are label congruences -/

/-- **At a closed text, the code of the direction of the value of a key, at the numbers of its front at the tuples,
is a label congruence of its set `R`** (Lemma 14.36, 'same value' preserved, from the ring of four discs, Lemma 14.55).
-/
theorem plusKeyZ_text_congruence (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (k : DiscKey) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)),
      (∀ r₀ t, o = some ⟨r₀, t⟩ → (Kd r₀ t k).Facts N) →
      LabelCongruence φ (fun z => plusTextDom X words o z ∧
          ∃ ℓ, plusTextNames X o z = some ℓ ∧ plusKeyValZ X Kd o k ℓ ≠ 0)
        (fun z => (plusTextNames X o z).elim 0
          fun ℓ => dirCodeSucc (plusDir X Cf finite N) (plusKeyTopZ X Kd o k ℓ) (plusKeyValZ X Kd o k ℓ))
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
        (Kk.frontZ z) (Kk.frontZ_letters z) Kk.station with hval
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
        plusTop_labelCongruence (runWs X Cp r₀) t.hE words hmal hfam Kk.dflt Kk.lift ((𝐔).toMirrors Kk.expr) labM
          F.decorated (discSupport Inv 𝔓) (fun z hz => hz.1)
      have main := code_congruence finite' hfam hInv pos Rg val top (dirCodeSucc (plusDir X Cf finite N)) hcode hlink
        hTop
      have hvalK : ∀ z ℓ, plusLab (runWs X Cp r₀) t.hE z = some ℓ → val z = Kk.val ℓ := by
        intro z ℓ hn
        obtain ⟨h1, h2⟩ := F.names z ℓ hn
        simp only [hval, hlabM, PlusKeyDiscZ.val]
        rw [h1]
        exact stationRow_front_congr X _ _ h2 _ _ _
      refine labelCongruence_transport main ?_ (fun z hz => hz.1) hInv ?_
      · rintro z ⟨hz, ℓ, hn, hv⟩
        refine ⟨hz, ((hL (top z)).ne z ⟨hz, rfl⟩).mp ?_⟩
        rw [hvalK z ℓ hn]
        exact hv
      · intro z hz
        obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r₀) t.hE words hz
        change (plusLab (runWs X Cp r₀) t.hE z).elim 0 _ = _
        rw [hℓ]
        change dirCodeSucc (plusDir X Cf finite N) (Expr.top ((𝐔).toMirrors Kk.expr)
          ((𝐔).labelsToMirrors Kk.expr (Kk.labK ℓ))) (Kk.val ℓ) = _
        rw [← hvalK z ℓ hℓ]
        simp only [htop, hlabM]
        rw [(F.names z ℓ hℓ).1]
        rfl

variable (discKeys : Input D → List DiscKey) (dflt : DiscKey)

/-- **The direction classes of the discs of `D⁺` are taken of label congruences, at the front numbers of the tuples**
(the field `congDisc` of the fold, Lemma 14.36). -/
theorem plusDirMapZ_labelCongruence (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
    (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) (x : Input D) (i : ℕ)
    (hK : ∀ r₀ t, plusFoldText X S x = some ⟨r₀, t⟩ → (Kd r₀ t ((discKeys x).getD i dflt)).Facts N) :
    LabelCongruence φ (plusDiscSet X S words (plusDiscValZ X Kd S) x ((discKeys x).getD i dflt))
      (plusDiscDirCode X S (plusDiscValZ X Kd S) (plusDirCodeCZ X Kd S Cf finite N) discKeys dflt x i) := by
  have e : plusDiscDirCode X S (plusDiscValZ X Kd S) (plusDirCodeCZ X Kd S Cf finite N) discKeys dflt x i =
      fun z => (plusTextNames X (plusFoldText X S x) z).elim 0 fun ℓ =>
        dirCodeSucc (plusDir X Cf finite N) (plusKeyTopZ X Kd (plusFoldText X S x) ((discKeys x).getD i dflt) ℓ)
          (plusKeyValZ X Kd (plusFoldText X S x) ((discKeys x).getD i dflt) ℓ) := by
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
  exact plusKeyZ_text_congruence X Kd Cf finite N hmal hfam _ (plusFoldText X S x) hK

end SymPlGH.Paper.Section14Record
