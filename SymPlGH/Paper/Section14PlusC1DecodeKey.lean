module

public import SymPlGH.Paper.Section14PlusC1DecodeFree
public import SymPlGH.Paper.Section14PlusC1KeyValRule1On
public import SymPlGH.Paper.Section14PlusHidTurnMapOn

/-!
# The local data and the condition of a key of Rule 1 at a closed text (proof of Lemma 14.36)

At a closed text `t`, let a key carry a disc (C1) standing in the closed expression (data `hex.choose`) whose expansion
is a composite `comp eΛ₀ eb₀` (`he₀`), with the labels `lab₀` of the disc carried along `he₀`. At the tuples of a
domain carried to any tuples `zD z` of `t`, the local data of the key are explicit functions of a local label that gives
the codes at the variables of the local tensor, the names of the runs at the listed turns and the numbers of the front
at the positions of the legs (`c1DecodeHyp_key`, the fact `C1DecodeHyp`), and the condition of `rule1Lam` is read off
the local label (`c1Cond_iff_key`, the field `hcond`), at the lift of the key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} {readers : Fin n → ℕ}
  {Z : Type}

/-- **A disc carried along an equality of expressions still stands at its position**, with its labels carried. -/
theorem discAt_castE {u' v' : List (Fin n)} {e₁ e₂ : Expr S u' v'} (h : e₁ = e₂)
    {lab' : Z → Expr.Labels G readers e₁} {r r' : H} {u v : List (Fin n)} {e : Expr S u v}
    {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)} {o : ℕ}
    (hd : DiscAt σ e₁ lab' r e lab p W o r') :
    DiscAt σ e₂ (fun z => cast (congrArg (Expr.Labels G readers) h) (lab' z)) r e lab p W o r' := by
  subst h
  exact hd

end Generic

section Key

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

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


variable (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))

/-- The labels of the disc of a key carried to the composite of its local tensor and its body. -/
local notation "𝐥𝐚𝐛₀" => fun y => cast (congrArg (Expr.Labels 𝐏 (𝐫𝐝)) he₀) (hex.choose.lab y)

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 at a closed text are explicit functions of the local label** (the fact
`C1DecodeHyp`; Lemmas 14.47, 14.50, 14.55): for a key whose disc stands in the closed text `t` (data `hex.choose`) with
expansion `comp eΛ₀ eb₀`, the readers at `Q` replaced, the code `a` of its body, the lift `k.2.2.1` of the key the lift
of the disc, and the tuples of a domain carried to any tuples `zD z` of `t`: where the local label `loc z` gives the
codes at the variables of the local tensor, the names of the runs at the listed turns covering its hidden readers and
the numbers `fz z` of the front at the positions of the legs, the labels of the local tensor are `c1MuLamOf` at the
local label, the items `c1ItemsE` and the last leg `c1TailE` at `numOf (loc z)`. -/
theorem c1DecodeHyp_key {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {w : List (Fin (𝐔).letters)}
    (eΛ₀ : Expr (𝐔).signature hex.choose.u w) (eb₀ : Expr (𝐔).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (hlift : k.2.2.1 = leftLift (𝐓𝐋𝐔).σ hex.choose.W 1)
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool)
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin t.ps.length, t.ps.get j ≠ i + 1 + hex.choose.o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 t.E (i + 1 + hex.choose.o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + hex.choose.o)
    {Z : Type} (dom : Z → Prop) (zD : Z → t.Tuple) (fz : Z → ℕ → ∀ a, Fin ((𝐫𝐝) a)) {Λs : Type} (loc : Z → Λs)
    (codeF : Λs → Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) (nmF : Λs → ℕ → Fin (textLabelCount 𝐓𝐃))
    (numOf : Λs → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hcode : ∀ z, dom z → ∀ j : Fin t.ps.length, hex.choose.o + 1 ≤ t.ps.get j →
      t.ps.get j < hex.choose.o + 1 + Expr.arity eΛ₀ →
      codeF (loc z) j = plusCodes ((concreteCat X).plusProgram r₀.program) t.hE (zD z) j)
    (hnm : ∀ z, dom z → ∀ m ∈ js, nmF (loc z) m = hid r₀ t (zD z) (wc.getD m 0))
    (hnum : ∀ z, dom z → ∀ m ∈ c1LegPosE a.1 a.2, fz z m = numOf (loc z) m) :
    C1DecodeHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) dom k.2.2.1 a.1 a.2
      (c1KeyLam hw lw b _ _ harr) (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))))
      (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))) (frontOfNums hex.choose.v (fz z))
        (frontOfNums_letters _ _))
      loc (c1MuLamOf t.E hw lw b Q harr hex.choose.o k.2.2.1 codeF (c1NameOfTurns wc js nmF))
      (fun l => c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) a.1 a.2 (numOf l))
      (fun l => c1TailE (R := 𝐓𝐃) (S := 𝐄) a.1 a.2 (numOf l)) := by
  rw [hlift]
  exact c1DecodeHyp_free hw lw b Q (hid r₀ t) (discAt_castE (𝐓𝐋𝐔).σ he₀ hex.choose_spec.2) harr wc js hcov dom zD
    fz loc codeF nmF numOf hcode hnm hnum

set_option maxHeartbeats 4000000 in
/-- **The condition of the map of Rule 1 at a key at a closed text is read off the local label** (the field `hcond` of
`SafeC1Facts`; Lemma 14.50): for the key as in `c1DecodeHyp_key`, with any decoding of its local data from the local
label and the list `kk z` the top label of the key, at every tuple of the domain, whatever the rows and the codes of
the discs of the body at their stations, the condition of `rule1Lam` at the lift of the key holds exactly where
`c1CondOf` holds at the local label. -/
theorem c1Cond_iff_key {r₀ : Record} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c} {k : PlusDiscKey X}
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) {w : List (Fin (𝐔).letters)}
    (eΛ₀ : Expr (𝐔).signature hex.choose.u w) (eb₀ : Expr (𝐔).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (hlift : k.2.2.1 = leftLift (𝐓𝐋𝐔).σ hex.choose.W 1)
    {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
    (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool)
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a)
    (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.output k))
      (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.input k)) (routeLetters X).K.K)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (𝐓𝐃).Reg (𝐓𝐃).Reg (routeLetters X).K.K)
    (c : Fin (𝐌).blocks)
    {Z : Type} (dom : Z → Prop) (zD : Z → t.Tuple)
    (fz : Z → ℕ → ∀ a, Fin ((𝐫𝐝) a)) {Λs : Type} (loc : Z → Λs)
    (μΛF : Λs → Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (c1KeyLam hw lw b _ _ harr))
    (itemsL : Λs → List (C1RItem (𝐔).withMirrors.signature (𝐓𝐃).Perms (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (𝐌).blocks))
    (tailL : Λs → C1RTail (𝐔).withMirrors.signature (𝐓𝐃).Perms (𝐫𝐝))
    (hdec : C1DecodeHyp (M := 𝐌) (𝐓𝐋𝐔) (𝐡𝐫) dom k.2.2.1 a.1 a.2
      (c1KeyLam hw lw b _ _ harr) (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))))
      (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))) (frontOfNums hex.choose.v (fz z))
        (frontOfNums_letters _ _))
      loc μΛF itemsL tailL)
    (kk : Z → (𝐓𝐃).Perms)
    (hkk : ∀ z, dom z → kk z = (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))).1)
    {r : ℕ} (ok : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (𝐌).blocks → Prop)
    (innerV : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (𝐌).blocks → Z →
      (𝐌).PRow)
    (code : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (𝐌).blocks → Z → Fin r) :
    ∀ z, dom z →
      (∀ j, ok j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) k.2.2.1 c a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z)))
        (frontOfNums hex.choose.v (fz z)) (frontOfNums_letters _ _)) j)) →
      (∀ j, innerV j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) k.2.2.1 c a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z)))
        (frontOfNums hex.choose.v (fz z)) (frontOfNums_letters _ _)) j) z ≠ 0) →
      (c1Cond (laws := plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) mat A (𝐚𝐜𝐭) k.2.2.1 a.1 a.2
          (c1KeyLam hw lw b _ _ harr)
          (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))))
          kk
          (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))) (frontOfNums hex.choose.v (fz z))
            (frontOfNums_letters _ _)) z ↔
        (fun l (_ : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin r) =>
          c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) mat A (𝐚𝐜𝐭) k.2.2.1 a.1 a.2
            (c1KeyLam hw lw b _ _ harr)
            μΛF itemsL tailL l) (loc z)
          (fun j => code j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) k.2.2.1 c a.1 a.2 (c1KeyLab hw lw b _ _ harr
            (c1PlusMu Q (𝐥𝐚𝐛₀ (zD z))) (frontOfNums hex.choose.v (fz z)) (frontOfNums_letters _ _)) j) z)) := by
  rw [hlift] at hdec ⊢
  exact c1Cond_iff_free hw lw b Q (hid r₀ t) (discAt_castE (𝐓𝐋𝐔).σ he₀ hex.choose_spec.2) harr mat A c dom zD fz loc
    μΛF itemsL tailL hdec kk hkk ok innerV code

end Key

section Names

open SymPlGH.Core SymPlGH.Paper.WireSystemRoute SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC addP addP_run)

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)
/-- The chains of letters of a text with their pairs. -/
local notation "𝐏𝐂" => PairChainOK (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1
/-- The input of the program of the pair indices: an input and a coordinate. -/
local notation "𝐈𝐂" => prodBitEncoding (InputBits D) NB

/-! ## The witnessed coordinates on a set of tuples -/

set_option maxHeartbeats 4000000

variable (x₀ : 𝐒𝐥)

set_option maxHeartbeats 4000000 in
/-- **The names read off the local label at the listed turns are the names of the disc of the root there** (Lemma
14.36, Lemma 14.55 (b)): at a closed text `t` of an outcome of the fold, for tuples of a domain carried into a set `Z`
inside `Inv` of `T` on which the letter map `lm` matches the steps of the chains (the hypotheses of
`plusHidR_eq_discOn`), when every listed turn `m` is witnessed on `Z` with the pair index `iOf m` and the local label
gives the names from the search there, it gives the names of the disc of the root at the turn coordinates `wc`. -/
theorem c1Hnm_of_hidR (words : List GroupWordNode) {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (ho : plusFoldText X S x = some ⟨r, t⟩) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    (Z : plusTextTupleOf t.hE → Prop) (hZ : ∀ zT, Z zT → plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : ∀ zT, Z zT → 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (List.ofFn (plusCodes (𝐰) t.hE zT))
      (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ zT, Z zT → ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT)
    (f : ℕ → ℕ) (wc js : List ℕ) (iOf : ℕ → ℕ)
    (hw : ∀ m ∈ js, PlusTurnWitOn X t tD Z lm (wc.getD m 0) (f (wc.getD m 0)))
    (hi : ∀ m ∈ js, plusTurnTau X B f (wc.getD m 0) = some (iOf m))
    {Y : Type} (dom : Y → Prop) (zT : Y → plusTextTupleOf t.hE) (hdZ : ∀ y, dom y → Z (zT y))
    {Λs : Type} (loc : Y → Λs) (nmF : Λs → ℕ → Fin (textLabelCount 𝐃))
    (hnmT : ∀ y, dom y → ∀ m ∈ js, nmF (loc y) m = hidR X (plusHidR X x₀) r t (zT y) (iOf m)) :
    ∀ y, dom y → ∀ m ∈ js, nmF (loc y) m = plusTextHidOf (𝐰) tD.hE (B.tuple (zT y)) (wc.getD m 0) := by
  intro y hy m hm
  rw [hnmT y hy m hm]
  exact plusHidR_eq_discOn X S x₀ words ho tD B dflt honeD lm Z hZ hsim hvar hcodes f (hw m hm) (hi m hm)
    (hdZ y hy)

end Names

end SymPlGH.Paper.Section14Record
