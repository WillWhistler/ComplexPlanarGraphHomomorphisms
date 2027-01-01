module

public import SymPlGH.Paper.Section14PlusKeyCommLaws
public import SymPlGH.Paper.Section14PlusKeyTopAt
public import SymPlGH.Paper.Section14PlusFoldLabelMaps
public import SymPlGH.Paper.Section14PlusTableRootGate

/-!
# The top label and direction congruences on the keys of a fold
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
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

variable {words : List GroupWordNode}
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

attribute [local instance] Classical.propDecidable

local notation "𝐰" => runWs X Cp r
local notation "𝐊" => plusKinds (concreteCat X) r.program
local notation "𝚫" => plusRunDisc' X H.concrete (plusSeamCands X) x


open SymPlGH.Core (LabelCongruence)
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐈" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) 𝐰 t.hE words
local notation "𝐅" => plusSeamFrZ X (Cp := Cp)
local notation "𝐡𝐢𝐝" => plusHidOn X r ρ.tD

variable {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}


set_option maxHeartbeats 4000000 in
/-- The expansion of the root at the text, the label bridge, and the two local commutation laws. -/
structure PlusKeyRootPass (words : List GroupWordNode) (φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝)
    (x : Input D) {r : Record} {t : PlusClosedText X Cp r} (ρ : PlusRootRead X r t) : Prop where
  hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program ((𝚫).term (𝐊))) = some (⟨[], [], ρ.tD.E⟩, ρ.tD.ps)
  hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ)
  hc : ∀ (j : Fin ρ.tD.ps.length) (i : Fin (𝐔).signature.coupons) l,
      (ρ.tD.ps.get j, i, l) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ρ.tD.E →
      CommOn4 (SlotWord4 𝐓𝐃 φ)
        (fun z => twSlotList (plusTau X (routeTyping X) (concExtra X))
          (decMember (textLabelCode 𝐓𝐃) (plusCodes 𝐰 ρ.tD.hE (ρ.B.tuple z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input i) ((𝐔).signature.output i) l))
        (combineTuple φ) 𝐈
  hr : ∀ j, j < Expr.arity ρ.tD.E → ∀ a l, (𝐓𝐋𝐔).kindAt 1 ρ.tD.E j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 𝐓𝐃 φ ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum 𝐰 ρ.tD.hE 𝐡𝐢𝐝 (ρ.B.tuple z) j a).val)
        (combineTuple φ) 𝐈

variable (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType)
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)

include Cf finite

local notation "𝐒" => H.concrete
local notation "𝐨" x => plusFoldText X 𝐒 x
local notation "𝐕𝐥" x => plusRootReadVal X 𝐅 dfl rd x (words := words)
local notation "𝐓𝐩" x => fun r t k ℓ => plusRootTopOn X 𝐅 dfl r (rd x r t).tD k
  ((rd x r t).relabel ℓ) (words := words)
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) => plusTextValOf X (𝐕𝐥 x) (𝐨 x) k
local notation "𝐓𝐨𝐩" => plusKeyTopAt X 𝐅 dfl 𝐒 rd (words := words)
local notation "𝐃𝐢𝐫" => lineDir (routeLetters X).K.K

set_option maxHeartbeats 4000000 in
/-- On the original text the disc label and top are both read at the relabelled variables. -/
theorem plusKeySumOnT_text_laws (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (x : Input D) {k : PlusDiscKey X} (hk : k ∈ 𝐋' x)
    (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (hp : ∀ r t, o = some ⟨r, t⟩ → (∃ root, (𝐒.pieces.run x).outcome = some (r, root)) ∧
      PlusKeyRootPass X H words φ x (rd x r t)) :
    PlusKeyGateLaws φ (fun z => plusTextDom X words o z ∧
      ∃ ℓ, plusTextNames X o z = some ℓ ∧ plusTextValOf X (𝐕𝐥 x) o k ℓ ≠ 0)
      (fun z => (plusTextNames X o z).elim 1 (plusTextPermOf X (𝐓𝐩 x) o k))
      (fun z => 𝐃𝐢𝐫 ((plusTextNames X o z).elim 0 (plusTextValOf X (𝐕𝐥 x) o k))) := by
  rcases o with _ | ⟨r, t⟩
  · have hn : ∀ z : Fin (plusTextArity X (Cp := Cp) none) → Fin 𝐝, ∀ ℓ,
        plusTextNames X (Cp := Cp) none z ≠ some ℓ := fun _ _ => nofun
    constructor
    · rintro a b c ⟨-, ℓ, hℓ, -⟩
      exact (hn a ℓ hℓ).elim
    · rintro a b c a' b' c' ⟨-, ℓ, hℓ, -⟩
      exact (hn a ℓ hℓ).elim
    · rintro a b c a' b' c' ⟨-, ℓ, hℓ, -⟩
      exact (hn a ℓ hℓ).elim
  · obtain ⟨⟨root, h⟩, hR, hrel, hc, hr⟩ := hp r t rfl
    exact plusKeyZOn_gate_laws X Cf finite (plusPortBound X + 1) hmal hfam (plusKeySumOnT X 𝐅 dfl (rd x r t) k)
      (plusKeySumOnT_geom_run X H 𝐅 dfl h (rd x r t) hR hk)
      (plusKeySumOnT_comm_run X H dfl h (rd x r t) hR hmal hfam hrel hc hr hk)

set_option maxHeartbeats 4000000 in
/-- The set of each key is preserved, and the top and the pair of top and direction give congruences. -/
theorem plusKeySumOnT_fold_laws (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hp : ∀ x r t, (𝐨 x) = some ⟨r, t⟩ → PlusKeyRootPass X H words φ x (rd x r t))
    (x : Input D) {k : PlusDiscKey X} (hk : k ∈ 𝐋' x) :
    PlusKeyGateLaws φ (plusDiscSet X 𝐒 words 𝐝𝐕 x k) (𝐓𝐨𝐩 x k)
      (fun z => 𝐃𝐢𝐫 ((plusFoldNames X 𝐒 x z).elim 0 (𝐝𝐕 x k))) := by
  have ht : 𝐓𝐨𝐩 x k = fun z => (plusFoldNames X 𝐒 x z).elim 1 (plusTextPermOf X (𝐓𝐩 x) (𝐨 x) k) := by
    funext z
    unfold plusKeyTopAt
    cases plusFoldNames X 𝐒 x z <;> rfl
  rw [ht]
  exact plusKeySumOnT_text_laws X H dfl Cf finite rd hmal hfam x hk (𝐨 x)
    (fun r t hT => ⟨plusFoldText_outcome X 𝐒 hT, hp x r t hT⟩)


end SymPlGH.Paper.Section14Record
