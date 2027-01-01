module

public import SymPlGH.Paper.Section14PlusKeyOnTGeom
public import SymPlGH.Paper.Section14PlusKeyCommPull
public import SymPlGH.Paper.Section14PlusKeyGraphRoot
public import SymPlGH.Paper.Section14PlusKeyGraphReads

/-!
# The block identity and the ring at the keys of a run

At the outcome, it suffices to verify the four-label laws at the reader and
coupon leaves of the expanded expression of the root.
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
/-- The block identity for the computed key at its actual front coordinates. -/
theorem plusKeySumOnT_comm_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : PlusClosedText X Cp r}
    (ρ : PlusRootRead X r t)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program ((𝚫).term (𝐊))) = some (⟨[], [], ρ.tD.E⟩, ρ.tD.ps))
    (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ))
    (hc : ∀ (j : Fin ρ.tD.ps.length) (i : Fin (𝐔).signature.coupons) l,
      (ρ.tD.ps.get j, i, l) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ρ.tD.E →
      CommOn4 (SlotWord4 𝐓𝐃 φ)
        (fun z => twSlotList (plusTau X (routeTyping X) (concExtra X))
          (decMember (textLabelCode 𝐓𝐃) (plusCodes 𝐰 ρ.tD.hE (ρ.B.tuple z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input i) ((𝐔).signature.output i) l))
        (combineTuple φ) 𝐈)
    (hr : ∀ j, j < Expr.arity ρ.tD.E → ∀ a l, (𝐓𝐋𝐔).kindAt 1 ρ.tD.E j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 𝐓𝐃 φ ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum 𝐰 ρ.tD.hE 𝐡𝐢𝐝 (ρ.B.tuple z) j a).val)
        (combineTuple φ) 𝐈)
    {k : PlusDiscKey X} (hk : k ∈ 𝐋' x) :
    PlusKeyComm φ (plusKeySumOnT X 𝐅 dfl ρ k) := by
  have hm := (mem_plusDiscList.mp hk).1
  have hex : ∃ d : PlusDiscAtDataOn X r ρ.tD, d.Valid 𝐡𝐢𝐝 k :=
    plusKeyValid_seam X H.concrete (t := ρ.tD) hR 𝐡𝐢𝐝 hm k.2.2
  refine plusKeySumOnT_comm_of_pull X 𝐅 dfl ρ k hex hmal hfam hrel
    (plusRootLab_decOp_pull ρ.tD.hE 𝐡𝐢𝐝 ρ.B.tuple hc hr)
    (plusSeamListKey_lift X H h (t := ρ.tD) hR 𝐡𝐢𝐝 hk) ?_
  intro d hd
  have hfv := (plusFrontVarsKindsOn_iff X r ρ.tD k.2.2.1 _ _).mp
    (plusKeySumOnT_front_run X H h ρ hR hk d hd)
  exact plusDecOp_readsLabN_pull (S := (𝐔).signature) ρ.tD.hE 𝐡𝐢𝐝 ρ.B.tuple hr k.2.2.1 d.v _ hfv

set_option maxHeartbeats 4000000 in
/-- Joint support and direction result on the original text at every key. -/
theorem plusKeySumOnT_pres_congr_run (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : PlusClosedText X Cp r}
    (ρ : PlusRootRead X r t)
    (hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program ((𝚫).term (𝐊))) = some (⟨[], [], ρ.tD.E⟩, ρ.tD.ps))
    (hmal : IsMalTsev φ) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ)
    (hrel : ∀ z ℓ, 𝐈 z → plusLab 𝐰 t.hE z = some ℓ →
      plusLab 𝐰 ρ.tD.hE (ρ.B.tuple z) = some (ρ.relabel ℓ))
    (hc : ∀ (j : Fin ρ.tD.ps.length) (i : Fin (𝐔).signature.coupons) l,
      (ρ.tD.ps.get j, i, l) ∈ Expr.couponLifts (𝐓𝐋𝐔).σ 1 ρ.tD.E →
      CommOn4 (SlotWord4 𝐓𝐃 φ)
        (fun z => twSlotList (plusTau X (routeTyping X) (concExtra X))
          (decMember (textLabelCode 𝐓𝐃) (plusCodes 𝐰 ρ.tD.hE (ρ.B.tuple z) j))
          (nodeTwist (𝐓𝐋𝐔).σ ((𝐔).signature.input i) ((𝐔).signature.output i) l))
        (combineTuple φ) 𝐈)
    (hr : ∀ j, j < Expr.arity ρ.tD.E → ∀ a l, (𝐓𝐋𝐔).kindAt 1 ρ.tD.E j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 𝐓𝐃 φ ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum 𝐰 ρ.tD.hE 𝐡𝐢𝐝 (ρ.B.tuple z) j a).val)
        (combineTuple φ) 𝐈)
    {k : PlusDiscKey X} (hk : k ∈ 𝐋' x) :
    PreservesRelation φ (fun z => 𝐈 z ∧ ∃ ℓ, plusLab 𝐰 t.hE z = some ℓ ∧
      plusRootValOn X 𝐅 dfl r ρ.tD k (ρ.relabel ℓ) ≠ 0) ∧
    LabelCongruence φ (fun z => 𝐈 z ∧ ∃ ℓ, plusLab 𝐰 t.hE z = some ℓ ∧
      plusRootValOn X 𝐅 dfl r ρ.tD k (ρ.relabel ℓ) ≠ 0)
      (fun z => (plusLab 𝐰 t.hE z).elim 0 fun ℓ =>
        dirCodeSucc (plusDir X Cf finite (plusPortBound X + 1))
          (plusRootTopOn X 𝐅 dfl r ρ.tD k (ρ.relabel ℓ)) (plusRootValOn X 𝐅 dfl r ρ.tD k (ρ.relabel ℓ))) :=
  plusKeyZOn_text_pres_congr_comm X Cf finite (plusPortBound X + 1) hmal hfam (plusKeySumOnT X 𝐅 dfl ρ k)
    (plusKeySumOnT_geom_run X H 𝐅 dfl h ρ hR hk)
    (plusKeySumOnT_comm_run X H dfl h ρ hR hmal hfam hrel hc hr hk)


end SymPlGH.Paper.Section14Record
