module

public import SymPlGH.Paper.Section14PlusRootOcc
public import SymPlGH.Paper.Section14PlusRootInputBeta
public import SymPlGH.Paper.Section14PlusRotRegroupPlusOcc

/-! # Unkeyed variables of the rotated disc have trivial twist -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r

/-- The keys of the disc of the node `root` of the family with the seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The kit of the record. -/
local notation "𝐊" => recordKit X Cp.tagPeriod

/-- The keys of the disc of the node `root` of the family with the seams of `D⁺`. -/
local notation "𝐤𝐃ₛ" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

set_option maxHeartbeats 4000000
local notation "𝐓" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐁" => CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE
local notation "𝐅" => Fin (Fintype.card ((𝐓).OccVar tD.E (𝐁)))
local notation "𝐯" => (𝐓).occIdx tD.E (𝐁)

theorem rotNoneCoupon_twist {k : Fin (𝐔).signature.coupons} (hkn : RotNoneCoupon (concreteCat X) k)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    nodeTwist (𝐓).σ ((𝐔).signature.input k) ((𝐔).signature.output k) ρ = 1 := by
  obtain ⟨s, c, M, hw, hi | ha⟩ := hkn
  · have hb : c.1 ∈ (routeBanks X).banks s :=
      plusCatalogue_inclusion_bank X (routeBlocks X) (routeBanks X) (Option.isSome_iff_exists.mpr ⟨k, hi⟩)
    exact plus_inclusion_twist hi hw (plus_wire_bank hb hw).2 ρ
  · have hb : c.1 ∈ (routeBanks X).banks s :=
      plusCatalogue_inclusionAdj_bank X (routeBlocks X) (routeBanks X) (Option.isSome_iff_exists.mpr ⟨k, ha⟩)
    exact plus_inclusionAdj_twist ha hw (plus_wire_bank hb hw).2 ρ

theorem rootOcc_rotNone_coupon (cands : Bool → List Letter) {r : Record} (root : ℕ)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (v : Fin tD.ps.length) {i j : ℕ}
    (hv : 𝐤𝐃[v.val]? = some (.rot i j none)) :
    ∃ k, Expr.coordCoupon tD.E (tD.ps.get v) = some k ∧ RotNoneCoupon (concreteCat X) k := by
  have hF := discRotNone_root' (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) cands root tD.Δ
    hroot
  have hlen : tD.ps.length = (plusVarLeaves (flatten (concreteCat X) r.program
      (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by
    rw [plusVarCount_expandVars _ _ _ tD.hE]
    exact plusVarCount_eq_length _
  have hvl : v.val < (plusVarLeaves (flatten (concreteCat X) r.program
      (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length := by omega
  have hvk : v.val < 𝐤𝐃.length := by rw [hF.length_eq]; exact hvl
  have hR := (List.forall₂_iff_get.mp hF).2 v.val hvk hvl
  simp only [List.get_eq_getElem] at hR
  have hkey : 𝐤𝐃[v.val] = .rot i j none := by
    rw [List.getElem?_eq_getElem hvk] at hv
    exact Option.some.inj hv
  obtain ⟨k, hk, hkn⟩ := hR i j hkey
  obtain ⟨hm, hc⟩ := coordCoupon_of_leaf _ _ _ tD.hE v.val k (List.getElem?_eq_some_iff.mpr ⟨hvl, hk⟩)
  exact ⟨k, hc, hkn⟩

theorem rootOcc_rotNone_twist (cands : Bool → List Letter) {r : Record} (root : ℕ)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (f : 𝐅) {i j : ℕ}
    (hv : 𝐤𝐃[(𝐯 f).val]? = some (.rot i j none)) :
    plusOccTwist (𝐗) (runWs X Cp r) tD.hE f = 1 := by
  obtain ⟨k, hk, hkn⟩ := rootOcc_rotNone_coupon cands root tD hroot (𝐯 f) hv
  have he := (rootOcc_coord tD.hE f).1
  rw [hk] at he
  have he' := Option.some.inj he
  unfold plusOccTwist occTwist
  rw [← he']
  exact rotNoneCoupon_twist hkn _

theorem rootOcc_unkeyed_twist {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (f : 𝐅) (hv : keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃ₛ (𝐯 f) = none) :
    plusOccTwist (𝐗) (runWs X Cp r) tD.hE f = 1 := by
  obtain ⟨i,j,hij⟩ := keyVarMap_none_rotNone H h t tD hroot (𝐯 f) hv
  exact rootOcc_rotNone_twist (plusSeamCands X) root tD hroot f hij


end SymPlGH.Paper.Section14Record
