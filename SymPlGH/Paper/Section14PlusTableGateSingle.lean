module

public import SymPlGH.Paper.Section14PlusTableGateParts

/-!
# The entries with the gate: the list followed by one entry of the gate (proof of Lemma 14.36)

The entries with the gate (`plusEntsGP`) are the entries of the list followed by the entry of the gate, of the shape
`s₀` with the row `[rootPos]` at every choice (`plusEntsGP_gate_single`): the form of the entries with the gate used for
the code of the gate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

variable {W A Ω' : Type} [DecidableEq Ω'] (Δ : Input D → Disc W A) (leaf : Disc W A → Bool)
  (stations : Input D → Disc W A → List Step → List Ω') (ω₀ : Ω')

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (Disc W A × List Step × Ω')) (plusGateKeys Δ leaf stations) r'
  (fun x => (plusDiscList (Δ x) leaf (stations x)).length)).extendLab
  (fun x => ((plusCatP X S x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 hid words S hK (fun x => (plusCatP X S x₀ restP).run x) nk

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon)
  (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (Disc W A × List Step × Ω'))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) hKp hM h12 hid nk)

variable (dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r'))
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] (Sh : DiscShapes Kf Vf r') (dir : Fin r' → Vf)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (discP : Program (Input D × ℕ) (FoldDefs r') (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r'))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (discVal : (x : Input D) → (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf)
  (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List Ω')

/-- **The entries with the gate are the entries of the list followed by the entry of the gate**, of the shape `s₀`
with the row of the position of the root at every choice. -/
theorem plusEntsGP_gate_single
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hst : ∀ x, stations x (Δ x) [] = st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length) (x : Input D) :
    ∃ (l : List (FoldDiscEntry Sh.count)) (g : FoldDiscEntry Sh.count),
      (plusEntsGP X S Cp₀ finite hcoupon (ω₀ := ω₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC)
        (s₀ := s₀) (st₀ := st₀)).run x = l ++ [g] ∧
      l.length = (plusDiscList (Δ x) leaf (stations x)).length ∧ g.1 = s₀ ∧
      ∀ v : Fin r', g.row v = [plusRootPos (Δ x) leaf (stations x) ω₀] := by
  refine ⟨entsP.run x, plusGateEntryH X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ nk Sh topC s₀ x,
    plusEntsGP_run X S Cp₀ finite hcoupon (x₀ := x₀) (restP := restP) (Δ := Δ) (leaf := leaf)
      (stations := stations) (ω₀ := ω₀) (nk := nk) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC)
      (s₀ := s₀) (st₀ := st₀) hlabP hst hlenE x, hlenE x, rfl, fun v => ?_⟩
  unfold FoldDiscEntry.row plusGateEntryH
  simp [List.getD_eq_getElem?_getD, v.isLt]

end SymPlGH.Paper.Section14Record
