module

public import SymPlGH.Paper.Section14PlusTableRootGateH
public import SymPlGH.Paper.Section14PlusC3Pieces

/-!
# Rule 3 of the fold at the layout of `D⁺` with the root gate (proof of Lemma 14.36)

The entries of Rule 3 (Lemma 14.52) are given entries of the list of the fold at the layout with the root gate and
the keys with names (`plusTable_14_36_at_plus_gateH`). The set `R` of an earlier key is the support of its value on
the domain (`plusGateH_rel_disc`), and the fact `hgiven` of that instance holds at the disc of a bend
(`plusC3_hgiven_bend`), at a pairing (`plusC3_hgiven_pair`) and at a bend into the front (`plusC3_hgiven_front`), with
the pieces of `Section14PlusC3Pieces`.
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


/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X S Δ leaf stations ω₀ discVal topOk

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X S words (plusGateDiscVal X S Δ ω₀ discVal topOk)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 dirMap

/-- **The set `R` of an earlier key at the layout with the root gate** is the support of its value on the domain. -/
theorem plusGateH_rel_disc (x : Input D) {t' : ℕ} (ht' : t' < (plusDiscList (Δ x) leaf (stations x)).length)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    𝐑𝐃 x ((𝐋𝐲).discIdx r' x t') z ↔ plusFoldDom X S words x z ∧ 𝐕 x t' z ≠ 0 := by
  have hk : t' < ((𝐋𝐲).discKeys x).length := by
    dsimp only [PlusFoldLayout.extendLab, plusFoldLy]; rw [length_plusGateKeys]; omega
  rw [(𝐋𝐲).layoutRel_disc r' x hk]
  have hk' : t' < (plusGateKeys Δ leaf stations x).length := by rw [length_plusGateKeys]; omega
  have e : ((𝐋𝐲).discKeys x)[t']'hk = (plusGateKeys Δ leaf stations x)[t']'hk' := rfl
  rw [e]
  exact plusGateSet_iff X S words Δ leaf stations ω₀ discVal topOk x t' hk' z

/-- The directions of the layout with the root gate are `r'`. -/
theorem plusGateH_nDir : (𝐋𝐲).nDir = r' := by
  dsimp only [PlusFoldLayout.extendLab, plusFoldLy]

/-- The label key number `i` of the layout with the root gate is read at `i`. -/
theorem plusGateH_labCode (x : Input D) {i : ℕ} (hi : i < ((𝐋𝐲).labKeys x).length) :
    (𝐋𝐲).labCode (((𝐋𝐲).labKeys x)[i]'hi) = i :=
  List.getElem_range (n := ((plusCatP X S x₀ restP).run x).length + (nk x).length) hi

/-- The label keys of the layout with the root gate are the catalogue followed by the keys with names. -/
theorem plusGateH_labKeys_length (x : Input D) :
    ((𝐋𝐲).labKeys x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length := by
  dsimp only [PlusFoldLayout.extendLab, plusFoldLy]
  simp

/-- **The fact `hgiven` at the disc of a bend** (Rule 3 of the fold): its value does not vanish on the domain. -/
theorem plusC3_hgiven_bend (x : Input D) (t : ℕ) (hκ : ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0) :
    (∀ pc ∈ plusC3BendPieces, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X S words x z ∧ ∃ pc ∈ plusC3BendPieces, ∀ j ∈ pc.2, 𝐑𝐃 x j z :=
  ⟨plusC3BendPieces_bounds 𝐋𝐲 x t, fun z => plusC3BendPieces_iff 𝐋𝐲 x (𝐕 x t) hκ z⟩

/-- **The fact `hgiven` at a pairing** (Rule 3 of the fold): the disc inside at the same station is the earlier key
`t'`, and the value is a nonzero multiple of its value. -/
theorem plusC3_hgiven_pair (x : Input D) {t t' : ℕ} (ht' : t' < t)
    (ht : t < (plusDiscList (Δ x) leaf (stations x)).length)
    (hval : ∀ z, plusFoldDom X S words x z → ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • 𝐕 x t' z) :
    (∀ pc ∈ plusC3PairPieces 𝐋𝐲 (r := r') x t', pc.1 = [] ∧
        ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X S words x z ∧ ∃ pc ∈ plusC3PairPieces 𝐋𝐲 (r := r') x t', ∀ j ∈ pc.2, 𝐑𝐃 x j z :=
  ⟨plusC3PairPieces_bounds 𝐋𝐲 (plusGateH_nDir X S Cp₀ finite hcoupon x₀ restP Δ leaf stations nk) x ht',
    fun z => plusC3PairPieces_iff 𝐋𝐲 x t' (𝐕 x t) (𝐕 x t') hval
      (fun z => plusGateH_rel_disc X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS Δ leaf stations ω₀ hKp hM h12
        hid nk dirMap discVal topOk x (by omega) z) z⟩

/-- **The fact `hgiven` at a bend into the front** (Rule 3 of the fold): the label key number `iN` reads the code of
the name of the bent letter, the codes of distinct names differ, the disc inside at the station that the matching of
the letter at the number named `a` gives is the earlier key `pR a`, and the value is a nonzero multiple of the value of
that key for the name of the letter. -/
theorem plusC3_hgiven_front [NeZero r'] {Nm : Type} [Fintype Nm] (x : Input D) (t : ℕ)
    (ht : t < (plusDiscList (Δ x) leaf (stations x)).length) (iN : ℕ)
    (hiN : iN < ((plusCatP X S x₀ restP).run x).length + (nk x).length) (codeN : Nm → Fin r')
    (hcode : Function.Injective codeN) (pR : Nm → ℕ) (hR : ∀ a, pR a < t)
    (name : (Fin (plusFoldArity X S x) → Fin 𝐝) → Nm)
    (hname : ∀ z, plusFoldDom X S words x z → 𝐋𝐌 x iN z = codeN (name z))
    (hval : ∀ z, plusFoldDom X S words x z → ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • 𝐕 x (pR (name z)) z) :
    (∀ pc ∈ plusC3FrontPieces 𝐋𝐲 x iN codeN pR, pc.1 = [] ∧
        ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X S words x z ∧ ∃ pc ∈ plusC3FrontPieces 𝐋𝐲 x iN codeN pR, ∀ j ∈ pc.2, 𝐑𝐃 x j z := by
  have hiN' : iN < ((𝐋𝐲).labKeys x).length := by
    rw [plusGateH_labKeys_length X S Cp₀ finite hcoupon x₀ restP Δ leaf stations nk]; exact hiN
  refine ⟨plusC3FrontPieces_bounds 𝐋𝐲 (plusGateH_nDir X S Cp₀ finite hcoupon x₀ restP Δ leaf stations nk) x iN hiN'
    codeN pR t hR, fun z => plusC3FrontPieces_iff 𝐋𝐲 (Nat.pos_of_ne_zero (NeZero.ne r')) x iN hiN' codeN hcode pR
      name (𝐕 x t) (fun a => 𝐕 x (pR a)) (fun z hz => ?_) hval (fun a z => plusGateH_rel_disc X S Cp₀ finite hcoupon
        words x₀ restP hK hK1 hKS Δ leaf stations ω₀ hKp hM h12 hid nk dirMap discVal topOk x (by
          have := hR a; omega) z) z⟩
  rw [plusGateH_labCode X S Cp₀ finite hcoupon x₀ restP Δ leaf stations nk x hiN']
  exact hname z hz

end SymPlGH.Paper.Section14Record
