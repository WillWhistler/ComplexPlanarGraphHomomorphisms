module

public import SymPlGH.Paper.Section14PlusC3GateVals
public import SymPlGH.Paper.Section14PlusC3ProgramsSeam

/-!
# The facts `hgiven` of Rule 3 at the list with seams (proof of Lemma 14.36)

At the list of the fold at the root with seams (`plusRunList'`, the disc `plusRunDisc'`, the readout marker
`plusRunLeaf`, the stations `plusRunStations'`): the stations at an input with an outcome are those of the lifts of
the steps of the term of the disc of the root (`plusRunStations'_eq_of_outcome`); the disc paired by a pairing is the key
at the index of its position and station (`plusRunList'_pair_inner`); and the fact `hgiven` at a pairing, with the
pieces of `plusC3PiecesP_pair'`, follows from the values of the discs (`plusC3_hgiven_pair_seam`). At the disc of a bend
`plusC3_hgiven_bend_of_vals` applies as it stands.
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

variable (cands : Bool → List Letter) (ω₀ : (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))) × List Step × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (plusGateKeys (plusRunDisc' X S cands) (plusRunLeaf X) (plusRunStations' X S cands)) r'
  (fun x => (plusRunList' X S cands x).length)).extendLab
  (fun x => ((plusCatP X S x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 hid words S hK (fun x => (plusCatP X S x₀ restP).run x) nk

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon)
  (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))) × List Step × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)))
    (plusGateKeys (plusRunDisc' X S cands) (plusRunLeaf X) (plusRunStations' X S cands)) (fun x => (plusRunList' X S cands x).length) hKp hM h12 hid nk)

variable (dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r'))
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] (Sh : DiscShapes Kf Vf r') (dir : Fin r' → Vf)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (discP : Program (Input D × ℕ) (FoldDefs r') (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r'))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (discVal : (x : Input D) → (Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))) × List Step × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)) → PlusTextLabels X (plusFoldText X S x) → Vf)
  (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))


/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X S (plusRunDisc' X S cands) (plusRunLeaf X) (plusRunStations' X S cands) ω₀ discVal topOk

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X S words (plusGateDiscVal X S (plusRunDisc' X S cands) ω₀ discVal topOk)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 dirMap

/-- The discs of the expansion. -/
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))
/-- The catalogue of the expansion. -/
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
/-- The kit of the record. -/
local notation "𝐊𝐤" => recordKit X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)

/-- **The stations at the root with seams at an input with an outcome** are those of the lifts of the steps of the
term of the disc of the root. -/
theorem plusRunStations'_eq_of_outcome {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱}
    (hΔ : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊𝐤 r) cands 𝐊𝐤 r root = some Δ') :
    plusRunStations' X S cands x = plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (plusKinds 𝐂 r.program))) := by
  simp only [plusRunStations', plusRunStepLift', h, plusRunDisc'_eq X S cands h hΔ]

/-- **The disc paired by a pairing that is not capped is a key of the list with seams**, at the position followed by
`compL` and the same station, and it is the key at the index of that position and station. -/
theorem plusRunList'_pair_inner (x : Input D) {t : ℕ} (ht : t < (plusRunList' X S cands x).length) {d : 𝐃𝐱}
    {L Y R : List Letter} {pp : SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))}
    (hk : ((plusRunList' X S cands x)[t]).1 = .pairing d L Y R pp) (hl : plusRunLeaf X (.pairing d L Y R pp) = false) :
    ∃ hi : plusRunIndex' X S cands x (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL])
        ((plusRunList' X S cands x)[t]).2.2 < (plusRunList' X S cands x).length,
      (plusRunList' X S cands x)[plusRunIndex' X S cands x (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL])
        ((plusRunList' X S cands x)[t]).2.2] =
        (d, ((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL], ((plusRunList' X S cands x)[t]).2.2) := by
  refine plusRunIndex'_mem X S cands ?_
  have hm : (plusRunList' X S cands x)[t] ∈ plusDiscList (plusRunDisc' X S cands x) (plusRunLeaf X)
      (plusRunStations' X S cands x) := List.getElem_mem ht
  rw [mem_plusDiscList] at hm
  show (d, _, _) ∈ plusDiscList (plusRunDisc' X S cands x) (plusRunLeaf X) (plusRunStations' X S cands x)
  rw [mem_plusDiscList, plusRunStations'_compL S cands x d _ _]
  refine ⟨discPrunedFamily_pairing_inner _ _ ?_ hl, hm.2⟩
  rw [← hk]
  exact hm.1

/-- **The fact `hgiven` at a pairing, at the list with seams** (Rule 3 of the fold): at the key `t` of the list whose
disc is a pairing not marked by the readout marker, with the pieces of `plusC3PiecesP_pair'` (the set `R` of the disc
inside at the same station), when on the domain every tuple names labels and there the value of the disc of the pairing
is a nonzero multiple of that of the paired disc. -/
theorem plusC3_hgiven_pair_seam (x : Input D) {t : ℕ} (ht : t < (plusRunList' X S cands x).length) {d : 𝐃𝐱}
    {L Y R : List Letter} {pp : SymPlGH.Paper.Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))}
    (hk : ((plusRunList' X S cands x)[t]).1 = .pairing d L Y R pp) (hl : plusRunLeaf X (.pairing d L Y R pp) = false)
    (hnm : ∀ z, plusFoldDom X S words x z → ∃ ℓ, plusFoldNames X S x z = some ℓ)
    (hv : ∀ z ℓ, plusFoldDom X S words x z → plusFoldNames X S x z = some ℓ →
      ∃ c : Kf, c ≠ 0 ∧ discVal x ((plusRunList' X S cands x)[t]) ℓ =
        c • discVal x (d, ((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL], ((plusRunList' X S cands x)[t]).2.2) ℓ) :
    (∀ pc ∈ plusC3PairPieces 𝐋𝐲 (r := r') x (plusRunIndex' X S cands x
          (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL]) ((plusRunList' X S cands x)[t]).2.2),
        pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X S words x z ∧ ∃ pc ∈ plusC3PairPieces 𝐋𝐲 (r := r') x (plusRunIndex' X S cands x
          (((plusRunList' X S cands x)[t]).2.1 ++ [Step.compL]) ((plusRunList' X S cands x)[t]).2.2),
          ∀ j ∈ pc.2, 𝐑𝐃 x j z := by
  obtain ⟨hi, he⟩ := plusRunList'_pair_inner X S cands x ht hk hl
  refine plusC3_hgiven_pair_of_vals X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (plusRunDisc' X S cands)
    (plusRunLeaf X) (plusRunStations' X S cands) ω₀ hKp hM h12 hid nk dirMap (Kf := Kf) discVal topOk x
    (plusC3_pair_inner_lt' S cands x ht hk hl) ht hnm fun z ℓ hz hl' => ?_
  show ∃ c : Kf, c ≠ 0 ∧ discVal x ((plusRunList' X S cands x)[t]) ℓ = c • discVal x ((plusRunList' X S cands x)[_]) ℓ
  rw [he]
  exact hv z ℓ hz hl'

end SymPlGH.Paper.Section14Record
