module

public import SymPlGH.Paper.Section14PlusTableInstance
public import SymPlGH.Paper.Section14PlusFoldEnvRoot
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSet

/-!
# Lemma 14.36 at the table of `D⁺`: the keys of the list of the discs and the root

The instance `plusTable_14_36_at_plus` at the keys of the list of the discs (`plusDiscList`: every disc of the pruned
family with its position and its stations, from the innermost outwards), the position of the root at the base point
(`plusRootPos`), the program of the index of the root (`plusRootIdxP`), the sets of the keys the supports of the values
on `Inv` (`plusDiscSet`) and the values at the tuples those at the labels they name (`plusListValZ`): the index, the
position and the set of the root and the sets of the keys are discharged (`plusTable_14_36_at_plus_list`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

/-- The keys of the list of the discs at `D⁺`. -/
local notation "𝐋𝐲" => plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Disc W A × List Step × Ω') (fun x => plusDiscList (Δ x) leaf (stations x)) r'
  (fun x => plusRootPos (Δ x) leaf (stations x) ω₀)

/-- The maps of the label keys of the catalogue. -/
local notation "𝐋𝐌" => plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x

/-- The data of the strings at every input. -/
local notation "𝐃𝐭" => plusDtLy X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Disc W A × List Step × Ω')
  (fun x => plusDiscList (Δ x) leaf (stations x)) r' (fun x => plusRootPos (Δ x) leaf (stations x) ω₀)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) 𝐃𝐭

section KeyVal

variable {Vf : Type} [Zero Vf]

/-- **The value of the key at the position `t` at a tuple**: the value of its disc at its station at the labels that
the tuple names; `0` at a tuple naming no labels. -/
def plusListValZ (discVal : (x : Input D) → (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf)
    (x : Input D) (t : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝) : Vf :=
  match plusFoldNames X S x z with
  | some ℓ => discVal x ((plusDiscList (Δ x) leaf (stations x)).getD t (Δ x, [], ω₀)) ℓ
  | none => 0

omit [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)] [DecidableEq Ω'] in
/-- **The set of a key is the support of its value on `Inv`.** -/
theorem plusDiscSet_iff_listValZ
    (discVal : (x : Input D) → (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf)
    (x : Input D) (t : ℕ) (ht : t < (plusDiscList (Δ x) leaf (stations x)).length) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusDiscSet X S words discVal x (plusDiscList (Δ x) leaf (stations x))[t] z ↔
      plusFoldDom X S words x z ∧ plusListValZ X S Δ leaf stations ω₀ discVal x t z ≠ 0 := by
  unfold plusDiscSet plusListValZ
  rw [List.getD_eq_getElem _ _ ht]
  refine and_congr_right fun _ => ?_
  rcases plusFoldNames X S x z with _ | ℓ
  · simp
  · simp

end KeyVal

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
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (st₀ : List Ω')

/-- The values of the keys at the tuples. -/
local notation "𝐕𝐙" => plusListValZ X S Δ leaf stations ω₀ discVal

/-- The sets of the keys of the discs. -/
local notation "𝐃𝐒" => plusDiscSet X S words discVal

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 dirMap

/-- The number of keys of the second part for every node. -/
local notation "𝐌𝐜" => Fintype.card (plusGL X 𝐡𝐦 𝐡𝐟 × Equiv.Perm (ClassVariant D DL DR C) ×
  (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks) ×
  Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes))

/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the keys of the list of the discs**: the instance
`plusTable_14_36_at_plus` at the keys `plusDiscList` of the root disc `Δ x` with the stations `stations`, the root
at the base point `ω₀` (a station of the root disc, among the fixed stations `st₀`), the program `plusRootIdxP` of its
index, the entries printed by `entsP`, one for every key, the sets of the keys the supports of their values on `Inv`,
and the values at the tuples those of the discs at the labels named (`plusListValZ`). The support of the table is the
set of the root when the value of the root disc at the base point vanishes exactly where the table does. -/
theorem plusTable_14_36_at_plus_list [NeZero r']
    (hst : ∀ x, stations x (Δ x) [] = st₀) (h₀ : ω₀ ∈ st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length)
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r' 𝐋𝐌 dirMap x i a)
    (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (entsP.run x) B)
    (hrow : ∀ x t (ht : t < (entsP.run x).length) (v : ℕ), ∀ p ∈ (entsP.run x)[t].row v, p < t)
    (hloc : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ v < r',
      (entsP.run x)[t].2.1 + v < (𝐋𝐲).discBase r' x)
    (hlen : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ v : Fin r',
      ((entsP.run x)[t].row v).length = Sh.holes (entsP.run x)[t].1 v)
    (hval : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ z, plusFoldDom X S words x z →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕𝐙 x t z =
        c • Sh.map (entsP.run x)[t].1 (choice x t z) (fun j => 𝐕𝐙 x (((entsP.run x)[t].row (choice x t z)).getD j 0) z))
    (hcodeD : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕𝐙 x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕𝐙 x t z = c • dir (code x t z))
    (hchoice : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ (v : Fin r') z,
      𝐑𝐃 x ((entsP.run x)[t].2.1 + v) z ↔ plusFoldDom X S words x z ∧ choice x t z = v)
    (hgiven : ∀ x t (ht : t < (entsP.run x).length) pcs, (entsP.run x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ 𝐕𝐙 x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hdirmap : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕𝐙 x t z ≠ 0 →
      dirMap x t z = code x t z)
    (hpresD : ∀ x t (ht : t < (plusDiscList (Δ x) leaf (stations x)).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusDiscList (Δ x) leaf (stations x))[t]))
    (hcongD : ∀ x t (ht : t < (plusDiscList (Δ x) leaf (stations x)).length),
      LabelCongruence 𝛗 (𝐃𝐒 x (plusDiscList (Δ x) leaf (stations x))[t]) (dirMap x t))
    (hrootv : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldNames X S x z = some ℓ →
      (plusFoldTable X S x z ≠ 0 ↔ discVal x (Δ x, [], ω₀) ℓ ≠ 0)) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  have h₀' : ∀ x, ω₀ ∈ stations x (Δ x) [] := fun x => hst x ▸ h₀
  refine plusTable_14_36_at_plus X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Disc W A × List Step × Ω')
    (fun x => plusDiscList (Δ x) leaf (stations x)) (fun x => plusRootPos (Δ x) leaf (stations x) ω₀) dirMap 𝐃𝐒 query
    (plusRootIdxP (InputBits D) (plusCatP X S x₀ restP) (plusNodesDP X S) entsP r' 𝐌𝐜 st₀.length (st₀.idxOf ω₀))
    Sh dir entsP.run discP choice 𝐕𝐙 code hread hP (fun x => (hlenE x).symm) hrow hloc hlen hval hcodeD hchoice
    hgiven (fun x t ht z => plusDiscSet_iff_listValZ X S words Δ leaf stations ω₀ discVal x t ht z) hdirmap hpresD
    hcongD (fun x => ?_) (fun x => plusRootPos_lt (Δ x) leaf (stations x) (h₀' x)) (fun x z => ?_)
  · rw [plusRootIdxP_run]
    dsimp only [plusFoldLy, PlusFoldLayout.rootIdx, PlusFoldLayout.discIdx, PlusFoldLayout.discBase,
      PlusFoldLayout.clsBase, plusRootPos]
    simp [plusClsKeys, hlenE, hst x]
  · rw [plusDiscSet_root_supp X S words discVal (fun x => (Δ x, [], ω₀)) hrootv x z]
    dsimp only [plusFoldLy]
    exact iff_of_eq (congrArg (fun k => 𝐃𝐒 x k z) (plusDiscList_rootPos (Δ x) leaf (stations x) (h₀' x))).symm

end SymPlGH.Paper.Section14Record
