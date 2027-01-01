module

public import SymPlGH.Paper.Section14PlusTableInstance
public import SymPlGH.Paper.Section14PlusDiscNameKey
public import SymPlGH.Paper.Section14PlusFoldLayoutExtend

/-!
# Lemma 14.36 at the table of `D⁺`: the fold with the keys with names

The instance `plusTable_14_36_at_plus` with the keys with names of the discs of Rule 1 placed after the catalogue
(`nk x`): the layout has the label keys `0, …, |cat x| + |nk x| - 1` (`PlusFoldLayout.extendLab`), the maps of the first
part are `plusLabMapH`, the data of the strings are carried over (`PlusClsData.ofPrefix`), and the indices of the
labels are printed from a program of a list of that length (`plusIdxHP`) (`plusLayoutFold_at_plusH`).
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
  (DiscKey : Type) (discKeys : Input D → List DiscKey) (rootPos : Input D → ℕ)


/-- The maps of the label keys of the catalogue. -/
local notation "𝐋𝐌" => plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x

/-- The data of the strings at every input. -/
local notation "𝐃𝐭" => plusDtLy X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS DiscKey discKeys r' rootPos

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the keys with names. -/
local notation "𝐋𝐲𝐇" => (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  DiscKey discKeys r' rootPos).extendLab (fun x => ((plusCatP X S x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌𝐇" => plusLabMapH X hKp hM h12 hid words S hK (fun x => (plusCatP X S x₀ restP).run x) nk

/-- **The indices of the labels with the keys with names**, as a program: `2 k` at the place `k` of a list of the
length of the label keys. -/
def plusIdxHP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding) :=
  (mapFramedList (mulConstP 2 (projectFirst NB unitBitEncoding))).comp ((enumerateFramedList unitBitEncoding).comp labP)

theorem plusIdxHP_run (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (x : Input D) : (plusIdxHP labP).run x = ((𝐋𝐲𝐇).labKeys x).map fun k => 2 * (𝐋𝐲𝐇).labCode k := by
  have hm : ∀ p : ℕ × Unit, (mulConstP 2 (projectFirst NB unitBitEncoding)).run p = p.1 * 2 := fun p => by
    rw [mulConstP_run]; rfl
  have hR : (((𝐋𝐲𝐇).labKeys x).map fun k => 2 * (𝐋𝐲𝐇).labCode k) =
      (List.range (labP.run x).length).map fun k => 2 * k := by
    rw [hlabP]
    dsimp only [PlusFoldLayout.extendLab]
  rw [hR]
  simp only [plusIdxHP, Program.comp_run, mapFramedList_run, enumerateFramedList_run]
  exact (List.map_congr_left fun p _ => hm p).trans (mapIdx_pair_map_fst _)

/-- The number of keys of the second part for every node. -/
local notation "𝐌𝐜" => Fintype.card (plusGL X 𝐡𝐦 𝐡𝐟 × Equiv.Perm (ClassVariant D DL DR C) ×
  (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks) ×
  Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes))

/-- **The start of the third part of the layout with the keys with names**, as a program: `1 + n r′ + |nodes| M`. -/
def plusDiscBaseHP : Program (Input D) ℕ (InputBits D) NB :=
  natAddP (natAddP (constant _ NB 1) (natMulP ((lengthFramedList _).comp labP) (constant _ NB r')))
    (natMulP ((lengthFramedList _).comp (plusNodesDP X S)) (constant _ NB 𝐌𝐜))

theorem plusDiscBaseHP_run (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (x : Input D) : (plusDiscBaseHP X S Cp₀ finite hcoupon (r' := r') labP).run x = (𝐋𝐲𝐇).discBase r' x := by
  simp only [plusDiscBaseHP, natAddP_run, natMulP_run, constant_run, Program.comp_run, lengthFramedList_run, hlabP]
  dsimp only [PlusFoldLayout.discBase, PlusFoldLayout.clsBase, PlusFoldLayout.extendLab, plusFoldLy]
  simp [plusClsKeys]

/-- **The index of the member of the label key at the place `ℓ` and the value `v`**, as a program of the input, the
place and the value: `1 + ℓ r′ + v`. -/
def plusLabIdxP : Program (Input D × (ℕ × ℕ)) ℕ (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) NB :=
  natAddP (natAddP (constant _ NB 1) (natMulP ((projectFirst _ _).comp (projectSecond _ _)) (constant _ NB r')))
    ((projectSecond _ _).comp (projectSecond _ _))

theorem plusLabIdxP_run (x : Input D) (ℓ v : ℕ) :
    (plusLabIdxP (D := D) (r' := r')).run (x, (ℓ, v)) = (𝐋𝐲𝐇).labIdx r' x ℓ v := by
  simp only [plusLabIdxP, natAddP_run, natMulP_run, constant_run, Program.comp_run, projectFirst_run,
    projectSecond_run]
  dsimp only [PlusFoldLayout.labIdx]
  omega

/-- **The data of the strings at the layout with the keys with names** (`PlusClsData.ofPrefix` of `plusDtLy`). -/
def plusDtH (x : Input D) :
    PlusClsData (InputBits D) 𝐋𝐲𝐇 𝛗 (plusFoldDom X S words) 𝐋𝐌𝐇
      (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
      (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
      (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
      (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) x :=
  (𝐃𝐭 x).ofPrefix (fun x => ((plusCatP X S x₀ restP).run x).length + (nk x).length) 𝐋𝐌𝐇
    (fun _ _ => by simp only [plusFoldLy, List.getElem_range])
    (by simp only [plusFoldLy, List.length_range]; omega)
    (fun ℓ hℓ z _ => congrFun (plusLabMapH_lt X hKp hM h12 hid words S hK
      (fun x => (plusCatP X S x₀ restP).run x) nk x
      (by simp only [plusFoldLy, List.length_range] at hℓ; exact hℓ)) z)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲𝐇 𝛗 (plusFoldDom X S words) 𝐋𝐌𝐇
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon)
  (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS DiscKey discKeys rootPos hKp hM h12 hid nk)

variable (dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (discSet : (x : Input D) → DiscKey → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r'))
  (rootIdxP : Program (Input D) ℕ (InputBits D) NB)
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] (Sh : DiscShapes Kf Vf r') (dir : Fin r' → Vf)
  (ents : Input D → List (FoldDiscEntry Sh.count))
  (discP : Program (Input D × ℕ) (FoldDefs r') (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r'))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (val : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Vf)
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲𝐇).layoutRel r' (plusFoldDom X S words) 𝐋𝐌𝐇 𝐂𝐒𝐃 discSet dirMap

/-- **Lemma 14.36 (Support) at the table of `D⁺`, with the keys with names**: the assembly
`plusLayoutFold_discs` at the layout with the keys with names after the catalogue, the maps `plusLabMapH`, the data
of the strings `plusDtH` and the slot operation of the expansion; the indices of the labels are printed by
`plusIdxHP` from a list `labP` of the length of the label keys, and the names at the coordinates of the keys with names
are label congruences (`hH`). -/
def plusLayoutFold_at_plusH [NeZero r']
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hH : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j))
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r' 𝐋𝐌𝐇 dirMap x i a)
    (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (ents x) B)
    (hlenK : ∀ x, ((𝐋𝐲𝐇).discKeys x).length = (ents x).length)
    (hrow : ∀ x t (ht : t < (ents x).length) (v : ℕ), ∀ p ∈ (ents x)[t].row v, p < t)
    (hloc : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v < r',
      (ents x)[t].2.1 + v < (𝐋𝐲𝐇).discBase r' x)
    (hlen : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v : Fin r',
      ((ents x)[t].row v).length = Sh.holes (ents x)[t].1 v)
    (hval : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ z, plusFoldDom X S words x z →
      ∃ c : Kf, c ≠ 0 ∧ val x t z =
        c • Sh.map (ents x)[t].1 (choice x t z) (fun j => val x (((ents x)[t].row (choice x t z)).getD j 0) z))
    (hcodeD : ∀ x, ∀ t < (ents x).length, ∀ z, plusFoldDom X S words x z → val x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ val x t z = c • dir (code x t z))
    (hchoice : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ (v : Fin r') z,
      𝐑𝐃 x ((ents x)[t].2.1 + v) z ↔ plusFoldDom X S words x z ∧ choice x t z = v)
    (hgiven : ∀ x t (ht : t < (ents x).length) pcs, (ents x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲𝐇).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ val x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hset : ∀ x t (ht : t < ((𝐋𝐲𝐇).discKeys x).length) z,
      discSet x ((𝐋𝐲𝐇).discKeys x)[t] z ↔ plusFoldDom X S words x z ∧ val x t z ≠ 0)
    (hdirmap : ∀ x, ∀ t < (ents x).length, ∀ z, plusFoldDom X S words x z → val x t z ≠ 0 →
      dirMap x t z = code x t z)
    (hpresD : ∀ x t (ht : t < ((𝐋𝐲𝐇).discKeys x).length), PreservesRelation 𝛗 (discSet x ((𝐋𝐲𝐇).discKeys x)[t]))
    (hcongD : ∀ x t (ht : t < ((𝐋𝐲𝐇).discKeys x).length),
      LabelCongruence 𝛗 (discSet x ((𝐋𝐲𝐇).discKeys x)[t]) (dirMap x t))
    (hroot : ∀ x, rootIdxP.run x = (𝐋𝐲𝐇).rootIdx r' x)
    (hpos : ∀ x, (𝐋𝐲𝐇).rootPos x < ((𝐋𝐲𝐇).discKeys x).length)
    {target : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop}
    (hsupp : ∀ x z, target x z ↔ discSet x (((𝐋𝐲𝐇).discKeys x)[(𝐋𝐲𝐇).rootPos x]'(hpos x)) z) :
    SupportFoldProgram (InputBits D) 𝐝 r' 𝛗 (plusFoldArity X S) target :=
  plusLayoutFold_discs X S 𝐋𝐲𝐇 words 𝛗 𝐋𝐌𝐇 dirMap discSet query (plusIdxHP labP) rootIdxP
    (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
    (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
    (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
    (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon)
    (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS DiscKey discKeys rootPos hKp hM h12 hid nk)
    Sh dir ents discP choice val code
    𝐡𝐦 𝐡𝐟 (plusKeyLab_pos X hK) rfl (plusCodeN_injective X _) (plusCodeG_injective X 𝐡𝐦 𝐡𝐟 _)
    (plusIdxHP_run X S Cp₀ finite hcoupon x₀ restP DiscKey discKeys rootPos nk labP hlabP)
    (fun x _ _ => plusLabMapH_congruent X hKp hM h12 hid words S hK 𝐡𝐦 𝐡𝐟 _ nk hH x _) hread hP hlenK hrow hloc hlen
    hval hcodeD hchoice hgiven hset hdirmap hpresD hcongD hroot hpos hsupp

end SymPlGH.Paper.Section14Record
