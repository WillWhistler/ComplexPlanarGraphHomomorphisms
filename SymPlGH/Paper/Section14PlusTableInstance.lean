module

public import SymPlGH.Paper.Section14PlusFoldEnvAssembly
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDt

/-!
# Lemma 14.36 at the table of `D⁺`: the fold at the catalogue and the strings of `D⁺`

The assembly `plusLayoutFold_discs` at the layout of the catalogue of the label keys and of the keys of the nodes
(`plusFoldLy`), with the maps of the label keys of the catalogue (`plusLabMap`), the data of the strings of the closed
text at every input (`plusDtLy`), and the slot operation `φ` of the expansion with its facts (`plusDI_op`): the maps of
the first part are label congruences (`plusLabMap_congruent`), the codes of the names and of the bijections are
injective, and the number of direction codes is that of the labels. What remains are the programs of the indices of the
labels, of the query, of the discs and of the root, with the facts of the entries of the discs and of the root
(`plusTable_14_36_at_plus`).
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

/-- The layout of the fold at `D⁺`. -/
local notation "𝐋𝐲" => plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  DiscKey discKeys r' rootPos

/-- The maps of the label keys of the catalogue. -/
local notation "𝐋𝐌" => plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x

/-- The data of the strings at every input. -/
local notation "𝐃𝐭" => plusDtLy X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS DiscKey discKeys r' rootPos

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) 𝐃𝐭

/-- **The indices of the labels of the first part**, as a program: `2 k` at the place `k` of the catalogue. -/
def plusIdxP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding) :=
  (mapFramedList (mulConstP 2 (projectFirst NB (lKeyB X)))).comp
    ((enumerateFramedList (lKeyB X)).comp (plusCatP X S x₀ restP))

theorem mapIdx_pair_map_fst {α : Type} (l : List α) :
    ((l.mapIdx fun i a => (i, a)).map fun p => p.1 * 2) = (List.range l.length).map fun k => 2 * k := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [Nat.mul_comm]

/-- **The program of the indices of the labels prints the indices of the label keys of the layout.** -/
theorem plusIdxP_run (x : Input D) :
    (plusIdxP X S x₀ restP).run x = ((𝐋𝐲).labKeys x).map fun k => 2 * (𝐋𝐲).labCode k := by
  have hm : ∀ p : ℕ × LKey X, (mulConstP 2 (projectFirst NB (lKeyB X))).run p = p.1 * 2 := fun p => by
    rw [mulConstP_run]; rfl
  have hR : (((𝐋𝐲).labKeys x).map fun k => 2 * (𝐋𝐲).labCode k) =
      (List.range ((plusCatP X S x₀ restP).run x).length).map fun k => 2 * k := by
    dsimp only [plusFoldLy]
  rw [hR]
  simp only [plusIdxP, Program.comp_run, mapFramedList_run, enumerateFramedList_run]
  exact (List.map_congr_left fun p _ => hm p).trans (mapIdx_pair_map_fst _)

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
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 discSet dirMap

/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the catalogue and the strings of `D⁺`**: the assembly
`plusLayoutFold_discs` at the layout `plusFoldLy`, with the maps of the label keys of the catalogue, the data of
the strings `plusDtLy` and the slot operation of the expansion. Its remaining inputs: the programs of the indices of
the labels (`plusIdxP`), of the query (`hread`), of the discs (`hP`) and of the root (`hroot`), with the facts of the
entries of the discs and of the root. -/
theorem plusTable_14_36_at_plus [NeZero r']
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r' 𝐋𝐌 dirMap x i a)
    (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (ents x) B)
    (hlenK : ∀ x, ((𝐋𝐲).discKeys x).length = (ents x).length)
    (hrow : ∀ x t (ht : t < (ents x).length) (v : ℕ), ∀ p ∈ (ents x)[t].row v, p < t)
    (hloc : ∀ x t (ht : t < (ents x).length), (ents x)[t].2.2.2 = none → ∀ v < r',
      (ents x)[t].2.1 + v < (𝐋𝐲).discBase r' x)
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
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ val x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hset : ∀ x t (ht : t < ((𝐋𝐲).discKeys x).length) z,
      discSet x ((𝐋𝐲).discKeys x)[t] z ↔ plusFoldDom X S words x z ∧ val x t z ≠ 0)
    (hdirmap : ∀ x, ∀ t < (ents x).length, ∀ z, plusFoldDom X S words x z → val x t z ≠ 0 →
      dirMap x t z = code x t z)
    (hpresD : ∀ x t (ht : t < ((𝐋𝐲).discKeys x).length), PreservesRelation 𝛗 (discSet x ((𝐋𝐲).discKeys x)[t]))
    (hcongD : ∀ x t (ht : t < ((𝐋𝐲).discKeys x).length),
      LabelCongruence 𝛗 (discSet x ((𝐋𝐲).discKeys x)[t]) (dirMap x t))
    (hroot : ∀ x, rootIdxP.run x = (𝐋𝐲).rootIdx r' x)
    (hpos : ∀ x, (𝐋𝐲).rootPos x < ((𝐋𝐲).discKeys x).length)
    (hsupp : ∀ x z, plusFoldTable X S x z ≠ 0 ↔ discSet x (((𝐋𝐲).discKeys x)[(𝐋𝐲).rootPos x]'(hpos x)) z) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) :=
  Section14Concrete.plusTable_14_36_of_fold X S 𝐡𝐦 <|
  plusLayoutFold_discs X S 𝐋𝐲 words 𝛗 𝐋𝐌 dirMap discSet query (plusIdxP X S x₀ restP) rootIdxP
    (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
    (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
    (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
    (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) 𝐃𝐭 Sh dir ents discP choice val code
    𝐡𝐦 𝐡𝐟 (plusKeyLab_pos X hK) rfl (plusCodeN_injective X _) (plusCodeG_injective X 𝐡𝐦 𝐡𝐟 _)
    (plusIdxP_run X S Cp₀ finite hcoupon x₀ restP DiscKey discKeys rootPos)
    (fun x _ _ => plusLabMap_congruent X hK S 𝐡𝐦 𝐡𝐟 words _ x _) hread hP hlenK hrow hloc hlen hval hcodeD hchoice
    hgiven hset hdirmap hpresD hcongD hroot hpos hsupp

end SymPlGH.Paper.Section14Record
