module

public import SymPlGH.Paper.Section14PlusTableGateParts
public import SymPlGH.Paper.Section14PlusTableReadH
public import SymPlGH.Paper.Section14PlusNamedFoldChecks
public import SymPlGH.Paper.Section14PlusDiscFamilyLabRoot

/-!
# Lemma 14.36 at the table of `D⁺`: the instance with the gate at the data of the root

The instance `plusTable_14_36_at_plus_gateH` with the entries with the gate printed by a program (`plusEntsGP`), the
codes of the entries as the map of the directions (`plusDirCodes`), the query of the labels from the names of the runs
(`plusQueryH_read_of_names`), no equality tests, and the top label and the values of the keys read at the data of the
root of every closed text (`PlusRootRead`, `plusFold_hrootv_rootRead_lab`): `plusTable_14_36_at_plus_rootRead`.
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

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (Δ : Input D → 𝐃𝐱) (leaf : 𝐃𝐱 → Bool) (stations : Input D → 𝐃𝐱 → List Step → List 𝐎)

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (PlusDiscKey X)) (plusGateKeys Δ leaf stations) r'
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
  (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) hKp hM h12 hid nk)

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)

/-! ## The named tuples of a closed text whose bridge names every tuple -/

section Named

/-- **At a tuple naming labels the forced names hold** when the forced names at every closed text hold everywhere. -/
theorem plusTextNamedOf_of_names (G : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)), (∀ r t, o = some ⟨r, t⟩ → ∀ z, G r t z) →
      ∀ (z : Fin (plusTextArity X o) → Fin 𝐝) (ℓ : PlusTextLabels X o), plusTextNames X o z = some ℓ →
        plusTextNamedOf X G o z
  | none, _, _, _, hn => by simp [plusTextNames] at hn
  | some ⟨r, t⟩, h, z, _, _ => h r t rfl z

end Named

variable [NeZero r'] {Kf : Type} [Field Kf] [Module Kf (plusML X (routeTyping X) (concExtra X)).PRow]
  (Sh : DiscShapes Kf (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List 𝐎)
  (nkP : Program (Input D) (List (PlusPairKey X)) (InputBits D) (listBitEncoding (pairKeyB X)))
  (hidP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (textLabelCount 𝐓𝐃))
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding (textLabelCount 𝐓𝐃)))
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
      ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (rd : Input D → (r : Record) → (t : PlusClosedText X Cp r) → PlusRootRead X r t)

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => ((Δ x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X S x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X S x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X S Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := st₀)

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X S Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X S Δ leaf stations 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X S words (plusGateDiscVal X S Δ 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝

set_option maxHeartbeats 4000000 in
/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the data of the root**: the instance with the root gate
(`plusTable_14_36_at_plus_gateH`) with the entries printed by `entsP` followed by the entry of the gate, the codes of
the entries as the map of the directions, the query of the labels from the keys with names printed by `nkP` and the
names of the runs printed by `hidP`, no equality tests, and the values and the top label of the keys read at the data
of the root of the closed text of every input (the key of the root `(Δ x, [], (1, c₀))`), whose bridge names every
tuple. -/
theorem plusTable_14_36_at_plus_rootRead
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hH : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j))
    (hst : ∀ x, stations x (Δ x) [] = st₀) (h₀ : 𝛚₀ ∈ st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length)
    (hnk : ∀ x, nkP.run x = nk x)
    (hhid : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j)
    (H : ℕ) (hout : ∀ s v cs, H < cs.length → out s v cs = 0) (hout₀ : ∀ v c, out s₀ v [c] = c)
    (hrow : ∀ x t (ht : t < (entsP.run x).length) (v : ℕ), ∀ p ∈ (entsP.run x)[t].row v, p < t)
    (hloc : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ v < r',
      (entsP.run x)[t].2.1 + v < (𝐋𝐲).discBase r' x)
    (hlen : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ v : Fin r',
      ((entsP.run x)[t].row v).length = Sh.holes (entsP.run x)[t].1 v)
    (hval : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ z, plusFoldDom X S words x z →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z =
        c • Sh.map (entsP.run x)[t].1 (choice x t z) (fun j => 𝐕 x (((entsP.run x)[t].row (choice x t z)).getD j 0) z))
    (hcodeD : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z))
    (hchoice : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ (v : Fin r') z,
      𝐑𝐃 x ((entsP.run x)[t].2.1 + v) z ↔ plusFoldDom X S words x z ∧ choice x t z = v)
    (hgiven : ∀ x t (ht : t < (entsP.run x).length) pcs, (entsP.run x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (htop : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z →
      plusFoldNames X S x z = some ℓ → 𝐝𝐕 x (Δ x, [], 𝛚₀) ℓ ≠ 0 →
      (𝐭𝐎 x ℓ ↔ topC (𝐂𝐝 x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]))
    (hcongD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]) (𝐂𝐝 x t))
    (hf : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → (rd x r t).LabFacts words (𝐤𝐲 x))
    (hok : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z, (rd x r t).B.ok z) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  obtain ⟨query, hread⟩ := plusQueryH_read_of_names X S x₀ restP hKp hM h12 hK hid words nk nkP hidP Sh 𝐄𝐆 chooseP
    out hnk hhid H hout
  obtain ⟨discP, hP⟩ := plusDiscGP_exists X S Cp₀ finite hcoupon x₀ restP Δ leaf stations 𝛚₀ nk labP Sh dir entsP
    topC s₀ st₀ hlabP hst hlenE
  have hrootv := plusFold_hrootv_rootRead_lab X (words := words) frZ dfl S rd 𝐤𝐲 hf
  refine plusTable_14_36_at_plus_gateH X S Cp₀ finite hcoupon (words := words) (x₀ := x₀) (restP := restP) (hK := hK)
    (hK1 := hK1) (hKS := hKS) (Δ := Δ) (leaf := leaf) (stations := stations) (ω₀ := 𝛚₀) (hKp := hKp) (hM := hM)
    (h12 := h12) (hid := hid) (nk := nk) (labP := labP) (dirMap := 𝐂𝐝) (query := query) (Sh := Sh) (dir := dir)
    (entsP := entsP) (discP := discP) (choice := choice) (discVal := 𝐝𝐕) (topOk := 𝐭𝐎) (code := 𝐂𝐝) (topC := topC)
    (s₀ := s₀) (st₀ := st₀) hlabP hH hst h₀ hlenE hread hP hrow hloc hlen hval hcodeD hchoice hgiven
    (fun _ _ _ _ _ _ => rfl)
    (fun x z => plusCodesG_root X S Cp₀ finite hcoupon x₀ restP Δ leaf stations 𝛚₀ nk labP Sh entsP topC s₀ st₀
      chooseP out hlabP hst h₀ hlenE hout₀ x z)
    htop hpresD hcongD (trivialFoldChecks (InputBits D) 𝛗 (plusFoldDom X S words) 1) ?_
  intro x z ℓ hd hn
  rw [hrootv x z ℓ hd hn]
  exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨plusTextNamedOf_of_names X (plusRootReadNamed X rd x)
    (plusFoldText X S x) (fun r t hx z => hok x r t hx z) z ℓ hn, h.2⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the data of the root**: the instance with the root gate
(`plusTable_14_36_at_plus_gateH`) with the entries printed by `entsP` followed by the entry of the gate, the codes of
the entries as the map of the directions, the query of the labels from the keys with names printed by `nkP` and the
names of the runs printed by `hidP`, no equality tests, and the values and the top label of the keys read at the data
of the root of the closed text of every input (the key of the root `(Δ x, [], (1, c₀))`), whose bridge names every
tuple; every entry given by its pieces. -/
theorem plusTable_14_36_at_plus_rootRead_given
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hH : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j))
    (hst : ∀ x, stations x (Δ x) [] = st₀) (h₀ : 𝛚₀ ∈ st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length)
    (hnk : ∀ x, nkP.run x = nk x)
    (hhid : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j)
    (H : ℕ) (hout : ∀ s v cs, H < cs.length → out s v cs = 0) (hout₀ : ∀ v c, out s₀ v [c] = c)
    (hrow : ∀ x t (ht : t < (entsP.run x).length) (v : ℕ), ∀ p ∈ (entsP.run x)[t].row v, p < t)
    (hsome : ∀ x t (ht : t < (entsP.run x).length), ∃ pcs, (entsP.run x)[t].2.2.2 = some pcs)
    (hcodeD : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z))
    (hgiven : ∀ x t (ht : t < (entsP.run x).length) pcs, (entsP.run x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (htop : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z →
      plusFoldNames X S x z = some ℓ → 𝐝𝐕 x (Δ x, [], 𝛚₀) ℓ ≠ 0 →
      (𝐭𝐎 x ℓ ↔ topC (𝐂𝐝 x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]))
    (hcongD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]) (𝐂𝐝 x t))
    (hf : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → (rd x r t).LabFacts words (𝐤𝐲 x))
    (hok : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z, (rd x r t).B.ok z) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  have hn : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → False := fun x t ht h => by
    obtain ⟨pcs, hp⟩ := hsome x t ht
    rw [hp] at h
    exact Option.some_ne_none _ h
  exact plusTable_14_36_at_plus_rootRead X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS Δ leaf stations hKp hM h12
    hid nk labP Sh dir entsP (fun _ _ _ => 0) topC s₀ st₀ nkP hidP chooseP out frZ dfl rd hlabP hH hst h₀ hlenE hnk
    hhid H hout hout₀ hrow (fun x t ht h => (hn x t ht h).elim) (fun x t ht h => (hn x t ht h).elim)
    (fun x t ht h => (hn x t ht h).elim) hcodeD (fun x t ht h => (hn x t ht h).elim) hgiven htop hpresD hcongD hf hok

end SymPlGH.Paper.Section14Record
