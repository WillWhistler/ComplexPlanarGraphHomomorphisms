module

public import SymPlGH.Paper.Section14PlusTableRootEntries

/-!
# Lemma 14.36 at the table of `D⁺`: the members of the label keys and of the direction classes

At the layout of the fold with the root gate and the keys with names, the member at the index of the label `l` of the
label key `i` is the set of the tuples of `Inv` at which the map of the key is `l` (`plusTable_layout_lab`), it comes
before the set `R` of every entry (`plusTable_labIdx_lt`), and the member at the direction class `κ` of the entry `i`
is the set of the tuples of `Inv` with a nonzero value whose code is `κ` (`plusTable_layout_dir`).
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
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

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

variable (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (s₁ : Fin 𝐝)

variable (hS : PlusRootStarts X S)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS)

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
/-- **The member of the label `l` of the label key `i` is the fibre of its map at `l`** on `Inv`. -/
theorem plusTable_layout_lab (x : Input D) {i : ℕ} (hi : i < ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    {l : ℕ} (hl : l < r') (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    𝐑𝐃 x ((𝐋𝐲).labIdx r' x i l) z ↔ plusFoldDom X S words x z ∧ (𝐋𝐌 x i z : ℕ) = l := by
  have hi' : i < ((𝐋𝐲).labKeys x).length := by
    simpa only [PlusFoldLayout.extendLab, List.length_range] using hi
  rw [congrFun ((𝐋𝐲).layoutRel_lab r' (NeZero.pos r') x hi' hl) z]
  simp only [PlusFoldLayout.extendLab, List.getElem_range]

/-- **The index of a label comes before the set `R` of every entry.** -/
theorem plusTable_labIdx_lt (x : Input D) {i : ℕ} (hi : i < ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    {l : ℕ} (hl : l < r') (t : ℕ) :
    (𝐋𝐲).labIdx r' x i l < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t := by
  have hi' : i < ((𝐋𝐲).labKeys x).length := by
    simpa only [PlusFoldLayout.extendLab, List.length_range] using hi
  have h1 : (𝐋𝐲).labIdx r' x i l < (𝐋𝐲).clsBase r' x := by
    simp only [PlusFoldLayout.labIdx, PlusFoldLayout.clsBase, Nat.mul_zero, Nat.zero_add]
    have : i * r' + l < ((𝐋𝐲).labKeys x).length * r' := by
      calc i * r' + l < i * r' + r' := by omega
        _ = (i + 1) * r' := by ring
        _ ≤ ((𝐋𝐲).labKeys x).length * r' := Nat.mul_le_mul_right _ hi'
    omega
  have h2 : (𝐋𝐲).clsBase r' x ≤ (𝐋𝐲).discBase r' x := by unfold PlusFoldLayout.discBase; omega
  unfold plusDiscIdx
  omega

/-- **The index of a direction class of an entry** is the index of the layout. -/
theorem plusTable_dirIdx_eq (x : Input D) (i : ℕ) (κ : Fin r') :
    plusDirIdx (r := r') ((𝐋𝐲).discBase r' x) i κ = (𝐋𝐲).dirIdx r' x i κ := by
  simp only [plusDirIdx, plusDiscIdx, PlusFoldLayout.dirIdx, PlusFoldLayout.discIdx, PlusFoldLayout.extendLab,
    plusFoldLy]

set_option maxHeartbeats 4000000 in
/-- **The member of the direction class `κ` of the entry `i` is the set of the tuples of `Inv` with a nonzero value
whose code is `κ`.** -/
theorem plusTable_layout_dir (x : Input D) {i : ℕ} (hi : i < (plusDiscList (Δ x) leaf (stations x)).length + 1)
    (κ : Fin r') (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    𝐑𝐃 x (plusDirIdx (r := r') ((𝐋𝐲).discBase r' x) i κ) z ↔
      plusFoldDom X S words x z ∧ 𝐕 x i z ≠ 0 ∧ 𝐂𝐝 x i z = κ := by
  have hi' : i < ((𝐋𝐲).discKeys x).length := by
    simpa only [PlusFoldLayout.extendLab, plusFoldLy, length_plusGateKeys] using hi
  have hκ : (κ : ℕ) < (𝐋𝐲).nDir := by
    simp only [PlusFoldLayout.extendLab, plusFoldLy]
    exact κ.isLt
  rw [plusTable_dirIdx_eq, congrFun ((𝐋𝐲).layoutRel_dir r' x hi' hκ) z]
  have hg : i < (plusGateKeys Δ leaf stations x).length := by rw [length_plusGateKeys]; exact hi
  have hs := plusGateSet_iff X S words Δ leaf stations 𝛚₀ 𝐝𝐕 𝐭𝐎 x i hg z
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hd, hv⟩ := hs.mp h1
    exact ⟨hd, hv, Fin.ext h2⟩
  · rintro ⟨hd, hv, h2⟩
    exact ⟨hs.mpr ⟨hd, hv⟩, by rw [h2]⟩

end SymPlGH.Paper.Section14Record
