module

public import SymPlGH.Paper.Section14PlusTableFinalC4
public import SymPlGH.Paper.Section14PlusDirCanon
public import SymPlGH.Paper.Section14PlusDirCanonMrow

/-!
# Lemma 14.36 at the table of `D⁺`: the codes of the fold at the canonical directions

The codes of the fold laid out by the canonical directions of the expansion (Lemma 14.56) padded by zeros
(`plusDirCanonP`), extended by the zero row (`plusFoldDirP`): the code with the direction of `k` has the direction of
`k` (`plusFoldRepTop_dirP`), every canonical direction is the direction of a code (`plusFoldDirP_range`), and the code
of a bend at a block has a nonzero multiple of the unit row of the empty port as its direction (`plusBendCodeP`,
`plusBendCodeP_dir`).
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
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

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (isA isB : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) SymPlGH.Record.Direct.CompileProg.BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The (plusRunStations' X H.concrete (plusSeamCands X)) of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ (plusRestP X ep)
  (Option (PlusDiscKey X)) (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) r'
  (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ (plusRestP X ep) hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length) hKp hM h12 (hidR X (plusHidR X x₀)) (fun x => (plusNkP X ep isA c1KeyP).run x))

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r']
  (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count)
  (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
  (wB cB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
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



/-- **The direction of a code of the fold at the canonical directions**: the canonical directions of the expansion at
ports of at most `plusPortBound + 1` letters padded by zeros (Lemma 14.56), extended by the zero row, at the layout
`plusCodeDir`. -/
def plusFoldDirP {r' : ℕ} : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow :=
  plusCodeDir (plusPerms_card_pos X) (Nat.succ_pos _)
    (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1)))

/-- The code with the direction of `k` has the direction of `k`, at the canonical directions. -/
theorem plusFoldRepTop_dirP {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (k : Fin r') (g : (plusTDatum X (routeTyping X) (concExtra X)).Perms) :
    plusFoldDirP X Cp₀ finite (plusFoldRepTop X Cp₀ finite hD k g) = plusFoldDirP X Cp₀ finite k :=
  plusCode_hrep hD _ _ _ k _

/-- **The canonical directions of the expansion are directions of codes of the fold.** -/
theorem plusFoldDirP_range {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r') :
    Set.range (plusDirCanonP X Cp₀ finite (plusPortBound X + 1)) ⊆ Set.range (plusFoldDirP X Cp₀ finite (r' := r')) :=
  plusCodeDir_range_succ _ hD _

/-- **The direction of the code of a pair** `(k, g)` of the layout is the direction `k`. -/
theorem plusCodeDir_pairP {V : Type} {n nP r₀ : ℕ} (dirs : Fin (n + 1) → V) (hD₀ : (n + 1) * nP ≤ r₀) (hP : 0 < nP)
    (k : Fin (n + 1)) (g : Fin nP) :
    plusCodeDir hP (Nat.succ_pos n) dirs (Fin.castLE hD₀ (finProdFinEquiv (k, g))) = dirs k := by
  have hv : (Fin.castLE hD₀ (finProdFinEquiv (k, g))).val = g.val + nP * k.val := by
    simp only [Fin.val_castLE, finProdFinEquiv_apply_val]
  have hlt : g.val + nP * k.val < (n + 1) * nP := (finProdFinEquiv (k, g)).isLt
  unfold plusCodeDir
  congr 1
  ext
  simp only [hv, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt g.isLt, Nat.zero_add]

/-- A padded canonical direction at an index of the canonical list is that direction. -/
theorem plusDirCanonP_castLE (N : ℕ) (i : Fin (plusDirRCanon X Cp₀ finite N)) :
    plusDirCanonP X Cp₀ finite N (Fin.castLE (plusDirRCanon_le X Cp₀ finite N) i) = plusDirCanon X Cp₀ finite N i := by
  have hi : (Fin.castLE (plusDirRCanon_le X Cp₀ finite N) i).val < plusDirRCanon X Cp₀ finite N := by
    simp only [Fin.val_castLE]; exact i.isLt
  unfold plusDirCanonP
  simp only [hi, ↓reduceDIte]
  rfl

/-- **The code of a bend at a block**: the code of the canonical direction that is a nonzero multiple of the unit
row of the empty port at the block (`plusDirCanon_mrow_one`), with the top part `1`. -/
def plusBendCodeP {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (b : Fin (plusML X (routeTyping X) (concExtra X)).blocks) : Fin r' :=
  Fin.castLE hD (finProdFinEquiv
    ((Fin.castLE (plusDirRCanon_le X Cp₀ finite (plusPortBound X + 1))
      (plusDirCanon_mrow_one X Cp₀ finite (plusPortBound X + 1) b).choose).castSucc,
      Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms 1))

/-- **The direction of the code of a bend** is a nonzero multiple of the unit row of the empty port at its block. -/
theorem plusBendCodeP_dir {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (b : Fin (plusML X (routeTyping X) (concExtra X)).blocks) :
    ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      plusFoldDirP X Cp₀ finite (plusBendCodeP X Cp₀ finite hD b) =
        a • (plusMLs X (routeTyping X) (concExtra X)).mrow (1 : Matrix
          ((plusTDatum X (routeTyping X) (concExtra X)).Reg ×
            WordIdx (plusTDatum X (routeTyping X) (concExtra X)).letterDim [])
          ((plusTDatum X (routeTyping X) (concExtra X)).Reg ×
            WordIdx (plusTDatum X (routeTyping X) (concExtra X)).letterDim []) (routeLetters X).K.K) [] rfl b := by
  obtain ⟨a, ha, he⟩ := (plusDirCanon_mrow_one X Cp₀ finite (plusPortBound X + 1) b).choose_spec
  refine ⟨a, ha, ?_⟩
  rw [← he]
  unfold plusFoldDirP plusBendCodeP
  rw [plusCodeDir_pairP, plusDirsSucc_castSucc, plusDirCanonP_castLE]

end SymPlGH.Paper.Section14Record
