module

public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusDirectionsPlusCong
public import SymPlGH.Paper.Section14DiscRule3
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3Bend
public import SymPlGH.Paper.Section14PlusDatumInputs
public import SymPlGH.Paper.Section14PlusDirMrowOne
public import SymPlGH.Paper.Section14PlusDirCanon

/-!
# The unit rows of the empty port among the canonical directions of the expansion (proof of Lemma 14.36)

The unit row of the empty port at a block is a nonzero multiple of one of the canonical directions of the expansion
(`plusDirCanon_mrow_one`): it is the station row of the identity of the empty port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} 

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The pieces of the discs of the keys. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐀𝐏" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))




/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-! ## The unit rows of the empty port among the canonical directions -/

set_option maxHeartbeats 4000000 in
/-- **The unit row of the empty port at a block is a nonzero multiple of a canonical direction of the expansion**
(Lemma 14.56): it is the station row of the identity of the empty port. -/
theorem plusDirCanon_mrow_one (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (c : Fin (𝐌).blocks) :
    ∃ (i : Fin (plusDirRCanon X Cf finite N)) (a : (routeLetters X).K.K), a ≠ 0 ∧
      plusDirCanon X Cf finite N i = a • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
        ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) (routeLetters X).K.K) [] rfl c := by
  have hm := plusDirCanon_spec X Cf finite N 1 (Expr.id (S := (𝐔).signature) []) 1 (Nat.zero_le _) [] rfl
    (by intro y hy; exact absurd hy List.not_mem_nil) c
  obtain ⟨i, hi⟩ := hm
  obtain ⟨a, ha, he⟩ := lineDir_spec (K := (routeLetters X).K.K)
    (SymPlGH.Paper.StepsDiscs.mrow_one_nil_ne_zero (𝐌𝐋) c)
  refine ⟨i, a⁻¹, inv_ne_zero ha, ?_⟩
  rw [hi]
  conv_rhs => rw [he]
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  congr 1
  unfold stationRow
  congr 1
  exact SymPlGH.Paper.StepsDiscs.typedVal_id (T := (𝐓𝐋𝐔)) (plusDI_hA X (routeTyping X) (concExtra X)) 1 []

/-- **The unit row of the empty port at a block is a nonzero multiple of a padded canonical direction** (Lemma
14.56). -/
theorem plusDirCanonP_mrow_one (Cf : FramedCyclicPresentation D period) (finite : Cf.HasFiniteRawType) (N : ℕ)
    (c : Fin (𝐌).blocks) :
    ∃ (i : Fin (plusDirR X Cf finite N)) (a : (routeLetters X).K.K), a ≠ 0 ∧
      plusDirCanonP X Cf finite N i = a • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
        ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) (routeLetters X).K.K) [] rfl c := by
  obtain ⟨i, a, ha, he⟩ := plusDirCanon_mrow_one X Cf finite N c
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt (plusDirRCanon_le X Cf finite N)⟩, a, ha, ?_⟩
  unfold plusDirCanonP
  rw [dif_pos i.isLt]
  exact he

end SymPlGH.Paper.Section14Record
