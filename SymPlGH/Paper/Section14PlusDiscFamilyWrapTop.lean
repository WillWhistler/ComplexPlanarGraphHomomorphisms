module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopPath
public import SymPlGH.Paper.Section14PlusRootLabFacts
public import SymPlGH.Paper.Section14PlusDatumLines
public import SymPlGH.Paper.Section14PlusColourDrop

/-!
# Top labels on compressed subexpressions of the text (Lemma 14.36)

The top used to move a band over a subexpression is the label of the corresponding
disc. The same equality holds after reading down and adjoining mirrors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}


open SymPlGH.Paper.Section14Composite
open EvenProg (inPC outPC yseg)

set_option maxHeartbeats 4000000

local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X R ex
local notation "𝐏" => (plusTDatum X R ex).Perms
local notation "𝐗" => plusX X R ex
local notation "𝐢𝐧" => inPC (𝐓𝐋𝐔) (𝐗) ws
local notation "𝐨𝐮𝐭" => outPC (𝐓𝐋𝐔) (𝐗) ws
local notation "𝐲" => List.ofFn (plusCodes ws hE z)
local notation "𝐓𝐩" => topCL (𝐜𝐨𝐝𝐞) (plusAct X R ex) (𝐢𝐧) (𝐨𝐮𝐭)

/-- The root prescription puts the code of each variable at its coordinate.
Coupons off the variable coordinates are unset. -/
theorem plusRootLab_topData (hid : 𝒵 → ℕ → Fin 𝐝) (z : 𝒵) :
    WrapTopData ps (Expr.couponLifts (𝐓𝐋𝐔).σ 1 E) (plusRootPres ws hE hid z) (yseg (𝐲) 0 c) := by
  refine ⟨?_, ?_⟩
  · have hn : nVars c = ps.length := CExpr.length_varKinds (𝐗) ws c hE
    rw [yseg, List.drop_zero, hn, List.take_of_length_le (by simp)]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map, List.getElem_map, List.getElem_ofFn]
      exact plusRootPres_sel hid z ⟨i, by simpa using hi⟩
  · intro t ht hn
    exact plusRootPres_perm hid z (by rwa [exists_get_iff_mem])
      (kindAt_perm_of_kindIdx (𝐓𝐋𝐔) 1 E t.1 (Expr.couponLifts_spec (𝐓𝐋𝐔).σ 1 E t ht).2)

variable {g : CExpr (𝐔).signature} {p : List Step} {u v W : List (Fin (𝐔).letters)}
  {e : Expr (𝐔).signature u v} {lab : 𝒵 → Expr.Labels 𝐏 (𝐫𝐝) e} {o : ℕ} {l : Equiv.Perm 𝐕}
  {hid : 𝒵 → ℕ → Fin 𝐝}

/-- The compressed lift and selected top are exactly those of the labelled disc.
This holds on every tuple, independently of the values of the hidden readers. -/
theorem plusRootLab_topCL (hp : compressedSub c p = some g)
    (ha : DiscAt (𝐓𝐋𝐔).σ e lab 1 E (plusRootLab ws hE hid) p W o l) (z : 𝒵) :
    wireLift (𝐨𝐮𝐭) c p 1 = l ∧
    (𝐓𝐩) g (((𝐲).drop (wireBaseV c p 0)).take (nVars g)) l = Expr.top e (lab z) :=
  wrapTop_discAt (𝐓𝐋𝐔).σ (𝐜𝐨𝐝𝐞) (plusRD_readerCount_pos X R ex) (plusAct X R ex)
    (𝐢𝐧) (𝐨𝐮𝐭) (𝐗) ws (plusAct_unit X R ex)
    (fun c _ _ hf => inPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws c hf)
    (fun c _ _ hf => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws c hf)
    z (𝐲) hE hp ha 0 (plusRootPres ws hE hid z) rfl (plusRootLab_topData hid z)

/-- The same top after reading down at any set of reader coordinates and adjoining mirrors. -/
theorem plusRootLab_topCL_mirror_drop (hp : compressedSub c p = some g)
    (ha : DiscAt (𝐓𝐋𝐔).σ e lab 1 E (plusRootLab ws hE hid) p W o l) (z : 𝒵) (Q : ℕ → Bool) :
    (𝐓𝐩) g (((𝐲).drop (wireBaseV c p 0)).take (nVars g)) l =
      Expr.top ((𝐔).toMirrors (dropReads Q e))
        (Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
          (dropReads Q e) (dropLab Q e (lab z))) := by
  refine (plusRootLab_topCL hp ha z).2.trans ?_
  exact ((Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (dropReads Q e) (dropLab Q e (lab z))).trans (top_dropLab Q e (lab z))).symm


end SymPlGH.Paper.Section14Record
