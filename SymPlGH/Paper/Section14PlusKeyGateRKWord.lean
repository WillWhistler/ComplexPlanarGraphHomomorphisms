module

public import SymPlGH.Paper.Section14PlusKeyGateEWMap
public import SymPlGH.Paper.Section14PlusKeyGateMapCup
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs

/-! # The mirrored read cap of a word at the lifted gates -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)

local notation "𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)

private theorem rk_nReads {n : ℕ} {S : CouponSignature n} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), nReads e = (readLettersOf e).length
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp a b => by simp only [nReads, readLettersOf, List.length_append, rk_nReads a, rk_nReads b]
  | _, _, .tensor a b => by simp only [nReads, readLettersOf, List.length_append, rk_nReads a, rk_nReads b]

private theorem rk_mapSig_readCap {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (P : Fin R.letters → Bool) (lo : Letter → Fin R.letters) (hd : ∀ a, lo (dualLetter a) = R.dual (lo a))
    {U : CouponSignature R.letters} (f : Fin R.signature.coupons → Fin U.coupons)
    (hin : ∀ k, U.input (f k) = R.signature.input k) (hout : ∀ k, U.output (f k) = R.signature.output k)
    (w : Word) (h : ∀ a ∈ w, P (lo a) = false ∧ P (lo (dualLetter a)) = false) :
    Expr.mapSig f hin hout (readDropK P (readCap lo (letterCapOf lo hd) w)) =
      readCap lo (fun a => Expr.mapSig f hin hout (letterCapOf lo hd a)) w := by
  rw [readDropK_readCap P lo _ w h, mapSig_readCap]
  simp only [readDropK_letterCapOf]

/-- At the cap of an old word every letter of the reader layer is retained. -/
theorem plusMirDrop_readCap (Y : Word) (hold : ∀ a ∈ Y, a.1 ∈ (concreteCat X).oldNames) :
    plusMirDrop X (readCap (𝐥𝐨) (plusLCap X) Y) =
      readCap (𝐥𝐨) (fun a => (𝐔).toMirrors (plusLCap X a)) Y := by
  have hh : ∀ a ∈ Y, plusColP X (𝐥𝐨 a) = false ∧ plusColP X (𝐥𝐨 (dualLetter a)) = false := by
    intro a ha
    have h₁ : a ∈ (concreteCat X).letters := mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    have h₂ : dualLetter a ∈ (concreteCat X).letters :=
      mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
    exact ⟨plus_colF_old X h₁ (hold a ha), plus_colF_old X h₂ (hold a ha)⟩
  exact rk_mapSig_readCap (R := 𝐔) (U := (𝐔).withMirrors.signature) (plusColP X) (𝐥𝐨) (𝐝)
    (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx Y hh

/-- A single mirrored cap has no readers. -/
theorem plusLCapM_nReads (a : Letter) : nReads ((𝐔).toMirrors (plusLCap X a)) = 0 := by
  erw [rk_nReads, RecordDatum.toMirrors, ew_readLetters_map]
  exact congrArg List.length (readLettersOf_letterCapOf (R' := 𝐔) (𝐥𝐨) (𝐝) a)

/-- The reader order is the dual word followed by the word. -/
theorem plusRKWord_reads (Y : Word) :
    readLettersOf (readCap (𝐥𝐨) (fun a => (𝐔).toMirrors (plusLCap X a)) Y) =
      (WordNode.dualWord Y ++ Y).map (𝐥𝐨) := by
  unfold RecordDatum.toMirrors
  erw [← mapSig_readCap, ew_readLetters_map]
  exact readLettersOf_readCap (R' := 𝐔) (𝐥𝐨) (𝐝) Y

theorem plusRKWord_perm (Y : Word) :
    wordPerm (𝐓𝐋𝐔).σ ((WordNode.dualWord Y ++ Y).map (𝐥𝐨)) = wordPerm (𝐓𝐋𝐔).σ [] :=
  wordPerm_eq_of_untwisted _ (plusCapRU X (routeTyping X) (concExtra X) Y)


end SymPlGH.Paper.Section14Record
