module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsBank
public import SymPlGH.Paper.Section14RecordPlusEntryTablesIsland
public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr

/-!
# The coupon matrix of the islands: kept or zero (Lemma 14.43)

Every coupon of the coupon matrix of the islands of the expansion (`plusMatP`) is the coupon of the expansion or zero
(`plusMatP_keptOrZero`): a coupon read at the islands keeps its matrix (`plusMatP_keeps`), every other coupon of the
datum of the islands has the zero table, so the zero matrix (`plusMatP_eq_zero`). The bound of the ports of the
islands is positive (`one_le_plusIslandK`), the genuine cup of a letter having two output letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **A coupon of an even datum with its table replaced by the zero table has the zero matrix.** -/
theorem routeMat_evenDatumWithTable_zero {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
    (C₀ : EvenDatumCore K' e names dimOf) (t : Fin C₀.coupons → List ℕ → List ℕ → K')
    {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {f : ℂ → L₀.K} {conj : L₀.K →+* L₀.K}
    (hf' : ∀ z ∈ (evenDatumWithTable C₀ t).complexData.entries, L₀.complexEmbedding (f z) = z)
    (φ : K' →+* L₀.K) (hφ : ∀ x, L₀.complexEmbedding (φ x) = e x)
    (k : Fin (routeSignature (evenDatumWithTable C₀ t) f conj).coupons) (h : k.val < C₀.coupons)
    (ht : t ⟨k.val, h⟩ = fun _ _ => 0) :
    routeMat (evenDatumWithTable C₀ t) f conj k = 0 := by
  funext y x
  show ((evenDatumWithTable C₀ t).datum f conj).signatureMat k y x = 0
  refine (RecordDatum.signatureMat_lt_apply (R := (evenDatumWithTable C₀ t).datum f conj) k (by exact h) y x).trans ?_
  refine ((evenDatumWithTable C₀ t).coupon_entry hf' φ hφ ⟨k.val, h⟩ _ _).trans ?_
  show φ (t ⟨k.val, h⟩ _ _) = 0
  rw [ht]
  exact map_zero φ

attribute [local irreducible] plusCore

/-- **A coupon of the datum of the islands not read at the islands has the zero matrix.** -/
theorem plusMatP_eq_zero (k : Fin (routeSignature (plusCore X R ex) 𝐟 𝐜).coupons)
    (h : k.val < (plusCore X R ex).coupons) (hk : ¬ PlusIslandIdx X R ex ⟨k.val, h⟩) :
    plusMatP X R ex k = 0 :=
  routeMat_evenDatumWithTable_zero (plusCore X R ex) (plusTable₀KI X R ex) (plusCoreKI_rangeSection X R ex) (RingHom.id _)
    (fun _ => rfl) k h
    (by
      classical
      show (if PlusIslandIdx X R ex ⟨k.val, h⟩ then _ else _) = _
      rw [if_neg hk])

/-- **Every coupon of the coupon matrix of the islands is that of the expansion or zero.** -/
theorem plusMatP_keptOrZero (k : Fin (routeSignature (plusCore X R ex) 𝐟 𝐜).coupons) :
    plusMatP X R ex k = routeMat (plusCore X R ex) 𝐟 𝐜 k ∨ plusMatP X R ex k = 0 := by
  classical
  by_cases h : ∃ h : k.val < (plusCore X R ex).coupons, ¬ PlusIslandIdx X R ex ⟨k.val, h⟩
  · obtain ⟨h, hk⟩ := h
    exact Or.inr (plusMatP_eq_zero X R ex k h hk)
  · exact Or.inl (plusMatP_keeps X R ex k fun h' => by
      by_contra hn
      exact h ⟨h', hn⟩)

/-- **The bound of the ports of the islands is positive**: the genuine cup of a letter has two output letters. -/
theorem one_le_plusIslandK : 1 ≤ plusIslandK X R ex := by
  have hn : 0 < (plusRD X R ex).letters := by
    show 0 < 2 * (routeKeyData X R).names.length
    have := routeNames_pos X R
    omega
  have hk : (plusRD X R ex).coupons < (plusRD X R ex).signature.coupons := by
    show (plusRD X R ex).coupons < (plusRD X R ex).coupons + (plusRD X R ex).letters + (plusRD X R ex).letters
    omega
  have h1 := (plusIslandK_coupon X R ex ⟨(plusRD X R ex).coupons, hk⟩).2
  have h2 : ((plusRD X R ex).signature.output ⟨(plusRD X R ex).coupons, hk⟩).length = 2 := by
    simp [RecordDatum.signature, hn]
  omega

end SymPlGH.Paper.Section14Record
