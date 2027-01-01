module

public import SymPlGH.Paper.Section14PlusKeyVarFill4
public import SymPlGH.Paper.Section14PlusReadLiftProfiles
public import SymPlGH.Paper.Section14PlusRotOneCodes

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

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

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))

variable {ws : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) ws cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) ws cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

local notation "𝐃" => plusTDatum X R ex
local notation "𝐬𝐥" => Fin (𝐃).slotWidth
variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥} {words : List GroupWordNode}

variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥}

set_option maxHeartbeats 1800000 in
theorem cocc_false_of_read (v : Fin psD.length) (a : Fin (𝐃).letters)
    (hD : CExpr.expandVars (plusX X R ex) ws cD = some (⟨[], [], ED⟩, psD))
    (ha : (𝐓𝐋𝐔).kindAt 1 ED (psD.get v) = .reader a) : (CExpr.cocc cD)[v.val]? = some false := by
  have hm : v.val < (CExpr.cocc cD).length := by
    rw [length_cocc, ← plusVarCount_expandVars _ _ _ hD]
    exact v.isLt
  rcases h : (CExpr.cocc cD)[v.val]? with _ | (_ | _)
  · rw [List.getElem?_eq_getElem hm] at h
    contradiction
  · rfl
  · rw [cocc_eq_leaves, List.getElem?_map] at h
    obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨k, hk⟩ : ∃ k, l = .occ k := by
      cases l <;> simp [isOccLeaf] at he ⊢
    subst l
    obtain ⟨_, hocc⟩ := coordCoupon_of_leaf (plusX X R ex) ws cD hD v.val k hl
    obtain ⟨j,hj⟩ := exists_kindIdx hD v
    revert hj
    refine Fin.cases ?_ (fun b hb => ?_) j
    · intro h0
      rw [kindAt_of_kindIdx (𝐓𝐋𝐔) h0] at ha
      cases ha
    · have hh := coordCoupon_of_kindIdx_reader ED _ b hb
      rw [List.get_eq_getElem, hocc] at hh
      contradiction

set_option maxHeartbeats 1600000 in
/-- A word-permutation comparison of the variable contexts discharges the entire reader-copy test. -/
theorem keyReaderCopy4_of_ctx (hT : CExpr.expandVars (plusX X R ex) ws cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) ws cD = some (⟨[], [], ED⟩, psD))
    (hcount : psT.length = keysT.length)
    (hrel : CtxReadRel (plusX X R ex) ws (𝐓𝐋𝐔).σ (fun _ => False) 1 cT keysT cD keysD) :
    KeyReaderCopy4 hT hD keysT keysD op := by
  apply keyReaderCopy4_of_equal
  intro v v' a hv ha
  have hocc := cocc_false_of_read v a hD ha
  unfold keyVarMap at hv
  cases hkv : keysD[v.val]? with
  | none => rw [hkv] at hv; cases hv
  | some key =>
    rw [hkv] at hv
    simp only at hv
    split_ifs at hv with hlt
    obtain rfl := Option.some.inj hv
    have hkT : keysT[keysT.idxOf key]? = some key := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (List.getElem_idxOf (by omega))
    have hl := hrel v.val _ key (by rw [← plusVarCount_expandVars _ _ _ hD]; exact v.isLt)
      (by rw [← plusVarCount_expandVars _ _ _ hT]; exact hlt) hkv hkT id hocc
    simp only [List.get_eq_getElem]
    rw [expandVars_lift _ _ _ _ hD, expandVars_lift _ _ _ _ hT, leftLift, leftLift, hl, one_mul]

end Plus
end SymPlGH.Paper.Section14Record
