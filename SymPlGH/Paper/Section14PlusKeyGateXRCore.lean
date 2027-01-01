module

public import SymPlGH.Paper.Section14PlusKeyGateXRBase
public import SymPlGH.Paper.Section14PlusKeyGateEval

/-! # Source and target words, and splitting the bent crossing at the first letter -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue
open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}

private theorem eval_empty_empty (C : GateData T S)
    (ℓ : Expr.Labels R.Perms C.readers (Expr.comp (S := S) (.id []) (.id [])))
    (h : LabOne _ ℓ) :
    eval C (.comp (.id []) (.id [])) ℓ h rfl = ids C [] := by
  rw [eval_comp C (.id []) (.id []) _ _ rfl rfl,eval_id,eval_id]
  exact ids_comp (ids C [])

theorem pinv_empty (C : GateData T S) (c : Fin n) :
    pinv [] c c (ids C []) (ids C [c]) (ids C []) = ids C [c] := by
  have hid : ids C [c] ≫ₗ ids C [c] = ids C [c] := ids_comp (ids C [c])
  simp only [pinv,ids_nil_tensor,tensor_ids_nil,hid]

end SymPlGH.Paper.StepsDiscs.GateValue

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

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

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐂" => plusKeyGD X
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐚" s:max => 𝐥𝐨 (colourAt X (routeTyping X) s false)

local notation "𝐒" => (𝐔).withMirrors.signature

theorem plusEvalL_XRW_ports {u v : List (Fin (𝐔).letters)} (e : Expr (𝐒) u v) (ns : ℕ → ℕ)
    {g} (h : plusEvalL X e ns = some g) : g.src = u ∧ g.tgt = v := by
  unfold plusEvalL at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl,rfl⟩
  · contradiction

theorem plusCrossRCW_ports (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossRCW X Y ns = some g) :
    g.src = [] ∧ g.tgt = Y.map (𝐥𝐨) ++ (WordNode.dualWord Y).map (𝐥𝐨) := by
  simpa only [List.map_append] using plusEvalL_XRW_ports X _ _ h

theorem plusCrossRKW_ports (Y : Word) (ns : ℕ → ℕ) {g} (h : plusCrossRKW X Y ns = some g) :
    g.src = (WordNode.dualWord Y).map (𝐥𝐨) ++ Y.map (𝐥𝐨) ∧ g.tgt = [] := by
  simpa only [List.map_append] using plusEvalL_XRW_ports X _ _ h

set_option maxHeartbeats 600000 in
private theorem plusEvalL_XRW_empty (ns : ℕ → ℕ) {g}
    (h : plusEvalL X (Expr.comp (S := 𝐒) (.id []) (.id [])) ns = some g) :
    g = ids (𝐂) [] := by
  unfold plusEvalL at h
  split at h
  · cases Option.some.inj h
    exact eval_empty_empty _ _ _
  · contradiction

theorem plusCrossXRW_parts (s : Bool) (Y : Word) (ns : ℕ → ℕ) {χ}
    (h : plusCrossXRW X s Y ns = some χ) :
    ∃ rc E rk, plusCrossRCW X Y ns = some rc ∧ plusCrossEW X s (WordNode.dualWord Y) = some E ∧
      plusCrossRKW X Y ns = some rk ∧ χ = pinv (Y.map (𝐥𝐨)) (𝐚 s) (𝐚 s) rc E rk := by
  simp only [plusCrossXRW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨rc,hrc,E,hE,rk,hrk,he⟩ := h
  exact ⟨rc,E,rk,hrc,hE,hrk,he.symm⟩

theorem plusCrossXRW_nil_of_EW (s : Bool) (ns : ℕ → ℕ)
    (hE : plusCrossEW X s [] = some (ids (𝐂) [𝐚 s])) {χ}
    (h : plusCrossXRW X s [] ns = some χ) : χ = ids (𝐂) [𝐚 s] := by
  obtain ⟨rc,E,rk,hc,he,hk,rfl⟩ := plusCrossXRW_parts X s [] ns h
  have hc' := plusEvalL_XRW_empty X (cupNums 0 ns) hc
  have hk' := plusEvalL_XRW_empty X (capNums 0 ns) hk
  have he' := Option.some.inj (he.symm.trans hE)
  rw [hc',hk',he']
  exact pinv_empty (𝐂) (𝐚 s)

theorem plusCrossXRW_moves_of_EW (s : Bool) (Y : Word) (ns : ℕ → ℕ)
    (hm : ∀ {E}, plusCrossEW X s (WordNode.dualWord Y) = some E →
      E.src = (WordNode.dualWord Y).map (𝐥𝐨) ++ [𝐚 s] ∧
      E.tgt = [𝐚 s] ++ (WordNode.dualWord Y).map (𝐥𝐨)) {χ}
    (h : plusCrossXRW X s Y ns = some χ) : χ.Moves (bandLeftW (𝐥𝐨) Y) [𝐚 s] [𝐚 s] := by
  obtain ⟨rc,E,rk,hc,he,hk,rfl⟩ := plusCrossXRW_parts X s Y ns h
  obtain ⟨sc,tc⟩ := plusCrossRCW_ports X Y ns hc
  obtain ⟨sk,tk⟩ := plusCrossRKW_ports X Y ns hk
  exact pinv_moves _ _ _ _ rc E rk sc tc (hm he).1 (hm he).2 sk tk

theorem plusCrossXRW_cons_of_EW (hR : PlusCrossReadSplit X)
    (s : Bool) (x : Letter) (xs : Word) (ns : ℕ → ℕ)
    (hm : ∀ Y : Word, ∀ {E}, plusCrossEW X s Y = some E →
      E.src = Y.map (𝐥𝐨) ++ [𝐚 s] ∧ E.tgt = [𝐚 s] ++ Y.map (𝐥𝐨))
    (hE : ∀ {E}, plusCrossEW X s (WordNode.dualWord (x :: xs)) = some E →
      ∃ F G, plusCrossEW X s (WordNode.dualWord xs) = some F ∧
        plusCrossEW X s (WordNode.dualWord [x]) = some G ∧
        E = ids (𝐂) ((WordNode.dualWord xs).map (𝐥𝐨)) ⊠ₗ G ≫ₗ
          F ⊠ₗ ids (𝐂) ((WordNode.dualWord [x]).map (𝐥𝐨)))
    (hold : ∀ a ∈ x :: xs, a.1 ∈ (concreteCat X).oldNames)
    {χ} (h : plusCrossXRW X s (x :: xs) ns = some χ) :
    ∃ f g, plusCrossXRW X s [x] (fun _ => ns 0) = some f ∧
      plusCrossXRW X s xs (fun i => ns (i+1)) = some g ∧
      f.Moves [𝐥𝐨 x] [𝐚 s] [𝐚 s] ∧ χ = rightSteps f g [𝐥𝐨 x] (bandLeftW (𝐥𝐨) xs) := by
  obtain ⟨rc,E,rk,hc,he,hk,rfl⟩ := plusCrossXRW_parts X s (x :: xs) ns h
  obtain ⟨ca,cb,hca,hcb,rfl⟩ := hR.cup x xs ns hold hc
  obtain ⟨ka,kb,hka,hkb,rfl⟩ := hR.cap x xs ns hold hk
  obtain ⟨eb,ea,heb,hea,rfl⟩ := hE he
  obtain ⟨sca,tca⟩ := plusCrossRCW_ports X _ _ hca
  obtain ⟨scb,tcb⟩ := plusCrossRCW_ports X _ _ hcb
  obtain ⟨ska,tka⟩ := plusCrossRKW_ports X _ _ hka
  obtain ⟨skb,tkb⟩ := plusCrossRKW_ports X _ _ hkb
  obtain ⟨sea,tea⟩ := hm _ hea
  obtain ⟨seb,teb⟩ := hm _ heb
  refine ⟨pinv [𝐥𝐨 x] (𝐚 s) (𝐚 s) ca ea ka, pinv (xs.map (𝐥𝐨)) (𝐚 s) (𝐚 s) cb eb kb, ?_, ?_, ?_, ?_⟩
  · rw [plusCrossXRW,hca,hea,hka]
    rfl
  · rw [plusCrossXRW,hcb,heb,hkb]
    rfl
  · exact pinv_moves _ _ _ _ ca ea ka sca tca sea tea ska tka
  · exact pinv_append [𝐥𝐨 x] (xs.map (𝐥𝐨)) [𝐥𝐨 (dualLetter x)] ((WordNode.dualWord xs).map (𝐥𝐨))
      (𝐚 s) (𝐚 s) (𝐚 s) ca cb ea eb ka kb sca tca scb tcb sea tea seb teb ska tka skb tkb



end SymPlGH.Paper.Section14Record
