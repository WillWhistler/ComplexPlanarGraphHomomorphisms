module

public import SymPlGH.Paper.Section14WrapCrossMirrorDropEval

/-! # Values of the pieces of a crossing at the induced labels -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Letters
variable {n : ℕ} {S : CouponSignature n}
private theorem side_crossReadsPat_cup (m : ℕ) (ns : ℕ → ℕ) {i : ℕ} (hi : i < 2 * m) : crossReadsPat m ns i = cupNums m ns i := by
  unfold crossReadsPat cupNums
  have h : i % (4 * m) = i := Nat.mod_eq_of_lt (by omega)
  rw [h]
  split_ifs <;> rfl

/-- The numbers of the read cap in the reading of the crossings of a string. -/
private theorem side_crossReadsPat_cap (m : ℕ) (ns : ℕ → ℕ) {i : ℕ} (hi : i < 2 * m) :
    crossReadsPat m ns (i + 2 * m) = capNums m ns i := by
  unfold crossReadsPat capNums
  have h : (i + 2 * m) % (4 * m) = i + 2 * m := Nat.mod_eq_of_lt (by omega)
  rw [h]
  split_ifs <;> congr 1 <;> omega

/-- An expression without readers reads any numbers. -/
private theorem side_layerReads_of_nil {G : Type} {readers : Fin n → ℕ} {u v : List (Fin n)} {e : Expr S u v}
    (h : readSlots e = []) (f : ℕ → ℕ) (ℓ : Expr.Labels G readers e) : LayerReads f e ℓ := by
  intro m s hm
  rw [h] at hm
  simp at hm

end Letters

section Plus

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs.GateValue
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {wsr : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏𝐜" => plusColF X
local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐒" => (𝐔).withMirrors.signature
local notation "𝐂" => plusKeyGD X
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐀" => (concreteCat X).colourLetter
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐌" => Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx



set_option maxHeartbeats 300000

/-- Move the boundary casts before evaluating a crossing atom. -/
private theorem fOne_mir_sigma {u v u' v' : List (Fin (𝐔).letters)}
    {e : Expr (𝐔).signature u v} {e' : Expr (𝐔).signature u' v'}
    (he : (⟨u, v, e⟩ : Σ a b, Expr (𝐔).signature a b) = ⟨u', v', e'⟩)
    (f : ℕ → ℕ) (ℓ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X e)) (hl : LabOne _ ℓ)
    (hr : LayerReads f _ ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) :
    plusEvalL X (plusMirDrop X e') f = some (eval (𝐂) _ ℓ hl hp) :=
  plusEvalL_of_sigma (X := X) (e := plusMirDrop X e) (e' := plusMirDrop X e')
    (sigma_mapSig_readDropK (S := (𝐔).signature) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
      (𝐏𝐜) he) ℓ hl hr hp

theorem fOne_evalRC (Z : Word) (ns : ℕ → ℕ)
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (h : (Z ++ WordNode.dualWord Z).map (𝐥𝐨) = Z.map (𝐥𝐨) ++ (WordNode.dualWord Z).map (𝐥𝐨))
    (ℓ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X (SymPlGH.Record.Direct.castTarget h (readCup (𝐥𝐨) (plusLCup X) Z))))
    (hl : LabOne _ ℓ) (hr : LayerReads (crossReadsPat Z.length ns) _ ℓ)
    (hp : wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ (Z.map (𝐥𝐨) ++ (WordNode.dualWord Z).map (𝐥𝐨))) :
    plusCrossRCW X Z ns = some (eval (𝐂) _ ℓ hl hp) :=
  fOne_mir_sigma (X := X) (SymPlGH.Record.Direct.sigma_castTarget h (readCup (𝐥𝐨) (plusLCup X) Z))
    (cupNums Z.length ns) ℓ hl
    (layerReads_congr (fun _ hi => side_crossReadsPat_cup _ ns (hi.trans_eq (plusAtom_readCup_length hZ h))) hr) hp

theorem fOne_evalRK (Z : Word) (ns : ℕ → ℕ)
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (h : (WordNode.dualWord Z ++ Z).map (𝐥𝐨) = (WordNode.dualWord Z).map (𝐥𝐨) ++ Z.map (𝐥𝐨))
    (ℓ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X (castSource h (wordCapAt (𝐥𝐨) (plusLCap X) (fun _ => false) Z))))
    (hl : LabOne _ ℓ) (hr : LayerReads (fun i => crossReadsPat Z.length ns (i + 2 * Z.length)) _ ℓ)
    (hp : wordPerm (𝐓𝐋𝐔).σ ((WordNode.dualWord Z).map (𝐥𝐨) ++ Z.map (𝐥𝐨)) = wordPerm (𝐓𝐋𝐔).σ []) :
    plusCrossRKW X Z ns = some (eval (𝐂) _ ℓ hl hp) := by
  refine fOne_mir_sigma (X := X) (e' := readCap (𝐥𝐨) (plusLCap X) Z)
    (e := castSource h (wordCapAt (𝐥𝐨) (plusLCap X) (fun _ => false) Z))
    ?_ (capNums Z.length ns) ℓ hl
    (layerReads_congr (fun _ hi => side_crossReadsPat_cap _ ns (hi.trans_eq (plusAtom_readCap_length hZ h))) hr) hp
  erw [wordCapAt_noRail]
  exact SymPlGH.Record.Direct.sigma_castSource _ _

theorem fOne_evalE (s : Bool) {Y : Word} (ho : ∀ a ∈ Y, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    {E : OExpr (𝐔).signature ((Y ++ [𝐂𝐨 s]).map (𝐥𝐨)) ((𝐂𝐨 s :: Y).map (𝐥𝐨))}
    (hE : (𝐗).table (concreteCat X).crossLabel (Y ++ [𝐂𝐨 s]) (𝐂𝐨 s :: Y) = some E) {u v : List (Fin (𝐔).letters)}
    (h : (Y ++ [𝐂𝐨 s]).map (𝐥𝐨) = u) (h' : (𝐂𝐨 s :: Y).map (𝐥𝐨) = v)
    (ℓ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X (SymPlGH.Record.Direct.castTarget h' (castSource h E))))
    (hl : LabOne _ ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) :
    plusCrossEW X s Y = some (eval (𝐂) _ ℓ hl hp) := by
  refine Option.bind_eq_some_iff.mpr ⟨E, hE, ?_⟩
  exact fOne_mir_sigma (X := X)
    ((SymPlGH.Record.Direct.sigma_castTarget h' (castSource h E)).trans (SymPlGH.Record.Direct.sigma_castSource h E))
    (fun _ => 0) ℓ hl (side_layerReads_of_nil (plusAtom_table_nil s ho hE h h') _ _) hp

theorem fOne_evalCA (s : Bool)
    (ℓ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X (readCup (𝐥𝐨) (plusLCup X) [𝐂𝐨 s])))
    (hl : LabOne _ ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ [] =
      wordPerm (𝐓𝐋𝐔).σ (([𝐂𝐨 s] ++ WordNode.dualWord [𝐂𝐨 s]).map (𝐥𝐨))) :
    plusCrossCupA X s = some (eval (𝐂) _ ℓ hl hp) :=
  fOne_mir_sigma (X := X) (e := readCup (𝐥𝐨) (plusLCup X) [𝐂𝐨 s]) (e' := readCup (𝐥𝐨) (plusLCup X) [𝐂𝐨 s])
    rfl (fun _ => 0) ℓ hl (side_layerReads_of_nil (plusAtom_colourCup_nil (X := X) s) (fun _ => 0) ℓ) hp

theorem fOne_evalKA (s : Bool)
    (ℓ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X (wordCapAt (𝐥𝐨) (plusLCap X) (fun _ => false) [𝐂𝐨 s])))
    (hl : LabOne _ ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ ((WordNode.dualWord [𝐂𝐨 s] ++ [𝐂𝐨 s]).map (𝐥𝐨)) =
      wordPerm (𝐓𝐋𝐔).σ []) :
    plusCrossCapA X s = some (eval (𝐂) _ ℓ hl hp) := by
  refine fOne_mir_sigma (X := X) (e' := readCap (𝐥𝐨) (plusLCap X) [𝐂𝐨 s])
    (e := wordCapAt (𝐥𝐨) (plusLCap X) (fun _ => false) [𝐂𝐨 s]) ?_ (fun _ => 0) ℓ hl
    (side_layerReads_of_nil (plusAtom_colourCap_nil (X := X) s) (fun _ => 0) ℓ) hp
  erw [wordCapAt_noRail]


end Plus
end SymPlGH.Paper.Section14Record
