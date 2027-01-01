module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateBounds

/-! # Recover the canonical labels of a successful table read -/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐟𝐛" => fun x => 𝐥𝐨 (dualLetter x)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)

local notation "𝐡𝐩" => plusRD_readerCount_pos X (routeTyping X) (concExtra X)
local notation "𝐍" => numF (𝐂) (𝐡𝐩)

/-- Successful lookup at a layer forces all indices to be in range. -/
theorem plusEvalL_bounds {u v : List (Fin (𝐔).letters)} (e : Expr (𝐒) u v) (f : ℕ → ℕ)
    {b : GateValue (𝐂)} (h : plusEvalL X e f = some b) :
    ∀ i (hi : i < (readLettersOf e).length), f i < (𝐫𝐝) ((readLettersOf e)[i]) := by
  unfold plusEvalL at h
  split at h
  · rename_i he
    exact gate_read_bounds (𝐂) e he.1.choose he.1.choose_spec.2
  · contradiction

/-- The existential in the table lookup can be replaced by the canonical labels. -/
theorem plusEvalL_at_bounds {u v : List (Fin (𝐔).letters)} (e : Expr (𝐒) u v) (f : ℕ → ℕ)
    (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v)
    (hv : ∀ i (hi : i < (readLettersOf e).length), f i < (𝐫𝐝) ((readLettersOf e)[i])) :
    plusEvalL X e f = some (eval (𝐂) e (labF (𝐂) ((𝐍) f) e) (labOne_labF (𝐂) _ _) hp) := by
  unfold plusEvalL
  have hex : ∃ ℓ : Expr.Labels 𝐏 (𝐫𝐝) e, LabOne e ℓ ∧ LayerReads f e ℓ :=
    ⟨labF (𝐂) ((𝐍) f) e, labOne_labF (𝐂) _ _, layerReads_labF (𝐂) (𝐡𝐩) e hv⟩
  rw [dite_eq_left (And.intro hex hp)]
  have he := labF_of_layerReads (𝐂) (𝐡𝐩) e hex.choose hex.choose_spec.1 hex.choose_spec.2
  congr 2


end SymPlGH.Paper.Section14Record
