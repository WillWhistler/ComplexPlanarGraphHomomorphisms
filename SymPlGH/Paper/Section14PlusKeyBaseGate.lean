module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateNest
public import SymPlGH.Paper.Section14PlusKeyGateSig

/-! # Gates represented by an expression in the original signature -/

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
set_option maxHeartbeats 240000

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


/-- The original expression is retained, with labels on its image in the signature with mirrors. -/
def BaseGate (g : GateValue (𝐂)) : Prop :=
  FromSig (S₀ := (𝐔).signature) (𝐂) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx g

namespace BaseGate
variable {u v : List (Fin (𝐔).letters)}

theorem of_eval (e : Expr (𝐔).signature u v) (ℓ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors e))
    (h : LabOne _ ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) :
    BaseGate X (eval (𝐂) ((𝐔).toMirrors e) ℓ h hp) :=
  ⟨e,ℓ,h,hp,rfl⟩

theorem lookup (e : Expr (𝐔).signature u v) (f : ℕ → ℕ) {g}
    (h : plusEvalL X ((𝐔).toMirrors e) f = some g) : BaseGate X g := by
  unfold plusEvalL at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact of_eval X e _ _ _
  · contradiction

theorem ids (w : List (Fin (𝐔).letters)) : BaseGate X (GateValue.ids (𝐂) w) :=
  FromSig.ids (S₀ := (𝐔).signature) (𝐂) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx w

variable {X} {f g j : GateValue (𝐂)}

theorem at_words (h : BaseGate X g) (hs : g.src = u) (ht : g.tgt = v) :
    ∃ e : Expr (𝐔).signature u v, ∃ (ℓ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors e))
      (h : LabOne _ ℓ) (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v),
        eval (𝐂) ((𝐔).toMirrors e) ℓ h hp = g := by
  subst u v
  exact h

theorem tensor (hf : BaseGate X f) (hg : BaseGate X g) : BaseGate X (GateValue.tensor (C := 𝐂) f g) :=
  FromSig.tensor (S₀ := (𝐔).signature) (C := 𝐂) (φ := (𝐔).embedIdx) (hi := (𝐔).input_embedIdx)
    (ho := (𝐔).output_embedIdx) (f := f) (g := g) hf hg

theorem comp (hf : BaseGate X f) (hg : BaseGate X g) : BaseGate X (GateValue.comp (C := 𝐂) f g) :=
  FromSig.comp (S₀ := (𝐔).signature) (C := 𝐂) (φ := (𝐔).embedIdx) (hi := (𝐔).input_embedIdx)
    (ho := (𝐔).output_embedIdx) (f := f) (g := g) hf hg

theorem wrapGate (hf : BaseGate X f) (hg : BaseGate X g) (hj : BaseGate X j)
    (D : List (Fin (𝐔).letters)) : BaseGate X (GateValue.wrapGate (C := 𝐂) f g j D) :=
  (hf.tensor (X := X) hg).comp (X := X) (hj.tensor (X := X) (ids X D))

theorem rightSteps (hf : BaseGate X f) (hg : BaseGate X g)
    (A B : List (Fin (𝐔).letters)) : BaseGate X (GateValue.rightSteps (C := 𝐂) f g A B) :=
  (hf.tensor (X := X) (ids X B)).comp (X := X) ((ids X A).tensor (X := X) hg)

end BaseGate


end SymPlGH.Paper.Section14Record
