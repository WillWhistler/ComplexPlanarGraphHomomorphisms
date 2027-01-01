module

public import SymPlGH.Paper.Section14PlusDiscWrapShapes
public import SymPlGH.Paper.Section14PlusDirectionsPlusCong

/-!
# The value identity of a crossing wrap of `D⁺` at the values of the keys (Rule 2 at the colour slots)

The value of a key whose disc is a crossing wrap, at the labels of the text (`PlusKeyDisc.val`), is, where the reading
of the gate is live, a nonzero multiple of `Ω_Γ ∘ rowsOn Q` of the value of the key of the disc inside it, and zero
elsewhere (`PlusWrapIdentity`; Lemma 14.51 at the read colour slots). With finitely many maps `Ω_Γ ∘ rowsOn Q` up to a
nonzero scalar (`WrapMapsFinite`), the value of the wrap is in the form of a shape of one hole (`plusWrap_hval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open SymPlGH.Core (LabelCongruence)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K

variable {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}

/-- **The value identity of a crossing wrap** (Lemma 14.51 at the read colour slots; to be supplied at every wrap key):
at every family `ℓ` of labels of the text at which the reading of the gate is live (`live ℓ`), the value of the wrap
key `Kw` is a nonzero multiple of the map `Ω` (`Ω_Γ ∘ rowsOn Q`, `Q` the read colour slots) of the value of the key
`Ki` of the disc inside it; where the reading is not live, the value of the wrap is zero. -/
def PlusWrapIdentity (Kw Ki : PlusKeyDisc X r₀ t words) (live : PlusTextLab X r₀ t → Prop)
    (Ω : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) : Prop :=
  ∀ ℓ, (live ℓ → ∃ c : 𝐊𝐤, c ≠ 0 ∧ Kw.val ℓ = c • Ω (Ki.val ℓ)) ∧ (¬ live ℓ → Kw.val ℓ = 0)

/-- **The value of a crossing wrap in the form of a shape of one hole** (the hypothesis `hval` of the recursion of the
values at a wrap entry): when the value identity holds with `Ω` a nonzero multiple of the member `ω i` of a finite
family, and the choice `v ℓ` of the entry is live exactly where the reading is, the value of the wrap key at `ℓ` is a
nonzero multiple of the shape `i` of `wrapShapes` at the choice `v ℓ` at the value of the inner key. -/
theorem plusWrap_hval {r m : ℕ} (ω : Fin m → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) (liveC : Fin r → Prop)
    (Kw Ki : PlusKeyDisc X r₀ t words) (live : PlusTextLab X r₀ t → Prop) (Ω : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow)
    (hid : PlusWrapIdentity Kw Ki live Ω) (i : Fin m) (a : 𝐊𝐤) (ha : a ≠ 0) (hΩ : Ω = a • ω i)
    (v : PlusTextLab X r₀ t → Fin r) (hv : ∀ ℓ, liveC (v ℓ) ↔ live ℓ) (ℓ : PlusTextLab X r₀ t) :
    ∃ c : 𝐊𝐤, c ≠ 0 ∧ Kw.val ℓ = c • (wrapShapes 𝐊𝐤 ω liveC).map i (v ℓ) (fun _ => Ki.val ℓ) :=
  wrap_hval ω liveC i (v ℓ) Ω a ha hΩ (Kw.val ℓ) (Ki.val ℓ)
    (fun h => (hid ℓ).1 ((hv ℓ).mp h)) (fun h => (hid ℓ).2 (fun h' => h ((hv ℓ).mpr h')))

end SymPlGH.Paper.Section14Record
