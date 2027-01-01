module

public import SymPlGH.Paper.Section14PlusKeyCommRun

/-!
# The top label and the direction together on the preserved set of a key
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


open SymPlGH.Core (LabelCongruence)
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

section Generic

variable {n : ℕ} {A B C E : Type} {op : A → A → A → A} {S : (Fin n → A) → Prop}

/-- A congruence depends only on the equivalence classes within a preserved set. -/
theorem keyLabelCongruence_iff {f : (Fin n → A) → B} {g : (Fin n → A) → C}
    (hp : PreservesRelation op S) (hf : LabelCongruence op S f)
    (he : ∀ a b, S a → S b → (f a = f b ↔ g a = g b)) : LabelCongruence op S g := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' h₁ h₂ h₃
  exact (he _ _ (hp a b c ha hb hc) (hp a' b' c' ha' hb' hc')).mp
    (hf a b c a' b' c' ha hb hc ha' hb' hc'
      ((he _ _ ha ha').mpr h₁) ((he _ _ hb hb').mpr h₂) ((he _ _ hc hc').mpr h₃))

/-- The two congruences needed at the gate, on the set of a key. -/
structure PlusKeyGateLaws (op : A → A → A → A) (S : (Fin n → A) → Prop)
    (top : (Fin n → A) → B) (dir : (Fin n → A) → C) : Prop where
  pres : PreservesRelation op S
  topCongr : LabelCongruence op S top
  pairCongr : LabelCongruence op S (fun z => (top z, dir z))

variable {top : (Fin n → A) → B} {dir : (Fin n → A) → C}

/-- The gate selects one class of the first congruence. -/
theorem PlusKeyGateLaws.gate (h : PlusKeyGateLaws op S top dir) (hm : IsMalTsev op)
    (b : B) {S' : (Fin n → A) → Prop} (hg : ∀ z, S' z ↔ S z ∧ top z = b) :
    PlusKeyGateLaws op S' top dir := by
  have hsub := fun z (hz : S' z) => ((hg z).mp hz).1
  refine ⟨?_, labelCongruence_mono op h.topCongr hsub, labelCongruence_mono op h.pairCongr hsub⟩
  intro u v w hu hv hw
  obtain ⟨hu', eu⟩ := (hg u).mp hu
  obtain ⟨hv', ev⟩ := (hg v).mp hv
  obtain ⟨hw', ew⟩ := (hg w).mp hw
  refine (hg _).mpr ⟨h.pres u v w hu' hv' hw', ?_⟩
  have eq := h.topCongr u v w u u u hu' hv' hw' hu' hu' hu' rfl (ev.trans eu.symm) (ew.trans eu.symm)
  have hi : (fun i => op (u i) (u i) (u i)) = u := funext fun _ => hm.1 _ _
  exact eq.trans ((congrArg top hi).trans eu)

/-- Recover the congruence of an actual code from its directions and top parts on the set. -/
theorem PlusKeyGateLaws.codes (h : PlusKeyGateLaws op S top dir) (cd : (Fin n → A) → E)
    (he : ∀ a b, S a → S b → (cd a = cd b ↔ top a = top b ∧ dir a = dir b)) :
    LabelCongruence op S cd := by
  refine keyLabelCongruence_iff h.pres h.pairCongr ?_
  intro a b ha hb
  rw [Prod.mk.injEq]
  exact (he a b ha hb).symm

end Generic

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
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (𝐥𝐰)
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

set_option maxHeartbeats 4000000 in
/-- The commuting key at a text satisfies both congruences on its named nonzero rows. -/
theorem plusKeyZOn_gate_laws {words : List GroupWordNode} (Cf : FramedCyclicPresentation D period)
    (finite : Cf.HasFiniteRawType) (N : ℕ) {φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev φ)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ) {r₀ : Record} {ws : WordProgram}
    {c : CExpr (𝐔).signature} {t : ClosedTextOn X ws c} (K : PlusKeyDiscZOn X r₀ t words)
    (F : PlusKeyGeom K N) (hcomm : PlusKeyComm φ K) :
    PlusKeyGateLaws φ (fun z => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words z ∧
        ∃ ℓ, plusLab ws t.hE z = some ℓ ∧ K.val ℓ ≠ 0)
      (fun z => (plusLab ws t.hE z).elim 1
        fun ℓ => Expr.top ((𝐔).toMirrors K.expr) ((𝐔).labelsToMirrors K.expr (K.labK ℓ)))
      (fun z => lineDir (routeLetters X).K.K ((plusLab ws t.hE z).elim 0 K.val)) := by
  obtain ⟨hp, hdir⟩ := plusKeyZOn_text_pres_congr_comm X Cf finite N hmal hfam K F hcomm
  refine ⟨hp, ?_, keyLabelCongruence_iff hp hdir ?_⟩
  · let I := plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words
    have hI : PreservesRelation φ I := plusInv_preserved (le_refl _) _ _ t.hE hmal hfam words
    have ht := top_labelCongruence_of_comm3 (𝐓𝐋𝐔) (textLabelCode 𝐓𝐃)
      (plusReaders_le X (routeTyping X) (concExtra X)) (𝐂𝐋) φ K.lift ((𝐔).toMirrors K.expr)
      (fun z => (𝐔).labelsToMirrors K.expr (K.labZ z)) I hcomm I (fun _ h => h)
    refine labelCongruence_transport ht (fun _ hz => hz.1) (fun _ hz => hz.1) hI ?_
    intro z hz
    obtain ⟨ℓ, hℓ⟩ := plusLab_isSome ws t.hE words hz
    rw [hℓ, (F.names z ℓ hℓ).1]
    rfl
  · have hr : ∀ ℓ, lineDir (routeLetters X).K.K (K.val ℓ) ∈ Set.range (plusDir X Cf finite N) :=
      fun ℓ => plusDir_spec X Cf finite N K.lift K.expr (K.labK ℓ) F.port_le (K.frontK ℓ)
        (K.frontK_letters ℓ) (F.lines (K.frontK ℓ) (K.frontK_letters ℓ)) K.station
    rintro a b ⟨-, ℓ, hℓ, -⟩ ⟨-, ℓ', hℓ', -⟩
    rw [hℓ, hℓ', Prod.mk.injEq]
    exact dirCodeSucc_eq_iff (plusDir_injective X Cf finite N) (hr ℓ) (hr ℓ')


end SymPlGH.Paper.Section14Record
