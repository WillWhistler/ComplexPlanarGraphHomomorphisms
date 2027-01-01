module

public import SymPlGH.Even.Direct.VariantNames
public import SymPlGH.Even.Direct.Table.TableVariantGates
public import SymPlGH.Even.Direct.OppositeSourceFree

/-!
# The rails of the local codes read the numbered passages of the table

Lemma 14.24 (one copy `D_v` of `D` is made for each label. Its passages, with the code on the input
left, are `c_(v,A) = v`, `c_(v,B) = g⁻¹`; the passages of the two maximal codes through a strand do not depend on the
source).

The carriers of the local codes on the two strands (`localRailCarrierL`, `localRailCarrierR`) pass a copy `D_v` by its
variant passage, `v` through `A_L` and `g⁻¹` through `A_R`, and a maximal code by its typed probe at the source one
(`localRailCarrierL_pass_variant`, `localRailCarrierL_pass_maximal`, `localRailCarrierR_pass`,
`localRailCarrierR_pass_variant`). The passage of a maximal code through a strand is the same at every source
(`EvenTableLetters.codeStrand_maximal_sourceFree`, from `codeStrandL_right_eq` and `codeStrandR_left_eq`). In the
numbering of the colours of the codes of the table these are the numbered passages of the table
(`EvenTableLetters.localPassage`, `EvenTableLetters.localPassage_variant`, `EvenTableLetters.localPassage_maximal`): the
variant passage of the copy and the code passage at the source one, which is the code passage at every source
(`EvenTableLetters.codePassage_maximal_sourceFree`). A rail name of the typed datum at the lift `l` passes the copy of
global sort `v` by the copy `l v` and a maximal code by its passage, moved to the letter coordinates
(`leftRailLabelledName_typed_pass_variant`, `leftRailLabelledName_typed_pass_maximal`,
`rightRailLabelledName_typed_pass_variant`, `rightRailLabelledName_typed_pass_maximal`). So the gate squares of the
table (`EvenTableLetters.CodeGates`, `EvenTableLetters.variantGates_of_cubes`) are read on the passages of the rails of
the typed datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-- The number of a code of the entrance in the table: `Q_R`, `Q_L`, `D_R` are the codes `0`, `1`, `2`. -/
def entranceCodeNum : EntranceCode → ℕ
  | .right => 0
  | .left => 1
  | .classCode => 2

/-- Decoding the number of an entrance code gives the code. -/
@[simp] theorem codeOfNat_entranceCodeNum (c : EntranceCode) : codeOfNat (entranceCodeNum c) = c := by
  cases c <;> rfl

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

namespace EvenTableLetters

variable {D DL DR C} (E : EvenTableLetters D DL DR C)

/-- **The numbered passage of a local code through a strand** (Lemma 14.24): a copy by its variant passage, a
maximal code by its code passage at the source one. -/
def localPassage (s : Bool) : VariantCode D DL DR C → ℕ → ℕ → ℕ → ℕ → ℂ
  | .inl v => E.variantPassage s v
  | .inr b => E.codePassage (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C))) s 1

/-- **The numbered passage of a copy at numbered colours** is the entry of its passage through the strand: the
variant through `A_L` and `g⁻¹` through `A_R` (Lemma 14.24). -/
theorem localPassage_variant (s : Bool) (v : ClassVariant D DL DR C) (f x : Fin q)
    (j l : EntranceCodeType D (L := L) (T := T) DR .classCode) :
    E.localPassage s (.inl v) f.val (E.Ts.eZ .classCode j).val (E.Ts.eZ .classCode l).val x.val =
      variantStrand s v (f, j) (l, x) := by
  change E.variantPassage s v f.val (E.Ts.eZ .classCode j).val (E.Ts.eZ .classCode l).val x.val = _
  rw [E.variantPassage_fin s v f x (E.Ts.eZ .classCode j) (E.Ts.eZ .classCode l)]
  simp only [Equiv.symm_apply_apply]

/-- **The numbered passage of a maximal code at numbered colours** is the entry of its passage through the strand at
the source one (Lemma 14.24). -/
theorem localPassage_maximal (s b : Bool) (f x : Fin q)
    (j l : EntranceCodeType D (L := L) (T := T) DR (LocalCode.forget (.inr b : VariantCode D DL DR C))) :
    E.localPassage s (.inr b) f.val (E.Ts.eZ (LocalCode.forget (.inr b : VariantCode D DL DR C)) j).val
        (E.Ts.eZ (LocalCode.forget (.inr b : VariantCode D DL DR C)) l).val x.val =
      E.codeStrand s (E.sourceAt 1) (LocalCode.forget (.inr b : VariantCode D DL DR C)) (f, j) (l, x) := by
  cases b with
  | false =>
      change E.codePassage 1 s 1 f.val (E.Ts.eZ .left j).val (E.Ts.eZ .left l).val x.val = _
      rw [E.codePassage_fin 1 s 1 f x (E.Ts.eZ .left j) (E.Ts.eZ .left l)]
      erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
  | true =>
      change E.codePassage 0 s 1 f.val (E.Ts.eZ .right j).val (E.Ts.eZ .right l).val x.val = _
      rw [E.codePassage_fin 0 s 1 f x (E.Ts.eZ .right j) (E.Ts.eZ .right l)]
      erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl

section SourceFree

variable
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

include fixed finite in
/-- **The passage of a maximal code through a strand is the same at every source** (Lemma 14.24): the own
rectangle of `Q_s` on its own strand at every source, the opposite passage by `codeStrandL_right_eq` and
`codeStrandR_left_eq`. -/
theorem codeStrand_maximal_sourceFree (s b : Bool) (t t' : NativeSourceUnit period phasePeriod) :
    E.codeStrand s t (LocalCode.forget (.inr b : VariantCode D DL DR C)) =
      E.codeStrand s t' (LocalCode.forget (.inr b : VariantCode D DL DR C)) := by
  cases s <;> cases b
  · rfl
  · exact codeStrandL_right_eq D DL DR C fixed finite t t'
  · exact codeStrandR_left_eq D DL DR C fixed finite t t'
  · rfl

include fixed finite in
/-- **The numbered passage of a maximal code is the same at every source** (Lemma 14.24): at every source it is the
numbered passage of the local code at the source one. -/
theorem codePassage_maximal_sourceFree (s b : Bool) (t : ℕ) :
    E.codePassage (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C))) s t =
      E.localPassage s (.inr b) := by
  have h : E.codeStrand s (E.sourceAt t)
        (codeOfNat (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C)))) =
      E.codeStrand s (E.sourceAt 1)
        (codeOfNat (entranceCodeNum (LocalCode.forget (.inr b : VariantCode D DL DR C)))) := by
    cases b
    · exact E.codeStrand_maximal_sourceFree fixed finite s false (E.sourceAt t) (E.sourceAt 1)
    · exact E.codeStrand_maximal_sourceFree fixed finite s true (E.sourceAt t) (E.sourceAt 1)
  unfold localPassage codePassage
  rw [h]

end SourceFree

end EvenTableLetters

section Carriers

variable (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {D DL DR C} (E : EvenTableLetters D DL DR C)

/-- **A copy passes `A_L` by its variant** (Lemma 14.24, `c_(v,A) = v`). -/
theorem localRailCarrierL_pass_variant (v : ClassVariant D DL DR C) :
    (localRailCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite).pass (.inl v) =
      EvenTableLetters.variantStrand false v :=
  localRailCarrierL_variant D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite v

/-- **A maximal code passes `A_L` by its passage through the strand at the source one** (Lemma 14.24). -/
theorem localRailCarrierL_pass_maximal (b : Bool) :
    (localRailCarrierL D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite).pass (.inr b) =
      E.codeStrand false (E.sourceAt 1) (LocalCode.forget (.inr b : VariantCode D DL DR C)) := by
  rw [E.sourceAt_one]
  exact tableProbeL_passage D DL DR C fixed _ _

/-- **Every local code passes `A_R` by its passage through the strand at the source one** (Lemma 14.24,
`c_(v,B) = g⁻¹` for every copy). -/
theorem localRailCarrierR_pass (c : VariantCode D DL DR C) :
    (localRailCarrierR D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite).pass c =
      E.codeStrand true (E.sourceAt 1) (LocalCode.forget c) := by
  rw [E.sourceAt_one]
  exact localProbeR_passage D DL DR C ex opposite fixes probes fixed c

/-- **A copy passes `A_R` by `g⁻¹`, its variant strand** (Lemma 14.24). -/
theorem localRailCarrierR_pass_variant (v : ClassVariant D DL DR C) :
    (localRailCarrierR D DL DR C ex opposite fixes probes fixed M edge left right conjK keep finite).pass (.inl v) =
      EvenTableLetters.variantStrand true v :=
  (localProbeR_passage D DL DR C ex opposite fixes probes fixed (.inl v)).trans rfl

end Carriers

end SymPlGH.Record.Direct
