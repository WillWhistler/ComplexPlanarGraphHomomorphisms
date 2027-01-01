module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38CosetSupportDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38AffineProjection
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38AntipodalUnary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38TernaryPhase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38UnaryPhase
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauScaledDescent

/-!
# The actual right unary of Cai–Fu Lemma 3.8

Pin a nonaffine face when one is present. With all faces affine,
the entries either share a fourth power or form one antipodal pair.
The weighted caps handle nonaffine and proper affine supports.
On full support, the phase criterion reduces the remaining cases
to the explicit binary and cubic probes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine
  BinaryAffineSupport binaryWordBits binaryWordBitsEquiv)

private theorem first_fibre_word (n : ℕ) (bit : Fin 2) (tail : Fin (n + 1) → Fin 2) :
    caiFuSelectedRightFibreWord (n + 1) 0 bit tail = Fin.cons bit tail := by
  have hwidth : NeZero (n + 2) := ⟨by omega⟩
  unfold caiFuSelectedRightFibreWord
  funext i
  rw [@rotateAssignmentN_apply 2 (n + 2) hwidth]
  have hstep : Fin.ofNat (n + 2) ((n + 1 + 1) - (0 : Fin (n + 2)).val) = 0 := by
    apply Fin.ext
    simp
  rw [hstep, add_zero]

private theorem affineFirstFibre_support (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false)) (bit : Fin 2)
    (affine : IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source 0 bit)) :
    IsBinaryAffineSupport (⟨n + 1, fun tail => source.sourceValue (Fin.cons bit tail)⟩ :
      SymPlGH.Statement.Signature P.K 2) := by
  let table (tail : Fin (n + 1) → Fin 2) := source.sourceValue (Fin.cons bit tail)
  let fibre : SymPlGH.Statement.Signature P.K 2 := ⟨n + 1, table⟩
  let embed := presentationComplexEmbedding P
  have exactFibre : caiFuSelectedFibreSignature P n source 0 bit = fibre.map embed := by
    apply congrArg (fun entries => (⟨n + 1, entries⟩ : SymPlGH.Statement.Signature ℂ 2))
    funext word
    change embed (source.sourceValue (caiFuSelectedRightFibreWord (n + 1) 0 bit word)) =
      embed (source.sourceValue (Fin.cons bit word))
    rw [first_fibre_word]
  by_cases live : ∃ word, table word ≠ 0
  · obtain ⟨word, present⟩ := live
    have embedded : (fibre.map embed).table word ≠ 0 := (map_ne_zero embed).mpr present
    exact (caiFuIsBinaryAffineSupport_map_iff fibre embed).mp
      ((exactFibre ▸ affine).is_binary_affine_support Complex.I Complex.I_sq _ ⟨word, embedded⟩)
  · exact caiFuEmptyTable_affineSupport table (fun word => not_ne_iff.mp (fun h => live ⟨word, h⟩))

private theorem outsideAffine_has_liveWord (P : Presentation 2) {arity : ℕ}
    (source : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ word, source.sourceValue word ≠ 0 := by
  classical
  by_contra! zero
  apply outside
  refine ⟨0, [], [], ?_⟩
  intro word
  change Fin arity → Fin 2 at word
  change presentationComplexEmbedding P (source.sourceValue word) = _
  rw [zero word, map_zero]
  split_ifs <;> simp

private def fullCoordinateChart {K : Type} [Field K] (f : SymPlGH.Statement.Signature K 2)
    (full : ∀ word, f.table word ≠ 0) : BinaryAffineCoordinateChart f where
  dimension := f.arity
  ports := Function.Embedding.refl _
  lift := LinearMap.id
  selected _ _ := rfl
  support_iff word := ⟨fun _ => ⟨binaryWordBits word, rfl⟩, fun _ => full word⟩

/-- With the pin resources and a fourth-root probe, every non-affine boundary yields an actual
    unary boundary whose signature is not affine. -/
theorem CaiFuLemma38PinResources.exists_outsideAffineUnary
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette)
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] = scale * (if bit = 0 then 1 else weight)) :
    ∀ (arity : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin arity => false)),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) →
      ∃ unary : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false),
        ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P unary) := by
  classical
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    intro source outside
    cases arity with
    | zero => exact False.elim (outside (caiFuActualNullary_literalComplexAffine P source))
    | succ pred =>
      cases pred with
      | zero => exact ⟨source, outside⟩
      | succ n =>
        let f := caiFuComplexBoundarySignature P source
        let embed := presentationComplexEmbedding P
        by_cases bad : ∃ slot bit, ¬ IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source slot bit)
        · obtain ⟨slot, bit, witness⟩ := bad
          rcases show bit = 0 ∨ bit = 1 by omega with rfl | rfl
          · exact ih (n + 1) (by omega) (caiFuActualSelectedUnaryCap n slot source resources.zero_pin)
              (fun affine => witness (caiFuActualSelectedUnaryCap_delta_affine_reflect P n slot source
                resources.zero_pin 0 resources.zeroScale resources.zeroNe resources.readZero affine))
          · exact ih (n + 1) (by omega) (caiFuActualSelectedUnaryCap n slot source resources.onePin)
              (fun affine => witness (caiFuActualSelectedUnaryCap_delta_affine_reflect P n slot source
                resources.onePin 1 resources.oneScale resources.oneNe resources.readOne affine))
        have sections (slot : Fin (n + 2)) (bit : Fin 2) :
            IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source slot bit) := by
          by_contra outside
          exact bad ⟨slot, bit, outside⟩
        rcases caiFuActualAffineSections_commonFourth_or_antipodalPair P n source sections with uniform | exceptional
        · obtain ⟨common, powers⟩ := uniform
          have live := outsideAffine_has_liveWord P source outside
          by_cases support : IsBinaryAffineSupport f
          · by_cases full : ∀ word, source.sourceValue word ≠ 0
            · let chart := fullCoordinateChart f (fun word => (map_ne_zero embed).mpr (full word))
              let vacuum := source.sourceValue (fun _ => 0)
              let scalar := embed vacuum
              have vacNe : vacuum ≠ 0 := full _
              have scalarNe : scalar ≠ 0 := (map_ne_zero embed).mpr vacNe
              have roots (word : Fin (n + 2) → Fin 2) (present : source.sourceValue word ≠ 0) :
                  (source.sourceValue word / vacuum) ^ 4 = 1 := by
                rw [div_pow, powers word present, ← powers (fun _ => 0) vacNe,
                  div_self (pow_ne_zero _ vacNe)]
              obtain ⟨exponent, atZero, exactRead⟩ :=
                caiFuActualChart_exists_fourthExponent P source chart vacNe roots
              let phase (word : Fin (n + 2) → Fin 2) := exponent (binaryWordBits word)
              have read (word : Fin (n + 2) → Fin 2) :
                  embed (source.sourceValue word) = scalar * fourthPhase Complex.I (phase word) := by
                have restore : chart.word (binaryWordBits word) = word :=
                  (binaryWordBitsEquiv (n + 2)).symm_apply_apply word
                have exactWord := exactRead (binaryWordBits word)
                exact (congrArg (fun bits => f.table bits) restore).symm.trans exactWord
              cases n with
              | zero => exact resources.binaryPhase_exists_outsideAffineUnary source scalar scalarNe phase read outside
              | succ small =>
                cases small with
                | zero =>
                  obtain ⟨child, badChild⟩ :=
                    resources.ternaryPhase_exists_outsideAffineBinary source scalar scalarNe phase read sections outside
                  exact ih 2 (by omega) child badChild
                | succ k =>
                  have large : 3 ≤ k + 1 + 1 + 1 := by omega
                  exact False.elim (outside (caiFuFourthRootAffineSupport_of_literalSections P (k + 1 + 1)
                    (k + 1 + 1 + 1) large source support chart rfl scalar scalarNe exponent atZero exactRead
                    (fun i => sections (chart.ports i) 0) (sections _ 1)))
            · obtain ⟨missing, absent⟩ := not_forall.mp full
              obtain ⟨slot, smaller⟩ := caiFuActualSelectedUnaryCap_exists_nonaffine_of_properAffineSupport P n source
                probe weight scale root scaleNe probeRead support live ⟨missing, not_ne_iff.mp absent⟩ outside
              exact ih (n + 1) (by omega) _ smaller
          · let original : SymPlGH.Statement.Signature P.K 2 := ⟨n + 2, source.sourceValue⟩
            have nonaffine : ¬ IsBinaryAffineSupport original := fun affine =>
              support ((caiFuIsBinaryAffineSupport_map_iff original embed).mpr affine)
            obtain ⟨child, outsideChild⟩ := resources.nonaffineSupport_exists_smallerChild n source probe
              weight scale common root scaleNe probeRead live nonaffine
              (fun bit => affineFirstFibre_support P n source bit (sections 0 bit)) powers
            exact ih (n + 1) (by omega) child outsideChild
        · obtain ⟨first, second, firstNe, secondNe, unequal, antipodal, support⟩ := exceptional
          exact caiFuActualAntipodalPair_exists_outsideAffineUnary P probe weight scale root scaleNe probeRead
            (n + 1) source first second firstNe secondNe unequal antipodal support

/-- The pin resources give a right unary whose ratio is not a fourth root of unity. -/
theorem CaiFuLemma38PinResources.exists_nonFourthRightUnary
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette)
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] = scale * (if bit = 0 then 1 else weight))
    {arity : ℕ} (source : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ (unary : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false)) (scalar ratio : P.K),
      scalar ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
        ∀ bit : Fin 2, unary.sourceValue ![bit] = scalar * (if bit = 0 then 1 else ratio) := by
  obtain ⟨unary, bad⟩ := resources.exists_outsideAffineUnary probe weight scale root scaleNe probeRead arity source outside
  obtain ⟨scalar, ratio, scalarNe, ratioNe, escape, table⟩ :=
    caiFuActualOutsideAffineUnary_exists_nonFourthRatio P unary bad
  exact ⟨unary, scalar, ratio, scalarNe, ratioNe, escape, table⟩

end SymPlGH.Bridge
