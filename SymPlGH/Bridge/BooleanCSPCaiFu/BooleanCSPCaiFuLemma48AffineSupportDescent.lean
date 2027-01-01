module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48ChartReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48ZeroChart
public import SymPlGH.Core.Boolean.BooleanQuadraticDefectFibres
public import SymPlGH.Problem.Binary.BinaryAffineRealSignConverse

/-!
# Lemma 4.8 on affine support

Either a physical zero-coordinate cap is already a smaller nonaffine
table, or the signs differ from a single quadratic only at the
all-ones chart point. In the latter case a physical signed parity
readout gives a nonaffine binary diagonal in the original field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
  SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport IsCFGWBinaryAffine)
open LinearMap (BilinForm)
open scoped Classical

noncomputable section

/-- The real phase bit on an affine support chart, normalized at zero. -/
theorem _root_.SymPlGH.GHStatement.BinaryAffineCoordinateChart.exists_realSignExponent
    (f : SymPlGH.Statement.Signature ℂ 2)
    (chart : BinaryAffineCoordinateChart f)
    (scale : ℂ) (vacuum : f.table (fun _ => 0) = scale)
    (signed : ∀ word, f.table word = 0 ∨ f.table word = scale ∨ f.table word = -scale) :
    ∃ exponent : (Fin chart.dimension → ZMod 2) → ZMod 2,
      exponent 0 = 0 ∧ ∀ x, f.table (chart.word x) = scale * booleanSign (exponent x) := by
  let exponent (x : Fin chart.dimension → ZMod 2) : ZMod 2 :=
    if f.table (chart.word x) = scale then 0 else 1
  refine ⟨exponent, by simp [exponent, vacuum], fun x => ?_⟩
  have nonzero : f.table (chart.word x) ≠ 0 := (chart.supportEquiv x).property
  by_cases positive : f.table (chart.word x) = scale
  · simp [exponent, booleanSign, positive]
  · rcases signed (chart.word x) with zero | same | negative
    · exact (nonzero zero).elim
    · exact (positive same).elim
    · rw [show exponent x = 1 by simp [exponent, positive]]
      simp [booleanSign, negative]

private theorem norm_ne_implies_ratio_fourth_ne_one
    (P : Presentation 2) (a b : P.K) (nonzero : a ≠ 0)
    (different : ‖presentationComplexEmbedding P b‖ ≠ ‖presentationComplexEmbedding P a‖) :
    (b / a) ^ 4 ≠ 1 := by
  intro root
  let emb := presentationComplexEmbedding P
  have aNZ : ‖emb a‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero emb).mpr nonzero)
  have powers := congrArg (fun x : P.K => ‖emb x‖) root
  change ‖emb ((b / a) ^ 4)‖ = ‖emb 1‖ at powers
  rw [map_pow, map_div₀, norm_pow, norm_div, map_one, norm_one] at powers
  have ratioOne : ‖emb b‖ / ‖emb a‖ = 1 :=
    (pow_left_inj₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one (by decide : 4 ≠ 0)).mp
      (by simpa only [one_pow] using powers)
  exact different ((div_eq_one_iff_eq aNZ).mp ratioOne)

private theorem consOne_eq_top_iff {k : ℕ} (x : Fin k → ZMod 2) :
    (Fin.cons 1 x : Fin (k + 1) → ZMod 2) = (fun _ => 1) ↔ x = (fun _ => 1) := by
  constructor
  · intro equal
    funext i
    exact congrFun equal i.succ
  · rintro rfl
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The affine-support branch of the signed even descent is entirely
physical. Either a signed smaller even zero section is nonaffine, or
the original palette already realizes the binary non-root terminal. -/
theorem caiFuActualSignedAffineSupport_descentOrDiagonal
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (resources : CaiFuActualLowParityResources P.palette)
    (rightSign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps P.palette)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (signScale : P.K) (signNZ : signScale ≠ 0)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then signScale else -signScale) else 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (scale : P.K) (scaleNZ : scale ≠ 0) (vacuum : source.sourceValue (fun _ => 0) = scale)
    (signed : ∀ word, source.sourceValue word = 0 ∨
      source.sourceValue word = scale ∨ source.sourceValue word = -scale)
    (affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (notAffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    (∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) ∧
      child.sourceValue (fun _ => 0) = scale ∧
      (∀ word, child.sourceValue word = 0 ∨ child.sourceValue word = scale ∨ child.sourceValue word = -scale)) ∨
    ∃ diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false),
      diagonal.sourceValue ![0,0] ≠ 0 ∧ diagonal.sourceValue ![1,1] ≠ 0 ∧
      (diagonal.sourceValue ![1,1] / diagonal.sourceValue ![0,0]) ^ 4 ≠ 1 := by
  let f := caiFuComplexBoundarySignature P source
  let emb := presentationComplexEmbedding P
  let c := emb scale
  have cNZ : c ≠ 0 := (map_ne_zero emb).mpr scaleNZ
  have cVacuum : f.table (fun _ => 0) = c := congrArg emb vacuum
  have cSigned (word : Fin (n + 2) → Fin 2) : f.table word = 0 ∨ f.table word = c ∨ f.table word = -c := by
    change emb (source.sourceValue word) = 0 ∨
      emb (source.sourceValue word) = c ∨ emb (source.sourceValue word) = -c
    rcases signed word with zero | positive | negative
    · simp [zero]
    · simp [positive, c]
    · simp [negative, c]
  by_cases anyCap : ∃ i : Fin (n + 2), ¬ IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n i source pin))
  · obtain ⟨i, outside⟩ := anyCap
    refine Or.inl ⟨caiFuActualSelectedZeroCap n i source pin, outside,
      caiFuActualSelectedZeroCap_even n i source pin pinValue even, ?_, ?_⟩
    · rw [caiFuActualSelectedZeroCap_value _ _ _ _ pinValue]
      have zeroWord :
          caiFuSelectedRightFibreWord (n + 1) i 0 (fun _ => 0) = fun _ => 0 := by
        unfold caiFuSelectedRightFibreWord
        rw [rotateAssignmentN_eq_iterate]
        have consZero : (Fin.cons 0 (fun _ : Fin (n + 1) => 0) : Fin (n + 2) → Fin 2) = fun _ => 0 := by
          funext j
          exact Fin.cases rfl (fun _ => rfl) j
        rw [consZero]
        rfl
      rw [zeroWord, vacuum]
    · intro word
      rw [caiFuActualSelectedZeroCap_value _ _ _ _ pinValue]
      exact signed _
  push Not at anyCap
  obtain ⟨⟨d, ports, lift, selected, support⟩⟩ := affineSupport.exists_coordinateChart f (cVacuum ▸ cNZ)
  let chart : BinaryAffineCoordinateChart f := ⟨d, ports, lift, selected, support⟩
  obtain ⟨exponent, exponentZero, exponentValue⟩ :=
    BinaryAffineCoordinateChart.exists_realSignExponent f chart c cVacuum cSigned
  have nonquadratic : ¬ ∃ (B : BilinForm (ZMod 2) (Fin d → ZMod 2))
      (phase : BooleanQuadraticRefinement B), ∀ x, phase x = exponent x := by
    rintro ⟨B, phase, equal⟩
    apply notAffine
    apply chart.isCFGWBinaryAffine_of_realQuadratic Complex.I c Complex.I_sq affineSupport phase
    intro x
    rw [equal]
    exact exponentValue x
  have large : 3 ≤ d := by
    by_contra! small
    apply nonquadratic
    exact exists_booleanQuadratic_of_card_le_two exponent exponentZero (by simpa using show d ≤ 2 by omega)
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have sections (i : Fin (k + 1)) : ∃ (B : BilinForm (ZMod 2) (booleanZeroCoordinate i))
      (phase : BooleanQuadraticRefinement B), ∀ x, phase x = exponent x.val :=
    caiFuActualSelectedZeroCap_chartQuadratic P n source pin pinValue chart exponent c cNZ
      exponentZero exponentValue i (anyCap (chart.ports i))
  obtain ⟨B, phase, defect⟩ :=
    exists_booleanQuadratic_with_top_defect exponent exponentZero sections nonquadratic
  obtain ⟨weights, nz₀, nz₁, distinct⟩ := phase.exists_defect_fibre_readouts (n := k) (by omega)
  let used := caiFuSignedTailPorts chart k rfl weights
  let diagonal := caiFuActualSignedEvenVacuumAt (n + 1) (chart.ports 0)
    source resources rightSign caps wire wireValue used
  let common := (emb signScale) ^ used.length * c
  have commonNZ : common ≠ 0 := mul_ne_zero (pow_ne_zero _ ((map_ne_zero emb).mpr signNZ)) cNZ
  let read (bit : ZMod 2) : ℂ := ∑ x : Fin k → ZMod 2,
    booleanSign (K := ℂ) (exponent (Fin.cons bit x) + ∑ i, weights i * x i)
  have first : emb (diagonal.sourceValue ![0,0]) = common * read 0 :=
    caiFuActualSignedEvenVacuumAt_chart_value P (n + 1) k source chart rfl resources rightSign
      caps wire wireValue signScale signValue even exponent c exponentValue weights 0
  have last : emb (diagonal.sourceValue ![1,1]) = common * read 1 :=
    caiFuActualSignedEvenVacuumAt_chart_value P (n + 1) k source chart rfl resources rightSign
      caps wire wireValue signScale signValue even exponent c exponentValue weights 1
  have phaseZero (x : Fin k → ZMod 2) : exponent (Fin.cons 0 x) = phase (Fin.cons 0 x) := by
    have proper : (Fin.cons 0 x : Fin (k + 1) → ZMod 2) ≠ (fun _ => 1) :=
      fun equal => zero_ne_one (congrFun equal 0)
    rw [defect, ite_eq_right proper, add_zero]
  have phaseOne (x : Fin k → ZMod 2) : exponent (Fin.cons 1 x) =
      phase (Fin.cons 1 x) + (if x = fun _ => 1 then 1 else 0) := by
    rw [defect]
    by_cases top : x = fun _ => 1
    · rw [ite_eq_left ((consOne_eq_top_iff x).mpr top), ite_eq_left top]
    · rw [ite_eq_right (fun equal => top ((consOne_eq_top_iff x).mp equal)), ite_eq_right top]
  have readNZ₀ : read 0 ≠ 0 := by simpa only [read, phaseZero] using nz₀
  have readNZ₁ : read 1 ≠ 0 := by simpa only [read, phaseOne] using nz₁
  have readDifferent : ‖read 1‖ ≠ ‖read 0‖ := by simpa only [read, phaseZero, phaseOne] using distinct
  have nza : diagonal.sourceValue ![0,0] ≠ 0 := by
    apply (map_ne_zero emb).mp
    rw [first]
    exact mul_ne_zero commonNZ readNZ₀
  have nzb : diagonal.sourceValue ![1,1] ≠ 0 := by
    apply (map_ne_zero emb).mp
    rw [last]
    exact mul_ne_zero commonNZ readNZ₁
  have normDifferent : ‖emb (diagonal.sourceValue ![1,1])‖ ≠ ‖emb (diagonal.sourceValue ![0,0])‖ := by
    rw [last, first, norm_mul common (read 1), norm_mul common (read 0)]
    exact fun equal => readDifferent (mul_left_cancel₀ (norm_ne_zero_iff.mpr commonNZ) equal)
  exact Or.inr ⟨diagonal, nza, nzb, norm_ne_implies_ratio_fourth_ne_one P _ _ nza normDifferent⟩

end

end SymPlGH.Bridge
