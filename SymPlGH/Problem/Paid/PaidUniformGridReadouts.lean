module

public import SymPlGH.Problem.Paid.PaidUniformActualGridMoments
public import SymPlGH.Problem.Paid.PaidGridModulusProbe

/-!
# Uniform moments from the physical grid readouts

The modulus-square sandwich adjoins the strict positive grid
probe and keeps the component moment and its grid collapse.
One representative per site gives the two exact grid letters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor)
open SymPlGH.Bridge (qbarComplexEmbedding)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The original Gram, grid equality, and two paid moment readouts
give one uniform character in the original physical cube chart. -/
theorem exists_uniformGridMoments_of_paidGridReadouts
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (base gram equal moment grid : Fin b) (tag : Fin 2)
    (originalRead : M base = Matrix.of (fun x y => lift (D.nativeTable x y)))
    (baseTag : B base 0 1) (placed : B moment tag tag)
    (gramTag : B gram tag tag) (equalTag : B equal tag tag) (gridTag : B grid tag tag)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    {A : Type} [Fintype A] [Nonempty A] {width e : ℕ} (coord : Dom tag ≃ A × (Fin width × Cube e))
    (positive : 0 < width)
    (twins : ∀ x y : Dom tag, D.NativeTwins tag x y → (coord x).1 = (coord y).1)
    (ω : Dom tag → ℂ) (n : ℕ) (coef : A → ℂ) (h : A → Cube e) (L : ℝ) (LPositive : 0 < L)
    (amplitude : ∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L)
    (momentRead : ∀ x y : Dom tag, E.complexEmbedding (M moment x.val y.val) =
      if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
        (character (h (coord x).1) (coord x).2.2 : ℂ) * (character (h (coord x).1) (coord y).2.2 : ℂ) else 0)
    (law : ∀ a s, gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ))
    (diag : ℝ) (diagPositive : 0 < diag) (ρ : Fin e → ℝ)
    (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (modulus : ∀ x y : Dom tag, ‖E.complexEmbedding (M gram x.val y.val)‖ =
      if (coord x).1 = (coord y).1 then diag * tensor ρ (coord x).2.2 (coord y).2.2 else 0)
    (equality : ∀ x y : Dom tag, M equal x.val y.val = if (coord x).2.2 = (coord y).2.2 then 1 else 0)
    (collapsed : ∀ x y : Dom tag, E.complexEmbedding (M grid x.val y.val) =
      (width : ℂ)^2 * (L : ℂ) * (∑ a ∈ Finset.univ.filter (fun a => coef a ≠ 0),
        (character (h a) (coord x).2.2 : ℂ) * (character (h a) (coord y).2.2 : ℂ))) :
    ∃ bits : Cube e, ∀ a s, gridComponentMoment coord ω n a s = coef a * (character bits s : ℂ) := by
  obtain ⟨G,ψ,M',B',ψRead,keep,probeTag,readProbe,⟨available⟩⟩ :=
    exists_paidGridModulusProbe E M U Dom B T gram equal tag gramTag equalTag paid coord diag ρ modulus equality
  let lifted := ψ.toRingHom.comp lift
  have fieldLift (x : F.K) : G.intoQbar (lifted x) = F.intoQbar x :=
    (ψRead (lift x)).trans (fieldRead x)
  have readOld (i : Fin b) (x y : Dom tag) : G.complexEmbedding (M' (i.castAdd 3) x.val y.val) =
      E.complexEmbedding (M i x.val y.val) := by
    rw [(keep i).1]
    exact congrArg qbarComplexEmbedding (ψRead (M i x.val y.val))
  have orig : M' (base.castAdd 3) = Matrix.of (fun x y => lifted (D.nativeTable x y)) := by
    rw [(keep base).1,originalRead]
    rfl
  have placedBase : B' (base.castAdd 3) 0 1 := by simpa only [(keep base).2] using baseTag
  have placedMoment : B' (moment.castAdd 3) tag tag := by simpa only [(keep moment).2] using placed
  let labels : Fin 2 → Fin (b+3) := ![Fin.last (b+2),grid.castAdd 3]
  let a : A := Classical.choice inferInstance
  let pick (z : Cube e) : Dom tag := coord.symm (a,⟨0,positive⟩,z)
  let Y (i : Fin 2) : Matrix (Cube e) (Cube e) G.K := fun s t =>
    M' (labels i) (pick s).val (pick t).val
  have placedGrid (i : Fin 2) : B' (labels i) tag tag := by
    fin_cases i
    · exact probeTag
    · change B' (grid.castAdd 3) tag tag
      rw [(keep grid).2]
      exact gridTag
  let scale : ℝ := (Fintype.card A : ℝ) * width ^ 2 * diag ^ 2
  let ρ₂ (j : Fin e) : ℝ := ρ j ^ 2
  have scalePositive : 0 < scale := by
    have fibres : 0 < (width : ℝ) := Nat.cast_pos.mpr positive
    have count : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_pos (mul_pos count (pow_pos fibres _)) (pow_pos diagPositive _)
  have gridSpectrum (x y : Dom tag) :
      G.complexEmbedding (M' (labels 1) x.val y.val) =
        (realGridCharacterMixture (Finset.univ.filter (fun a => coef a ≠ 0))
          (fun _ => (width : ℝ)^2 * L) h (coord x).2.2 (coord y).2.2 : ℂ) := by
    rw [show labels 1 = grid.castAdd 3 by rfl,readOld,collapsed]
    simp only [realGridCharacterMixture,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_natCast,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have gridRead (i : Fin 2) (x y : Dom tag) :
      M' (labels i) x.val y.val = Y i (coord x).2.2 (coord y).2.2 := by
    apply G.complexEmbedding.injective
    change _ = G.complexEmbedding (M' (labels i) (pick (coord x).2.2).val (pick (coord y).2.2).val)
    fin_cases i
    · change G.complexEmbedding (M' (Fin.last (b+2)) x.val y.val) =
        G.complexEmbedding (M' (Fin.last (b+2)) (pick (coord x).2.2).val (pick (coord y).2.2).val)
      simp only [readProbe,pick,Equiv.apply_symm_apply]
    · change G.complexEmbedding (M' (labels 1) x.val y.val) =
        G.complexEmbedding (M' (labels 1) (pick (coord x).2.2).val (pick (coord y).2.2).val)
      simp only [gridSpectrum,pick,Equiv.apply_symm_apply]
  have positiveProbe (s t : Cube e) : G.complexEmbedding (Y 0 s t) = (scale * tensor ρ₂ s t : ℝ) := by
    change G.complexEmbedding (M' (Fin.last (b+2)) (pick s).val (pick t).val) = _
    simpa only [pick,Equiv.apply_symm_apply,scale,ρ₂] using readProbe (pick s) (pick t)
  have mixture (s t : Cube e) : G.complexEmbedding (Y 1 s t) =
      (realGridCharacterMixture (Finset.univ.filter (fun a => coef a ≠ 0))
        (fun _ => (width : ℝ)^2 * L) h s t : ℂ) := by
    simpa only [pick,Equiv.apply_symm_apply] using gridSpectrum (pick s) (pick t)
  exact D.exists_uniformGridMoments_of_actualGridMixture reduced zeroFree notHard G lifted fieldLift
    M' (fun i x => ψ (U i x)) B' T (base.castAdd 3) (moment.castAdd 3) tag orig placedBase placedMoment
    available coord positive twins ω n coef h L LPositive amplitude (fun x y => (readOld moment x y).trans
      (momentRead x y)) law
    Y labels placedGrid gridRead (Y 0) (Y 1)
    (PlanarBinaryGraphValue.of_mem (Set.mem_range_self 0))
    (PlanarBinaryGraphValue.of_mem (Set.mem_range_self 1))
    ρ₂ (fun j => ⟨pow_pos (strict j).1 2,pow_lt_one₀ (strict j).1.le (strict j).2 (by decide)⟩)
    scale scalePositive positiveProbe mixture

end SymPlGH.TwoSorted.TwinPhaseCompletionData
