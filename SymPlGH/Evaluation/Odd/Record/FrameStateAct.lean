module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordShape
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank

/-!
# The actual elements of the compressed frame algebra at a placement of the codes

Lemma 15.17 (a projection of the unit `R` is available when it is a realisable `R`-bimodule projection; these are
central in `R`, closed under products and finitely many), Theorem 13.16 and Lemmas 13.19 and 13.28 (algebraic entries).

At a frame chart, the actual elements of the compressed frame algebra (`frameStateActOf`, compressions of frame states
that are members up to a nonzero factor at the chart) satisfy the hypotheses of the choice of the root: the compressed
unit is actual when the frame unit is a member (`frameStateActOf_unit`), the compressed product of two actual elements
is actual when the frame product is a member and the regular projection is central for it (`frameStateActOf_prod`),
nonzero multiples of actual elements are actual (`frameStateActOf_smul`), the actual elements lie on finitely many rays
when the boundary gadgets of the palette between the empty word and the frame word do (`frameStateActOf_finite`), and
every actual element is a nonzero multiple of one with algebraic entries when the chart and the coordinates are
algebraic (`frameStateActOf_algebraic`).

At a placement of the codes on a palette (words and isometric charts, with the identities, units, COPY products and
crossings as members), the frame chart is the frame cable of the codes and the statements for `frameStateAct` are
instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct
open scoped Kronecker

section Frame

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
  (frameWord : Word (Letter Rp)) (frameChart : Matrix (Fin (len frameWord) → Fin qP ⊕ Fin qP) T ℂ)
  (ι : Matrix T (Fin k) ℂ)

/-- **`act_smul`**: nonzero multiples of actual elements are actual. -/
theorem frameStateActOf_smul (c : ℂ) (z : Fin k → ℂ) (hc : c ≠ 0)
    (hz : frameStateActOf frameWord frameChart ι z) : frameStateActOf frameWord frameChart ι (c • z) := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨c • w, ?_, by rw [Matrix.mulVec_smul]⟩
  have h := ResiduePalette.scaledMem_smul hw hc
  convert h using 1
  ext t u
  rfl

/-- **`act_unit`**: the compressed frame unit is actual when the frame unit is a member
(Theorem 13.16 and Lemma 13.19)Theorem -/
theorem frameStateActOf_unit (frameUnit : T → ℂ)
    (unitF : (Matrix.of fun t (_ : Unit) => frameUnit t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores frameWord) (currents (.empty : Word (Letter Rp)))
      (currents frameWord) (emptyChart qP) frameChart) :
    frameStateActOf frameWord frameChart ι (ιᴴ *ᵥ frameUnit) :=
  ⟨frameUnit, ResiduePalette.scaledMem_of_mem unitF, rfl⟩

/-- **`act_prod`**: the compressed product of two actual elements is actual Theorem 13.16 and
Lemma 13.19, when the frame product is a
member and the regular projection is central for it: the frame product of the tensor of the two states. -/
theorem frameStateActOf_prod (iso : frameChartᴴ * frameChart = 1) (frameMul : Matrix T (T × T) ℂ)
    (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores frameWord) (shores frameWord)) (shores frameWord)
      (Fin.append (currents frameWord) (currents frameWord)) (currents frameWord)
      (orderedProductChart frameChart frameChart) frameChart)
    (hι : ιᴴ * ι = 1) (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul)
    (regR : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul)
    (z z' : Fin k → ℂ) (hz : frameStateActOf frameWord frameChart ι z)
    (hz' : frameStateActOf frameWord frameChart ι z') :
    vecProd (ιᴴ * frameMul * (ι ⊗ₖ ι)) z z' = 0 ∨
      frameStateActOf frameWord frameChart ι (vecProd (ιᴴ * frameMul * (ι ⊗ₖ ι)) z z') := by
  right
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', rfl⟩ := hz'
  refine ⟨frameMul *ᵥ fun tt => w tt.1 * w' tt.2, ?_, vecProd_compress hι regL regR w w'⟩
  have hser := ResiduePalette.scaledMem_series
    (orderedProductChart_isometry _ _ iso iso) (ResiduePalette.scaledMem_parallel hw hw')
    (ResiduePalette.scaledMem_of_mem mulF)
  have r := ResiduePalette.scaledMem_recastCuts (u' := shores (.empty : Word (Letter Rp)))
    (v' := shores frameWord) (p' := currents (.empty : Word (Letter Rp)))
    (q' := currents frameWord) (A' := emptyChart qP) (B' := frameChart) hser (rfl : 0 = 0 + 0) rfl
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl (Equiv.punitProd Unit).symm (Equiv.refl _)
    (by
      ext z u
      change (1 : ℂ) * 1 = 1
      rw [one_mul])
    (by
      ext z u
      rfl)
  refine (congrArg (· ∈ _) ?_).mp r
  ext t u
  rfl

/-- **`act_finite`**: the actual elements lie on finitely many rays, when the boundary gadgets of the palette
between the empty word and the frame word have finitely many rays (Lemma 15.8). -/
theorem frameStateActOf_finite (iso : frameChartᴴ * frameChart = 1)
    (hfin : (ResidueBoundaryGadget.rays Rp (operatorContour (shores (.empty : Word (Letter Rp)))
      (shores frameWord))).Finite) :
    (projectiveRay ℂ '' {z : Fin k → ℂ | frameStateActOf frameWord frameChart ι z}).Finite := by
  have bankFin := Fine.bank_rays_finite (p := currents (.empty : Word (Letter Rp)))
    (p' := currents frameWord) Fine.emptyChart_iso iso hfin
  have memFin : (projectiveRay ℂ '' {M : Matrix T Unit ℂ | M ∈ Rp.ScaledMem
      (shores (.empty : Word (Letter Rp))) (shores frameWord)
      (currents (.empty : Word (Letter Rp))) (currents frameWord) (emptyChart qP) frameChart}).Finite := by
    refine bankFin.subset ?_
    rintro _ ⟨M, ⟨c, hc, hM⟩, rfl⟩
    exact ⟨c • M, hM, projectiveRay_smul_nonzero ℂ c hc M⟩
  let comp : Matrix T Unit ℂ →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun M => ιᴴ *ᵥ fun t => M t ()
      map_add' := fun M N => by
        rw [← Matrix.mulVec_add]
        rfl
      map_smul' := fun c M => by
        rw [RingHom.id_apply, ← Matrix.mulVec_smul]
        rfl }
  refine (finite_projectiveRay_image ℂ comp _ memFin).subset ?_
  rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, hw, rfl⟩, rfl⟩

/-- **`act_algebraic`**: every actual element is a nonzero multiple of one with algebraic entries, when the chart and
the coordinates `ι` have algebraic entries. -/
theorem frameStateActOf_algebraic (iso : frameChartᴴ * frameChart = 1)
    (algChart : ∀ z x, IsAlgebraic ℚ (frameChart z x)) (algι : ∀ t r, IsAlgebraic ℚ (ι t r)) (z : Fin k → ℂ)
    (hz : frameStateActOf frameWord frameChart ι z) : ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i) := by
  obtain ⟨w, ⟨c, hc, hw⟩, rfl⟩ := hz
  obtain ⟨c', hc', alg⟩ := bank_algebraic Fine.emptyChart_iso iso (fun _ _ => isAlgebraic_one) algChart hw
  have algw : ∀ t, IsAlgebraic ℚ (c' * c * w t) := fun t => by
    have h := alg t ()
    change IsAlgebraic ℚ (c' * (c * w t)) at h
    rwa [← mul_assoc] at h
  refine ⟨c' * c, mul_ne_zero hc' hc, fun r => ?_⟩
  have e : c' * c * (ιᴴ *ᵥ w) r = (ιᴴ *ᵥ fun t => c' * c * w t) r := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact SymPlGH.AlgEntries.mulVec (SymPlGH.AlgEntries.conjTranspose algι) algw r

end Frame

section Codes

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (codeWord : σ → Word (Letter Rp))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin qP ⊕ Fin qP) (F.X s) ℂ)

/-- The charts of the frame cable have algebraic entries when the charts of the slots have. -/
theorem frameCableChart_algebraic : ∀ {N : ℕ} {C : Fin (N + 1) → Type} (W : Fin (N + 1) → Word (Letter Rp))
    (χ : ∀ i, Matrix (Fin (len (W i)) → Fin qP ⊕ Fin qP) (C i) ℂ), (∀ i z x, IsAlgebraic ℚ (χ i z x)) →
    ∀ z x, IsAlgebraic ℚ (frameCableChart W χ z x)
  | 0, _, _, _, h => fun z _ => h 0 z _
  | _ + 1, _, W, χ, h => fun z x =>
    SymPlGH.AlgEntries.submatrix (SymPlGH.AlgEntries.kronecker (h 0)
      (frameCableChart_algebraic (fun i => W i.succ) (fun i => χ i.succ) (fun i => h i.succ))) _ _ z x

/-- **`act_smul`**: nonzero multiples of actual elements are actual. -/
theorem frameStateAct_smul (c : ℂ) (z : Fin k → ℂ) (hc : c ≠ 0) (hz : frameStateAct sort R codeWord codeChart z) :
    frameStateAct sort R codeWord codeChart (c • z) :=
  frameStateActOf_smul (frameCableWord fun i => codeWord (sort i))
    (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) R.ι c z hc hz

/-- **`act_unit`**: the compressed frame unit is actual (Theorem 13.16 and Lemma 13.19)Theorem -/
theorem frameStateAct_unit
    (unit : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp))) (shores (codeWord s))
      (currents (.empty : Word (Letter Rp))) (currents (codeWord s)) (emptyChart qP) (codeChart s)) :
    frameStateAct sort R codeWord codeChart (R.ιᴴ *ᵥ F.frameUnit sort) :=
  frameStateActOf_unit (frameCableWord fun i => codeWord (sort i))
    (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) R.ι (F.frameUnit sort)
    (palette_frameUnit (W := fun i => codeWord (sort i)) (χ := fun i => codeChart (sort i)) (fun i => unit (sort i)))

/-- **`act_prod`**: the compressed product of two actual elements is actual Theorem 13.16 and
Lemma 13.19: the frame product of the
tensor of the two states. -/
theorem frameStateAct_prod (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (shores (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (currents (codeWord s))
      (orderedProductChart (codeChart s) (codeChart s)) (codeChart s))
    (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    (z z' : Fin k → ℂ) (hz : frameStateAct sort R codeWord codeChart z)
    (hz' : frameStateAct sort R codeWord codeChart z') :
    compProd (R := R) z z' = 0 ∨ frameStateAct sort R codeWord codeChart (compProd (R := R) z z') := by
  have e : compProd (R := R) z z' = vecProd (R.ιᴴ * F.frameMul sort * (R.ι ⊗ₖ R.ι)) z z' := by
    rw [← compMulOf_eq]
    rfl
  rw [e]
  exact frameStateActOf_prod (frameCableWord fun i => codeWord (sort i))
    (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) R.ι
    (frameCableChart_isometry (fun i => codeWord (sort i)) (fun i => codeChart (sort i)) fun i => iso (sort i))
    (F.frameMul sort) (palette_frameMul F codeWord codeChart iso wire mul cross sort) R.iso
    R.frameMul_regular_left R.frameMul_regular_right z z' hz hz'

/-- **`act_finite`**: the actual elements lie on finitely many rays, when the boundary gadgets of the palette
between the empty word and the frame cable have finitely many rays (Lemma 15.8). -/
theorem frameStateAct_finite (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (hfin : (ResidueBoundaryGadget.rays Rp (operatorContour (shores (.empty : Word (Letter Rp)))
      (shores (frameCableWord fun i => codeWord (sort i))))).Finite) :
    (projectiveRay ℂ '' {z : Fin k → ℂ | frameStateAct sort R codeWord codeChart z}).Finite :=
  frameStateActOf_finite (frameCableWord fun i => codeWord (sort i))
    (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) R.ι
    (frameCableChart_isometry (fun i => codeWord (sort i)) (fun i => codeChart (sort i)) fun i => iso (sort i)) hfin

/-- **`act_algebraic`**: every actual element is a nonzero multiple of one with algebraic entries, when the charts of
the codes and the coordinates `ι` have algebraic entries. -/
theorem frameStateAct_algebraic (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (algChart : ∀ s z x, IsAlgebraic ℚ (codeChart s z x)) (algι : ∀ t r, IsAlgebraic ℚ (R.ι t r)) (z : Fin k → ℂ)
    (hz : frameStateAct sort R codeWord codeChart z) : ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i) :=
  frameStateActOf_algebraic (frameCableWord fun i => codeWord (sort i))
    (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))) R.ι
    (frameCableChart_isometry (fun i => codeWord (sort i)) (fun i => codeChart (sort i)) fun i => iso (sort i))
    (frameCableChart_algebraic (fun i => codeWord (sort i)) (fun i => codeChart (sort i)) fun i => algChart (sort i))
    algι z hz

end Codes

end SymPlGH.Evaluation.Odd.Record
