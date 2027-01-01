module

public import SymPlGH.Problem.Native.NativeAtomProbeChart
public import SymPlGH.Problem.Native.NativeCodePairInclusions
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# The common atom projector and code unit
-/

@[expose] public section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

/-- The common code projection is the actual identity of the
one-code word in the ordered support chart. -/
theorem exists_nativeCodePairProjector (C : NativeUniformCodeModel R side colour embed)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) (anchor : Fin C.split.blockCount) :
    let J := codePairInclusion (C.physicalCodeAtomProbeChart anchor) 1
    Nonempty (SupportedNeutralOperator (R := R) (side := side) embed J J
      (1 : CodeWordMatrix (Fin C.split.blockCount) 1 1)) := by
  obtain ⟨G, s, live, read⟩ := C.exists_nativeCodeAtomProbeIdentity complete anchor
  have word : MarkedRectangularOperator.neutralChannelWord side = fun _ => side := by
    funext i
    fin_cases i <;> rfl
  let placed : UniformNeutralMarkedOperator R side 2 2 :=
    G.castWordsAndCurrents word word rfl rfl
  refine ⟨⟨placed, embed s, fun zero => live (embed.injective (zero.trans (map_zero embed).symm)), ?_⟩⟩
  let J := C.physicalCodeAtomProbeChart anchor
  let label := Equiv.funUnique (Fin 1) (Fin C.split.blockCount)
  let row := Equiv.refl (Fin 2 → Fin l ⊕ Fin r)
  have chart : codePairInclusion J 1 = J.submatrix row label := codePairInclusion_one J
  change placed.table.map embed = embed s • (codePairInclusion J 1 *
    (1 : CodeWordMatrix (Fin C.split.blockCount) 1 1) * (codePairInclusion J 1)ᴴ)
  dsimp only [placed]
  rw [MarkedRectangularOperator.table_castWordsAndCurrents, Matrix.mul_one, chart,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  exact read

theorem sum_physicalCodeAtomProbeChart (C : NativeUniformCodeModel R side colour embed)
    (anchor : Fin C.split.blockCount) (x : Fin 2 → Fin l ⊕ Fin r) :
    (∑ a, C.physicalCodeAtomProbeChart anchor x a) =
      (C.codeAtomLength anchor)⁻¹ *
        (physicalPinChart (physicalChannelNumbering colour) *ᵥ entries (1 : Matrix I I ℂ)) x := by
  let K := physicalPinChart (physicalChannelNumbering colour)
  let α := C.codeAtomLength anchor
  have sumAtoms (p : I × I) : (∑ a, C.codeAtomProbeChart anchor p a) =
      α⁻¹ * entries (1 : Matrix I I ℂ) p := by
    change (∑ a, α⁻¹ * C.split.codeAtom a p.1 p.2) = _
    rw [← Finset.mul_sum]
    exact congrArg (α⁻¹ * ·) (by rw [← Matrix.sum_apply, C.split.codeAtom_sum]; rfl)
  change (∑ a, (K * C.codeAtomProbeChart anchor) x a) = _
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sumAtoms]
  change (∑ p, K x p * (α⁻¹ * entries (1 : Matrix I I ℂ) p)) =
    α⁻¹ * ∑ p, K x p * entries (1 : Matrix I I ℂ) p
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The actual two-port host cup places the normalized code unit
through the resolution of the identity by the common atoms. -/
noncomputable def codePairUnitOfHostCup (C : NativeUniformCodeModel R side colour embed)
    (anchor : Fin C.split.blockCount)
    (S : CodeDiagramSeed (Fin C.split.blockCount)) (unitRead : CodeDiagramWord.UnitRead S)
    (G : UniformNeutralMarkedOperator R side 0 2) (t : ℂ) (tLive : t ≠ 0)
    (cupRead : ∀ x y, embed (G.table x y) =
      t * (physicalPinChart (physicalChannelNumbering colour) *ᵥ entries (1 : Matrix I I ℂ)) x) :
    SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 0)
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 1) S.unit where
  placed := G
  scale := t * C.codeAtomLength anchor
  nonzero := mul_ne_zero tLive (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos anchor)).ne')
  read := by
    let J := C.physicalCodeAtomProbeChart anchor
    let α := C.codeAtomLength anchor
    have αLive : α ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos anchor)).ne'
    let : Unique (CodeWordIndex (Fin C.split.blockCount) 0) :=
      ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
    have allOnes (x : Fin 2 → Fin l ⊕ Fin r) (u : CodeWordIndex (Fin C.split.blockCount) 0) :
        (codePairInclusion J 1 * S.unit) x u = ∑ a, J x a := by
      rw [Matrix.mul_apply, codePairInclusion_one]
      simp only [Matrix.submatrix_apply, id_eq, unitRead, mul_one]
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun _ => rfl
    have emptyRow (x : Fin 0 → Fin l ⊕ Fin r) (u : CodeWordIndex (Fin C.split.blockCount) 0) :
        codePairInclusion J 0 x u = 1 := by simp [codePairInclusion]
    ext x y
    change embed (G.table x y) = (t * α) *
      (codePairInclusion J 1 * S.unit * (codePairInclusion J 0)ᴴ) x y
    rw [cupRead, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, emptyRow, star_one,
      mul_one, allOnes, sum_physicalCodeAtomProbeChart, mul_assoc t, ← mul_assoc α, mul_inv_cancel₀ αLive, one_mul]

end SymPlGH.TwoSorted.NativeUniformCodeModel
