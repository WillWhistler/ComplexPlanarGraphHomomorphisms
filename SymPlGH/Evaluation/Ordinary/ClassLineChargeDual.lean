module

public import SymPlGH.Evaluation.Ordinary.ClassChargeGroup

/-!
# Code charges of placed states of the pair, and of the dual odd lines

See Section 17. Every placed unit state of the even pair has a code
charge: the blocks of its passage permute the code atoms (`stateCharge_spec_of_placed`). The dual
odd line of residue `r` (the line read on `Xᵛ`) is the mirror of the odd line of the complementary
residue: its state is the conjugate of `lineT` with the two strands exchanged (`dualLineT`). It is
placed by the conjugate reflected line (`dualLineT_placed`), so it has a code charge
(`dualLineCharge`, `dualLineCharge_spec`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Every placed unit state of the pair has a code charge** (for Lemma 17.8): the blocks of its passage
permute the code atoms. -/
theorem stateCharge_spec_of_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    ∃ σ : (codeAtomsOf (liftCodeModel L frt)).A ≃ (codeAtomsOf (liftCodeModel L frt)).A,
      ∀ y b, stateBlock (triangleDataOfLift L hdiag) t y * (codeAtomsOf (liftCodeModel L frt)).P b =
        (codeAtomsOf (liftCodeModel L frt)).P (σ b) * stateBlock (triangleDataOfLift L hdiag) t y := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨F0⟩ := exists_placed_read_state (triangleDataOfLift L hdiag)
    (Matrix.of fun x _ => t x) L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) hT
    (stateWDiagram (triangleDataOfLift L hdiag) (Matrix.of fun x _ => t x))
  have F := F0.congr (by rw [read_stateWDiagram])
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have mR := returnPinch_mem (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    hstar ht F FK fin4
  have mC := coreturnPinch_mem (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    hstar ht F FK fin4
  have kR := returnPinch_kraus_mem_code L hdiag (liftCodeModel L frt) ht mR
  have kC := coreturnPinch_kraus_mem_code L hdiag (liftCodeModel L frt) ht mC
  refine exists_atom_perm (stateBlock_isometry _ ht) (stateBlock_unital _ ht) (fun y z => ?_)
    (fun y a z => kC (y, (a, z)))
  have e : (stateBlock (triangleDataOfLift L hdiag) t y)ᴴ *
      stateBlock (triangleDataOfLift L hdiag) t z =
      ∑ a, returnKraus (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) t
        (y, (a, z)) := by
    simp only [returnKraus]
    rw [← Matrix.mul_sum, ← Finset.sum_mul, (codeAtomsOf (liftCodeModel L frt)).total,
      Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => kR (y, (a, z))

/-- The dual odd line of `conj W(r)` (the line `jᵛ conj W(r)` on the reversed pair): the conjugate of
the odd line of `r` with the two strands exchanged. The dual line letter `(r, true)` of weight `W(r)`
is `dualLineT r₀ (h - r)`, since `W(h - r) = conj W(r)`. -/
def dualLineT (r₀ r : ℕ) : Fin L.order × Fin L.order → ℂ := fun p => star (lineT L r₀ r (p.2, p.1))

/-- The normalized dual odd line state is a unit vector. -/
theorem dualLineT_norm {r₀ r : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ p, star (dualLineT L r₀ r p) * dualLineT L r₀ r p = 1 := by
  rw [← lineT_norm L hW₀ hW]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => ?_)
  simp only [dualLineT, star_star, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  exact mul_comm _ _

/-- **The dual odd line is placed**: conjugate and reflect the placed odd line. -/
theorem dualLineT_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) {r₀ r : ℕ}
    (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => dualLineT L r₀ r x : Matrix (Fin L.order × Fin L.order) Unit ℂ))) := by
  have hg := oddLineState_mem L hdiag hr₀ hr hrh₀
  have hg' := (classLibrary L).reflect (classLibrary_star L scale hg)
  have hpos := lineNorm_pos L hW₀ hW
  have hs : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨unscale hs ((boundaryPlace (a := 0) (b := 2) _ hg').congr ?_)⟩
  ext y x
  have hrev : (TwoSorted.operatorContour x y ∘ Fin.rev) = ![y 1, y 0] := by
    funext i
    fin_cases i <;> rfl
  change star (star (L.core ((TwoSorted.operatorContour x y ∘ Fin.rev) 0)
      ((TwoSorted.operatorContour x y ∘ Fin.rev) 1)) *
      liftMoment L ((TwoSorted.operatorContour x y ∘ Fin.rev) 0) r *
      ∑ x', L.core ((TwoSorted.operatorContour x y ∘ Fin.rev) 1) x' * star (liftMoment L x' r₀)) =
    ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) * dualLineT L r₀ r (y 0, y 1)
  rw [hrev]
  simp only [dualLineT, lineT, lineG, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  simp only [fieldV, map_sum, map_mul]
  rfl

/-- **The code charge of the dual odd line.** -/
theorem dualLineCharge_spec (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∃ σ : (codeAtomsOf (liftCodeModel L frt)).A ≃ (codeAtomsOf (liftCodeModel L frt)).A,
      ∀ y b, stateBlock (triangleDataOfLift L hdiag) (dualLineT L r₀ r) y *
          (codeAtomsOf (liftCodeModel L frt)).P b =
        (codeAtomsOf (liftCodeModel L frt)).P (σ b) *
          stateBlock (triangleDataOfLift L hdiag) (dualLineT L r₀ r) y :=
  stateCharge_spec_of_placed L hdiag scale frt (dualLineT_norm L hW₀ hW)
    (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)

/-- The code charge of the dual odd line. -/
def dualLineCharge (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Equiv.Perm (codeAtomsOf (liftCodeModel L frt)).A :=
  Classical.choose (dualLineCharge_spec L hdiag scale frt hr₀ hr hrh₀ hW₀ hW)

end SymPlGH.Evaluation.Ordinary
