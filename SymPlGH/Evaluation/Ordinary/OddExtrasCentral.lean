module

public import SymPlGH.Evaluation.Ordinary.ClassOddExtras
public import SymPlGH.Evaluation.Ordinary.CentralUnbend

/-!
# Grade-zero words pass the odd extras of an ordinary sheet

Lemmas 17.7 and 17.16 (every word of total grade zero passes `T^* vec(Q_g)` literally; the central functor
from the zero-grade part). On the first opening of an ordinary sheet, with the abelian law of the
code atoms given by their fusion input, the total-grade-zero projector `E = gradeM W 0` of every
word `W` of strands passes the odd extras centrally:

    c_(W, Y) (E ⊗ g) = (g ⊗ 1) c_(W, X) (E ⊗ 1)

* for the normalised odd field state of every live odd residue (`fieldState_centralPasses`);
* for the left action tilde on `Xᵛ` (`leftActDualTilde_centralPasses`), by unbending the bent
  left star to the left (`leftActDualTilde_unbend`).

The inputs are the blocks of the passages in the code (`fieldPassage_kraus_mem_code`,
`leftBentT_blocks`), the COPY naturality of the crossing (`lift_copy_cable`), the fusion law of the
atoms (`fusionRange_of_input`) and the flat diagonal of the atoms.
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

local notation "Ast" => (Word.letter () : Word Unit)

/-- Reading a bent state through its unbending map in coordinates. -/
theorem unbend_apply {Y Z X : Type} [Fintype Z] [Fintype X] [DecidableEq X]
    (κ : Matrix Y (Z × X) ℂ) (σ : Z → ℂ) (y : Y) (x₀ : X) :
    (κ * (((Matrix.of fun z (_ : Unit) => σ z) ⊗ₖ (1 : Matrix X X ℂ)) *
      (ofEquiv (Equiv.uniqueProd X Unit))ᴴ)) y x₀ = ∑ z, κ y (z, x₀) * σ z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single x₀]
  · congr 1
    simp [Matrix.mul_apply, ofEquiv_adj, ofEquiv_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
  · intro x _ hx
    have : ((((Matrix.of fun z (_ : Unit) => σ z) ⊗ₖ (1 : Matrix X X ℂ)) *
        (ofEquiv (Equiv.uniqueProd X Unit))ᴴ) (z, x) x₀) = 0 := by
      simp [Matrix.mul_apply, ofEquiv_adj, ofEquiv_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, hx]
    rw [this, mul_zero]
  · simp

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The crossing of the first opening of an ordinary sheet is natural for COPY.** -/
theorem lift_copy_cable (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    (Z : Word Unit) :
    CopyCable (wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z) := by
  apply copyCable_of_naturalLeft
  have hm : (copyMatrix (Fin L.order))ᴴ ∈ (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan pair (.letter ()) :=
    (codeAlphabet _ _).adjoint_mem (structural_mem _ _
      ((structuralAlphabet (triangleDataOfLift L hdiag)).gen_mem StructuralGen.copy))
  exact (naturalLeft_iff _ _ _ Z).mpr ((liftTypedFamily L hdiag scale frt).passage.natural_left hm Z)

/-- The crossing of the first opening of an ordinary sheet is natural in the second variable for
every generated map, over every word. -/
theorem lift_natural_right (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    (W : Word Unit) {Y Z : Word Unit}
    {g : Mat (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))).dim
      Y Z}
    (hg : g ∈ (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan Y Z) :
    NaturalRight (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))))
      (codeCross (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))) W g :=
  (naturalRight_iff _ _ W g).mpr ((liftTypedFamily L hdiag scale frt).passage.natural_right W hg)

/-- The atoms of the first opening have nonzero diagonal (flat input). -/
theorem liftAtom_diag (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput)
    (a : (codeAtomsOf (liftCodeModel L frt)).A) (x : Fin L.order) :
    (codeAtomsOf (liftCodeModel L frt)).P a x x ≠ 0 := by
  rw [h.diag a x]
  exact one_div_ne_zero (CodeAtoms.s_ne_zero _ h)

/-- **Every word passes a state of grade zero centrally** when the passage of the state by the
strand has its blocks in the code: the total-grade-zero projector of `W` passes it. -/
theorem state_centralPasses_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput) {Z : Word Unit}
    {t : cI (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z → ℂ}
    (hW : ∀ z, cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z) t z ∈ (codeAtomsOf (liftCodeModel L frt)).code)
    (W : Word Unit) :
    letI := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
    ∀ (z : cI (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z)
      (w' w : cI (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) W),
      ∑ v, ∑ x, crossing (codeAlphabet (triangleDataOfLift L hdiag)
          (codePK (codeAtomsOf (liftCodeModel L frt))))
          (codeCross (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))) W Z
          (z, w') (v, x) *
          gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
            (codeAtomsOf (liftCodeModel L frt)) W 0 v w * t x =
        t z * gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
          (codeAtomsOf (liftCodeModel L frt)) W 0 w' w := by
  let _ := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  exact (shifts_gradeM Z t (lift_copy_cable L hdiag scale frt Z)
    (fusionRange_of_input _ h) (liftAtom_diag L frt h) hW W).passes rfl
    (wordCable_laws _ _ Z) hW

/-- **hZ for the odd field state** (for Lemma 17.7): the total-grade-zero projector of every word
passes the normalised odd field state of every live odd residue. -/
theorem fieldState_centralPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput) {r : ℕ}
    (hr : Odd r) (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0) (W : Word Unit) :
    letI := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
    CentralPasses (D := triangleDataOfLift L hdiag) (PK := codePK (codeAtomsOf (liftCodeModel L frt)))
      W (gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (codeAtomsOf (liftCodeModel L frt)) W 0) (X := .empty) (Y := pair)
      (pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) (fieldT L r)) := by
  let _ := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
  have blocks : ∀ y, cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) pair) (fieldT L r) y ∈
      (codeAtomsOf (liftCodeModel L frt)).code := fun y =>
    fieldPassage_kraus_mem_code L hdiag scale frt (liftCodeModel L frt) hr hrh hW y
  exact centralPasses_state (state_centralPasses_lift L hdiag scale frt h blocks W)

/-- **The passage blocks of the normalised bent left star lie in the code** (Lemma 17.7 for five
strands). -/
theorem leftBentT_blocks (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) (a : Index (fun _ : Unit => L.order) Z5) :
    cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (leftBentT L hdiag r c) a ∈
      (codeAtomsOf (liftCodeModel L frt)).code := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix ((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) Unit ℂ :=
    Matrix.of fun z _ => leftBentT L hdiag r c z
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) Z5 tv L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) (leftBentT_placed L hdiag scale hr hrh hc hW)
    (wordStateWDiagram (triangleDataOfLift L hdiag) Z5 tv)
  have hcab : (wordCableS (triangleDataOfLift L hdiag) Z5 tv Z5 :
      Matrix (Index (fun _ : Unit => L.order) Z5 × Fin L.order)
        (Fin L.order × Index (fun _ : Unit => L.order) Z5) ℂ) =
      wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5 :=
    wordCableS_eq _ _ _ _ Z5
  have F := F0.congr (by rw [read_wordStateWDiagram, hcab]; rfl :
    rectOf L.order ((wordStateAlphabet (triangleDataOfLift L hdiag) Z5 tv).read'
        (wordStateWDiagram (triangleDataOfLift L hdiag) Z5 tv)) =
      rectOf L.order (X := .letter ()) (Y := .tensor Z5 (.letter ()))
        (Matrix.of (cableW (wordCable (triangleDataOfLift L hdiag)
          (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (leftBentT L hdiag r c))))
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have laws := wordCable_laws (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5
  have member : cableChannel (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (leftBentT L hdiag r c) ∈
      PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ) :=
    z5Channel_mem (n := L.order) (Lib := classLibrary L) hstar
      (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
      (t := leftBentT L hdiag r c) laws (leftBentT_norm L hdiag hc hW)
      (leftBentT_sum_ne_zero L hdiag hc hW) F fin4
  exact cableKraus_mem_code L (liftCodeModel L frt) (Y := Index (fun _ : Unit => L.order) Z5)
    (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
    (t := leftBentT L hdiag r c) laws (leftBentT_norm L hdiag hc hW) member a

/-- The unbending map of the left action on `Xᵛ`: `ρ (1 ⊗ cap) α`, scaled. -/
def leftUnbendMap (r : ℕ) (c : ℂ) :
    Matrix (Fin L.order × Fin L.order)
      (((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) ×
        (Fin L.order × (Fin L.order × Fin L.order))) ℂ :=
  splitScaleT L r c • (ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit) *
    (((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
        capLeft (n := L.order)) *
      ofEquiv (Equiv.prodAssoc (Fin L.order × Fin L.order) ((Fin L.order × Fin L.order) × Fin L.order)
        (Fin L.order × (Fin L.order × Fin L.order)))))

/-- The left unbending map lies in the span of the code alphabet of the lift. -/
theorem leftUnbendMap_mem (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r : ℕ) (c : ℂ) :
    leftUnbendMap L r c ∈ (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan (.tensor Z5 (.tensor Ast pair)) pair := by
  set F := codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
  have h3 := F.read_mem (.assoc pair (.tensor pair Ast) (.tensor Ast pair))
  have h4 := F.tensor_mem (F.one_mem pair)
    (structural_mem (triangleDataOfLift L hdiag) _ (capLeft_mem (triangleDataOfLift L hdiag)))
  have h5 := F.read_mem (.unitR pair)
  exact Submodule.smul_mem _ _ (F.comp_mem (F.comp_mem h3 h4) h5)

/-- Entrywise formula for the dual left-action tilde of the lifted vector through the unbending. -/
theorem leftActDualTilde_unbend_apply (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) (y : Fin L.order × Fin L.order)
    (x₀ : Fin L.order × (Fin L.order × Fin L.order)) :
    leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c) y x₀ =
      ∑ z, leftUnbendMap L r c y (z, x₀) * leftBentT L hdiag r c z := by
  rw [leftActDualTilde_unbend, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unbend_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [leftUnbendMap, leftBentT, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  have hs := splitScaleT_ne_zero L hc hW
  generalize splitScaleT L r c = s at hs ⊢
  generalize leftBent (triangleDataOfLift L hdiag) (liftPhi L r c) z = b
  field_simp

/-- **hZ for the left action tilde on `Xᵛ`**: the total-grade-zero projector of every word passes
it centrally. -/
theorem leftActDualTilde_centralPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput) {r : ℕ}
    (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0)
    (W : Word Unit) :
    letI := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
    CentralPasses (D := triangleDataOfLift L hdiag) (PK := codePK (codeAtomsOf (liftCodeModel L frt)))
      W (gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (codeAtomsOf (liftCodeModel L frt)) W 0) (X := .tensor Ast pair) (Y := pair)
      (leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c)) := by
  let _ := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
  exact centralPasses_unbend
    (state_centralPasses_lift L hdiag scale frt h
      (leftBentT_blocks L hdiag scale frt hr hrh hc hW) W)
    (lift_natural_right L hdiag scale frt W (leftUnbendMap_mem L hdiag frt r c))
    (leftActDualTilde_unbend_apply L hdiag hc hW)

end SymPlGH.Evaluation.Ordinary
