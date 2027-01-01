module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceVac

/-!
# The four source relations of the edge of an odd strand

There is an actual map `Φ : N → N` with `U λ (I ⊗ U^*) = ρ (I ⊗ Φ) c`; the same argument for `U^*` uses
`conj(S)` and `M`, and with `c^(-1)` as passage and the two actions interchanged there are actual maps `Ψ : N → N`
with `U ρ (U^* ⊗ I) = λ (Ψ ⊗ I) c^(-1)`, and likewise for `U^*` (Lemma 17.20). On both odd strands `X` and `X̄` the
edge `U` conjugates the right action of the strand after the crossing into
the left action of a map `Ψ` of the strand, and the left action after the inverse crossing into the right action of a
map `Φ`, on the range of a map `Q` of the strand satisfying the block condition of the four-cycle; on the vacuum the
block conditions hold (`StateXSourceVac`).

* `sourceRightO_palette`: the source relation of the right action on `X` (`sourceRight_palette`) and on `X̄`, the
  diagonal taken by the plane construction with the cup `A → X̄ X` (`planeRightFDiag`).
* `sourceLeftU_palette`: the source relation of the left action on `X` and on `X̄`, `U λ (1 ⊗ U*) C*` diagonal when
  `p_xy M_yx* Q = M_yx* Q` (`sourceLeftU_offDiag`), the diagonal taken by the mirrored plane construction
  (`planeLeftTDiag` on `X`, `planeLeftDiag` on `X̄`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "αX" o => (Word.letter (some (CompiledLetter.odd o) : PLetter L.period))

/-! ## Host forms -/

/-- The source conjugate of the left action with the edge on the left, in host coordinates. -/
theorem sourceLeftU_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (V : Matrix (Fin n) (Fin n) ℂ) (C0 : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ)
    (S₁ : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℂ)
    (S₂ : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hS₁ : S₁ = 1) (hS₂ : S₂ = 1) (hT₀ : T₀ = 1) (hT₁ : T₁ = 1) (hT₂ : T₂ = 1) (hT₃ : T₃ = 1) :
    (J * V * Jᴴ) * (J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * V * Jᴴ)ᴴ) * (S₁ * C0 * S₂)ᴴ *
        ((T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      J * (V * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Vᴴ) *
        ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C0 * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J))ᴴ) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have e : ∀ V' : Matrix (Fin n) (Fin n) ℂ, (J * V' * Jᴴ)ᴴ = J * V'ᴴ * Jᴴ := fun V' => by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h := sourceLeft_host J hJ Vᴴ C0 S₁ S₂ T₀ T₁ T₂ T₃ hS₁ hS₂ hT₀ hT₁ hT₂ hT₃
  rw [e, conjTranspose_conjTranspose] at h
  rw [e]
  exact h

/-- The host form of the source relation of the left action with the edge on the left: the diagonal source conjugate
on the range of `Q` is the right action of its diagonal. -/
theorem sourceLeftU_palette_host {n : ℕ} (D : TriangleData n) (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hS : S = 1)
    (hblock : ∀ y x, fourBlock D x y * (oddPassBlock C y x)ᴴ * Q = (oddPassBlock C y x)ᴴ * Q) :
    J * (sourceMat D * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (sourceMat D)ᴴ) * Cᴴ) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (S ⊗ₖ Q) =
      ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
          (S ⊗ₖ Matrix.of (fun y b => (sourceMat D * (classCopy (n := n))ᴴ *
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (sourceMat D)ᴴ) * Cᴴ) y (y, b))) * (S ⊗ₖ Q) := by
  subst hS
  set Gc := sourceMat D * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (sourceMat D)ᴴ) * Cᴴ with hGc
  have hoff : ∀ l y b, l ≠ y → (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) l (y, b) = 0 :=
    fun l y b h => sourceLeftU_offDiag D C Q hblock l y b h
  have heq := eq_rightAct_of_offDiag (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) hoff
  have hΘ : Matrix.of (fun y b => (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) y (y, b)) =
      Matrix.of (fun y b => Gc y (y, b)) * Q := by
    ext y b
    rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun z _ => by
        rw [kroneckerMap_apply, Matrix.one_apply_ne hx, zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ y) h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.of_apply]
  rw [hΘ] at heq
  have k1 : (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q) * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have k2 : ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ =
      J * (classCopy (n := n))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc]
  have k3 : (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Matrix.of (fun y b => Gc y (y, b))) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Matrix.of (fun y b => Gc y (y, b)) * Q)) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [k2]
  calc J * Gc * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q)
      = J * (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [Matrix.mul_assoc (J * Gc), k1]
        simp only [Matrix.mul_assoc]
    _ = J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Matrix.of (fun y b => Gc y (y, b)) * Q)) *
          (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [heq]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), k3]

/-! ## The cup `A → X̄ X` and the plane constructions it gives -/

/-- **The cup of the dual odd strand with the strand input** as a generator between right-nested words. -/
def cupGenF :
    (statePalette P words).Gen (.tensor αA .empty)
      (.tensor (.letter (some (CompiledLetter.odd false)))
        (.tensor (.letter (some (CompiledLetter.odd true))) .empty)) :=
  statePaletteGen P words (PalGen.role (.cup false) trivial)

/-- The cup generator of orientation `false` through the odd charts. -/
theorem cupGenF_val :
    (cupGenF P words).1 =
      (oddChartOf P false ⊗ₖ (oddChartOf P true ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit) *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
  change expandGen P words (PalGen.role (.cup false) trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_cup P words false trivial]
  rfl

/-- **The cup of the dual odd strand with the strand input**, `A → X̄ X`: `e_C ↦ j̄ e_C ⊗ j e_C`. -/
def cupFDiag :
    Diagram (statePalette P words).Gen αA
      (.tensor (.letter (some (CompiledLetter.odd false))) (.letter (some (CompiledLetter.odd true)))) :=
  .comp (.adjoint (.unitR αA)) (.comp (.gen (cupGenF P words)) (.tensor (.id _) (.unitR _)))

/-- The state expansion of the cup diagram of orientation `false`. -/
theorem stateExp_cupFDiag :
    stateExp P words ((statePalette P words).read' (cupFDiag P words)) =
      (oddChartOf P false ⊗ₖ oddChartOf P true) * classCopy (n := L.order) := by
  simp only [cupFDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_read'_unitR, stateRange_tensor, stateRange_even, stateRange_odd, stateRange_empty]
  rw [cupGenF_val]
  exact cup_reshape (oddChartOf P false) (oddChartOf P true) _ _ _ _ _ _ (by spread_one) (by spread_one)
    (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- **The plane construction of the diagonal of a map `A ⊗ X̄ → X̄`**: the cup `A → X̄ X` beside the strand, the map on
the strand and the first leg, the adjoint cup. -/
def planeRightFDiag
    (F : Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd false))))
      (.letter (some (CompiledLetter.odd false)))) :
    Diagram (statePalette P words).Gen αA αA :=
  .comp (.adjoint (.unitR αA))
    (.comp (.tensor (.id αA) (.comp (.gen (unitAGen P words)) (cupFDiag P words)))
      (.comp (.adjoint (.assoc αA _ _)) (.comp (.tensor F (.id _)) (.adjoint (cupFDiag P words)))))

set_option maxHeartbeats 420000 in
/-- A plane diagram reading a class map on the right, for orientation `false`, expands to the odd
    chart conjugate of the class map. -/
theorem stateExp_planeRightFDiag
    (F : Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd false))))
      (.letter (some (CompiledLetter.odd false))))
    (Fc : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ)
    (hF : stateExp P words ((statePalette P words).read' F) =
      oddChartOf P false * Fc * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (oddChartOf P false)ᴴ)) :
    stateExp P words ((statePalette P words).read' (planeRightFDiag P words F)) =
      Matrix.of fun c b => Fc c (b, c) := by
  simp only [planeRightFDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_read'_unitR, stateExp_read'_assoc, stateRange_even, stateRange_odd,
    stateRange_empty, unitAGen_val, stateExp_cupFDiag, hF]
  exact plane_host (oddChartOf P false) (oddChartOf P true) (oddChartOf_iso P false) (oddChartOf_iso P true) Fc
    _ _ _ _ _ _ (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one')

/-- **The plane construction of the diagonal of a map `X ⊗ A → X`**: the cup `A → X̄ X` beside the strand, the map on
the second leg and the strand, the adjoint cup. -/
def planeLeftTDiag
    (G : Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd true))) αA)
      (.letter (some (CompiledLetter.odd true)))) :
    Diagram (statePalette P words).Gen αA αA :=
  .comp (.adjoint (.unitL αA))
    (.comp (.tensor (.comp (.gen (unitAGen P words)) (cupFDiag P words)) (.id αA))
      (.comp (.assoc _ _ αA) (.comp (.tensor (.id _) G) (.adjoint (cupFDiag P words)))))

set_option maxHeartbeats 400000 in
/-- A plane diagram reading a class map on the left, for orientation `true`, expands to the odd
    chart conjugate of the class map. -/
theorem stateExp_planeLeftTDiag
    (G : Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd true))) αA)
      (.letter (some (CompiledLetter.odd true))))
    (Gc : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ)
    (hG : stateExp P words ((statePalette P words).read' G) =
      oddChartOf P true * Gc * ((oddChartOf P true)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) :
    stateExp P words ((statePalette P words).read' (planeLeftTDiag P words G)) =
      Matrix.of fun y b => Gc y (y, b) := by
  simp only [planeLeftTDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_read'_unitL, stateExp_read'_assoc, stateRange_even, stateRange_odd,
    stateRange_empty, unitAGen_val, stateExp_cupFDiag, hG]
  exact planeLeft_host (oddChartOf P false) (oddChartOf P true) (oddChartOf_iso P false) (oddChartOf_iso P true) Gc
    _ _ _ _ _ _ (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one')

/-! ## The source relation of the right action on both odd strands -/

/-- **The source conjugate of the right action of an odd strand after the crossing**: the read projection, the
crossing of the strand past the odd strand, the adjoint edge, the right action through the split, the edge. -/
def sourceRightODiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.tensor (.id αA) (projDiagX P words o))
    (.comp (.gen (crossGenAX P words o))
      (.comp (.tensor (.adjoint (edgeDiagS P words o)) (.id αA))
        (.comp (.adjoint (splitDiagS P words o)) (edgeDiagS P words o))))

/-- The source conjugate of the right action in class coordinates: `U ρ (U* ⊗ 1) c̃`. -/
def sourceRightOClass (o : Bool) : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  sourceMat P.tri * (classCopy (n := L.order))ᴴ * ((sourceMat P.tri)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
    crossClassX P words o

set_option maxHeartbeats 400000 in
/-- The state expansion of the right source diagram of orientation `o`. -/
theorem stateExp_sourceRightODiag (o : Bool) :
    stateExp P words ((statePalette P words).read' (sourceRightODiag P words o)) =
      oddChartOf P o * sourceRightOClass P words o *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (oddChartOf P o)ᴴ) := by
  simp only [sourceRightODiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_edgeDiagS, stateExp_splitDiagS, projDiagX, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact sourceRight_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri) (crossGenAX P words o).1
    _ _ _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- **The source conjugate of the right action of an odd strand after the crossing**, as a map of the palette. -/
def sourceRightOH (o : Bool) :
    (statePalette P words).homSpan (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read' (sourceRightODiag P words o), (statePalette P words).read_mem _⟩

/-- The plane construction of the diagonal of a map `A ⊗ X_o → X_o`. -/
def planeRightO : (o : Bool) →
    Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o))) → Diagram (statePalette P words).Gen αA αA
  | true => planeRightDiag P words
  | false => planeRightFDiag P words

/-- A plane diagram reading a class map on the right expands to the odd chart conjugate of the
    class map, for either orientation. -/
theorem stateExp_planeRightO (o : Bool)
    (F : Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o))))
    (Fc : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ)
    (hF : stateExp P words ((statePalette P words).read' F) =
      oddChartOf P o * Fc * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (oddChartOf P o)ᴴ)) :
    stateExp P words ((statePalette P words).read' (planeRightO P words o F)) =
      Matrix.of fun c b => Fc c (b, c) := by
  cases o
  · exact stateExp_planeRightFDiag P words F Fc hF
  · exact stateExp_planeRightDiag P words F Fc hF

/-- **The map `Ψ` of the source relation of the right action on an odd strand**: the diagonal of the source conjugate
of its right action after the crossing, by the plane construction. -/
def psiH (o : Bool) : (statePalette P words).homSpan αA αA :=
  ⟨(statePalette P words).read' (planeRightO P words o (sourceRightODiag P words o)), (statePalette P words).read_mem _⟩

/-- The host matrix of `psiH` is given by the right source class map. -/
theorem hostA_psiH (o : Bool) :
    hostA P words (psiH P words o) = Matrix.of fun c b => sourceRightOClass P words o c (b, c) :=
  stateExp_planeRightO P words o _ _ (stateExp_sourceRightODiag P words o)

/-- **The source relation on both odd strands** (Lemma 17.20), as an identity of maps of the palette: on the
range of a map `Q` of the strand on which the blocks of the crossing past the odd strand have their range in the
four-cycle blocks, the source conjugate of the right action after the crossing is the left action of `Ψ`. -/
theorem sourceRightO_palette (o : Bool) (Q : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * oddPassBlock (crossClassX P words o) y x * hostA P words Q =
      oddPassBlock (crossClassX P words o) y x * hostA P words Q) :
    hcomp P words (htens P words Q (hid P words (.letter (some (CompiledLetter.odd o))))) (sourceRightOH P words o) =
      hcomp P words (htens P words Q (hid P words (.letter (some (CompiledLetter.odd o)))))
        (hcomp P words (htens P words (psiH P words o) (hid P words (.letter (some (CompiledLetter.odd o)))))
          (leftActH P words o)) := by
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((sourceRightOH P words o).1 * (Q.1 ⊗ₖ (1 : Mat (statePalette P words).dim _ _))) =
    stateExp P words ((leftActH P words o).1 *
      ((psiH P words o).1 ⊗ₖ (1 : Mat (statePalette P words).dim _ _)) *
        (Q.1 ⊗ₖ (1 : Mat (statePalette P words).dim _ _)))
  rw [stateExp_mul, stateExp_mul, stateExp_mul, stateExp_kron, stateExp_kron, stateExp_one]
  simp only [sourceRightOH, leftActH]
  rw [stateExp_sourceRightODiag, show stateExp P words (psiH P words o).1 = hostA P words (psiH P words o) from rfl,
    hostA_psiH, stateExp_leftActDiag]
  exact sourceRight_palette_host P.tri (oddChartOf P o) (crossClassX P words o) (hostA P words Q) _
    (stateRange_odd P words o) hblock

/-! ## The source relation of the left action on both odd strands, with the edge on the left -/

/-- **The source conjugate of the left action of an odd strand after the inverse crossing, the edge on the left**:
the read projection, the adjoint crossing, the adjoint edge, the left action, the edge. -/
def sourceLeftUDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd o))) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.tensor (projDiagX P words o) (.id αA))
    (.comp (.adjoint (.gen (crossGenAX P words o)))
      (.comp (.tensor (.id αA) (.adjoint (edgeDiagS P words o)))
        (.comp (leftActDiag P words o) (edgeDiagS P words o))))

/-- The source conjugate of the left action with the edge on the left in class coordinates: `U λ (1 ⊗ U*) c̃*`. -/
def sourceLeftUClass (o : Bool) : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  sourceMat P.tri * (classCopy (n := L.order))ᴴ * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (sourceMat P.tri)ᴴ) *
    (crossClassX P words o)ᴴ

set_option maxHeartbeats 400000 in
/-- The state expansion of the left source diagram of orientation `o`. -/
theorem stateExp_sourceLeftUDiag (o : Bool) :
    stateExp P words ((statePalette P words).read' (sourceLeftUDiag P words o)) =
      oddChartOf P o * sourceLeftUClass P words o *
        ((oddChartOf P o)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) := by
  simp only [sourceLeftUDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_edgeDiagS, stateExp_leftActDiag, projDiagX, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact sourceLeftU_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri) (crossGenAX P words o).1
    _ _ _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- **The source conjugate of the left action with the edge on the left**, as a map of the palette. -/
def sourceLeftUH (o : Bool) :
    (statePalette P words).homSpan (.tensor (.letter (some (CompiledLetter.odd o))) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read' (sourceLeftUDiag P words o), (statePalette P words).read_mem _⟩

/-- The mirrored plane construction of the diagonal of a map `X_o ⊗ A → X_o`. -/
def planeLeftO : (o : Bool) →
    Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd o))) αA)
      (.letter (some (CompiledLetter.odd o))) → Diagram (statePalette P words).Gen αA αA
  | true => planeLeftTDiag P words
  | false => planeLeftDiag P words

/-- A plane diagram reading a class map on the left expands to the odd chart conjugate of the class
    map, for either orientation. -/
theorem stateExp_planeLeftO (o : Bool)
    (G : Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd o))) αA)
      (.letter (some (CompiledLetter.odd o))))
    (Gc : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ)
    (hG : stateExp P words ((statePalette P words).read' G) =
      oddChartOf P o * Gc * ((oddChartOf P o)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) :
    stateExp P words ((statePalette P words).read' (planeLeftO P words o G)) =
      Matrix.of fun y b => Gc y (y, b) := by
  cases o
  · exact stateExp_planeLeftDiag P words G Gc hG
  · exact stateExp_planeLeftTDiag P words G Gc hG

/-- **The map `Φ` of the source relation of the left action on an odd strand**: the diagonal of the source conjugate of
its left action with the edge on the left, by the mirrored plane construction. -/
def phiUH (o : Bool) : (statePalette P words).homSpan αA αA :=
  ⟨(statePalette P words).read' (planeLeftO P words o (sourceLeftUDiag P words o)), (statePalette P words).read_mem _⟩

/-- The host matrix of `phiUH` is given by the left source class map. -/
theorem hostA_phiUH (o : Bool) :
    hostA P words (phiUH P words o) = Matrix.of fun y b => sourceLeftUClass P words o y (y, b) :=
  stateExp_planeLeftO P words o _ _ (stateExp_sourceLeftUDiag P words o)

/-- **The source relation on both odd strands, the edge on the left** (Lemma 17.20), as an identity of maps of
the palette: on the range of a map `Q` of the strand on which the adjoint blocks of the crossing have their range in
the four-cycle blocks with the strands exchanged, the source conjugate of the left action after the inverse crossing
is the right action of `Φ`. -/
theorem sourceLeftU_palette (o : Bool) (Q : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri x y * (oddPassBlock (crossClassX P words o) y x)ᴴ * hostA P words Q =
      (oddPassBlock (crossClassX P words o) y x)ᴴ * hostA P words Q) :
    hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd o)))) Q) (sourceLeftUH P words o) =
      hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd o)))) Q)
        (hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd o)))) (phiUH P words o))
          (rightActH P words o)) := by
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((sourceLeftUH P words o).1 * ((1 : Mat (statePalette P words).dim _ _) ⊗ₖ Q.1)) =
    stateExp P words ((rightActH P words o).1 *
      ((1 : Mat (statePalette P words).dim _ _) ⊗ₖ (phiUH P words o).1) *
        ((1 : Mat (statePalette P words).dim _ _) ⊗ₖ Q.1))
  rw [stateExp_mul, stateExp_mul, stateExp_mul, stateExp_kron, stateExp_kron, stateExp_one]
  simp only [sourceLeftUH, rightActH]
  rw [stateExp_sourceLeftUDiag, show stateExp P words (phiUH P words o).1 = hostA P words (phiUH P words o) from rfl,
    hostA_phiUH, stateExp_read'_adjoint, stateExp_splitDiagS]
  exact sourceLeftU_palette_host P.tri (oddChartOf P o) (crossClassX P words o) (hostA P words Q) _
    (stateRange_odd P words o) hblock

/-! ## On the vacuum -/

variable {words}

/-- **The source relation of the right action on both odd strands on the vacuum.** -/
theorem sourceRightO_palette_vac (o : Bool) (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) :
    hcomp P words (htens P words Q₀ (hid P words (.letter (some (CompiledLetter.odd o))))) (sourceRightOH P words o) =
      hcomp P words (htens P words Q₀ (hid P words (.letter (some (CompiledLetter.odd o)))))
        (hcomp P words (htens P words (psiH P words o) (hid P words (.letter (some (CompiledLetter.odd o)))))
          (leftActH P words o)) := by
  refine sourceRightO_palette P words o Q₀ fun y x => ?_
  cases o
  · exact hblockR_false_vac P Q₀ hQ y x
  · exact hblock_vacuum_atom P Q₀ hQ y x

/-- **The source relation of the left action on both odd strands on the vacuum, the edge on the left.** -/
theorem sourceLeftU_palette_vac (o : Bool) (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) :
    hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd o)))) Q₀) (sourceLeftUH P words o) =
      hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd o)))) Q₀)
        (hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd o)))) (phiUH P words o))
          (rightActH P words o)) := by
  refine sourceLeftU_palette P words o Q₀ fun y x => ?_
  cases o
  · exact hblockL_false_vac P Q₀ hQ y x
  · exact hblockL_true_vac P Q₀ hQ y x

end SymPlGH.Evaluation.Ordinary.Palette
