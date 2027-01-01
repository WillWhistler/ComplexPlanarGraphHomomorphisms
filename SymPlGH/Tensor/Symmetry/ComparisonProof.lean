module

public import SymPlGH.Tensor.Symmetry.ComparisonDiagrams
public import SymPlGH.Tensor.Symmetry.FixedTensorsProof

/-!
# Unitary comparison of two ordinary readings

Theorem 13.32: two ordinary readings `F, F'` of the same generators in the same dimension with equal values on
all closed diagrams are carried to one another by a unitary, since both are faithful functors on one category
with simple unit, the squared norm of a bent arrow being a closed diagram.

The trace of `Eᴴ D` for two diagrams `D, E : X → Y` is the value of a closed diagram, bending
by the cup of `X` (`read_closedD`). So the squared norm of a combination of diagrams is the value
of a closed combination (`diagLin_gramD`), and a combination read as zero by `t` is read as zero
by `t'` (`ker_diagLin_le`). Reading every generated matrix of `t` by the same combination under
`t'` (`compMap`) is a coordinate reading of the generated maps of `t` (`compReading`): functorial,
monoidal and adjoint by witnesses, and equal to the generated matrix on the coherence maps, the
flips and the cups, which are read in the same way by both readings. A multiplicative functional on
the opened scalars commuting with the adjoint makes the matrix of its columns on `D` a unitary
carrying `t` to `t'` (`charMat_carries`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open OrderedCoordinateMatrix Word
open scoped Matrix Kronecker ComplexOrder

variable {n : ℕ} {G : Word Bool → Word Bool → Type}

local notation "σ" => Word.dualEquiv n

/-! ## Squared norms are closed values -/

/-- Bending by a cup reads the trace. -/
theorem coevM_trace {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (N : Matrix α α ℂ) :
    (coevM e)ᴴ * (N ⊗ₖ (1 : Matrix β β ℂ)) * coevM e = Matrix.of fun _ _ => N.trace := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coevM, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply]
  simp [Finset.sum_mul, mul_ite, ite_mul, e.apply_eq_iff_eq]

/-- The closed diagram of the trace of `Eᴴ D`. -/
def closedD {X Y : Word Bool} (E D : Diagram (Std G) X Y) : Diagram (Std G) .empty .empty :=
  .comp (coevD X) (.comp (.tensor (.comp D (.adjoint E)) (.id (dual X))) (.adjoint (coevD X)))

/-- The matrix of a diagram under a reading. -/
def diagRead (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y) {X Y : Word Bool}
    (E : Diagram (Std G) X Y) : Word.Mat (ordinary n G t).dim X Y :=
  (ordinary n G t).read' E

section Rd

variable (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)

/-- The identity diagram reads the identity matrix. -/
theorem diagRead_id (X : Word Bool) : diagRead t (.id X : Diagram (Std G) X X) = 1 := rfl

/-- Composition reads as matrix product. -/
theorem diagRead_comp {X Y Z : Word Bool} (E : Diagram (Std G) X Y) (E' : Diagram (Std G) Y Z) :
    diagRead t (.comp E E') = diagRead t E' * diagRead t E := rfl

/-- Tensor product reads as Kronecker product. -/
theorem diagRead_tensor {X Y X' Y' : Word Bool} (E : Diagram (Std G) X Y)
    (E' : Diagram (Std G) X' Y') : diagRead t (.tensor E E') = diagRead t E ⊗ₖ diagRead t E' := rfl

/-- The adjoint diagram reads the adjoint matrix. -/
theorem diagRead_adjoint {X Y : Word Bool} (E : Diagram (Std G) X Y) :
    diagRead t (.adjoint E) = (diagRead t E)ᴴ := rfl

/-- A closed diagram reads the trace pairing. -/
theorem diagRead_closedD {X Y : Word Bool} (E D : Diagram (Std G) X Y) :
    diagRead t (closedD E D) = Matrix.of fun _ _ => ((diagRead t E)ᴴ * diagRead t D).trace := by
  simp only [diagRead, closedD, Alphabet.read', read_coevD]
  exact coevM_trace _ _

end Rd

/-- The matrix of a combination of diagrams. -/
def diagLin (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y) (X Y : Word Bool) :
    (Diagram (Std G) X Y →₀ ℂ) →ₗ[ℂ] Word.Mat (ordinary n G t).dim X Y :=
  Finsupp.linearCombination ℂ (diagRead t)

/-- A single diagram reads its scaled matrix. -/
theorem diagLin_single (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)
    {X Y : Word Bool} (E : Diagram (Std G) X Y) (c : ℂ) :
    diagLin t X Y (Finsupp.single E c) = c • diagRead t E :=
  Finsupp.linearCombination_single ℂ c E

/-- A diagram combination reads the combination of matrices. -/
theorem diagLin_apply (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)
    {X Y : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ) :
    diagLin t X Y x = ∑ D ∈ x.support, x D • diagRead t D :=
  Finsupp.linearCombination_apply ℂ x

/-- The closed combination of the squared norm. -/
def gramD {X Y : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ) : Diagram (Std G) .empty .empty →₀ ℂ :=
  x.sum fun E c => x.sum fun D c' => Finsupp.single (closedD E D) (star c * c')

private theorem gram_trace {ι α β : Type} [Fintype α] [Fintype β] (s : Finset ι) (c : ι → ℂ)
    (R : ι → Matrix α β ℂ) :
    ∑ E ∈ s, ∑ D ∈ s, star (c E) * c D * ((R E)ᴴ * R D).trace =
      ((∑ D ∈ s, c D • R D)ᴴ * ∑ D ∈ s, c D • R D).trace := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  ring

/-- The Gram diagram reads the trace of the Gram matrix. -/
theorem diagLin_gramD (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)
    {X Y : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ) :
    diagLin t _ _ (gramD x) () () = ((diagLin t X Y x)ᴴ * diagLin t X Y x).trace := by
  have h1 : diagLin t _ _ (gramD x) =
      ∑ E ∈ x.support, ∑ D ∈ x.support, (star (x E) * x D) • diagRead t (closedD E D) := by
    unfold gramD Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun D _ => diagLin_single t _ _
  rw [h1, diagLin_apply t x]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun D _ => ?_)
    (gram_trace x.support x (diagRead t))
  rw [diagRead_closedD, Matrix.of_apply]

section Closed

variable {t t' : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y}
  (h : ∀ D : Diagram (Std G) .empty .empty, (ordinary n G t).read' D = (ordinary n G t').read' D)

include h in
/-- Closed diagram combinations read the same in both readings. -/
theorem diagLin_closed (z : Diagram (Std G) .empty .empty →₀ ℂ) :
    diagLin t _ _ z = diagLin t' _ _ z := by
  rw [diagLin_apply, diagLin_apply]
  exact Finset.sum_congr rfl fun D _ => by rw [show diagRead t D = diagRead t' D from h D]

include h in
/-- **A combination read as zero by the first reading is read as zero by the second.** -/
theorem ker_diagLin_le (X Y : Word Bool) :
    LinearMap.ker (diagLin t X Y) ≤ LinearMap.ker (diagLin t' X Y) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have e := diagLin_gramD t' x
  rw [← diagLin_closed h, diagLin_gramD t x, hx, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Matrix.trace_zero] at e
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp e.symm

/-- The range of the diagram reading is the hom span. -/
theorem range_diagLin (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)
    (X Y : Word Bool) : LinearMap.range (diagLin t X Y) = (ordinary n G t).homSpan X Y := by
  exact Finsupp.range_linearCombination _

/-- **The second reading of a generated matrix of the first.** -/
def compMap (X Y : Word Bool) :
    (ordinary n G t).homSpan X Y →ₗ[ℂ] Word.Mat (ordinary n G t').dim X Y :=
  ((LinearMap.ker (diagLin t X Y)).liftQ (diagLin t' X Y) (ker_diagLin_le h X Y)).comp
    ((diagLin t X Y).quotKerEquivRange.symm.toLinearMap.comp
      (LinearEquiv.ofEq _ _ (range_diagLin t X Y).symm).toLinearMap)

/-- The comparison map sends a diagram reading to the other reading. -/
theorem compMap_diagLin {X Y : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ)
    (hx : diagLin t X Y x ∈ (ordinary n G t).homSpan X Y) :
    compMap h X Y ⟨diagLin t X Y x, hx⟩ = diagLin t' X Y x := by
  simp only [compMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  have e : LinearEquiv.ofEq _ _ (range_diagLin t X Y).symm ⟨diagLin t X Y x, hx⟩ =
      ⟨diagLin t X Y x, LinearMap.mem_range_self _ x⟩ := rfl
  rw [e, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- Every element of the hom span is a diagram reading. -/
theorem exists_diagLin {X Y : Word Bool} (m : (ordinary n G t).homSpan X Y) :
    ∃ x : Diagram (Std G) X Y →₀ ℂ, diagLin t X Y x = m.1 := by
  have hm : m.1 ∈ LinearMap.range (diagLin t X Y) := (range_diagLin t X Y).symm ▸ m.2
  exact hm

/-- The comparison map is computed by any diagram witness. -/
theorem compMap_eq {X Y : Word Bool} (m : (ordinary n G t).homSpan X Y)
    (x : Diagram (Std G) X Y →₀ ℂ) (hx : diagLin t X Y x = m.1) :
    compMap h X Y m = diagLin t' X Y x := by
  have e : m = ⟨diagLin t X Y x, by rw [hx]; exact m.2⟩ := Subtype.ext hx.symm
  rw [e, compMap_diagLin]

/-- The comparison map sends a diagram to its other reading. -/
theorem compMap_diagram {X Y : Word Bool} (E : Diagram (Std G) X Y) :
    compMap h X Y ⟨(ordinary n G t).read' E, (ordinary n G t).read_mem E⟩ =
      (ordinary n G t').read' E := by
  have := compMap_eq h ⟨(ordinary n G t).read' E, (ordinary n G t).read_mem E⟩
    (Finsupp.single E 1) (by rw [diagLin_single, one_smul]; rfl)
  rw [diagLin_single, one_smul] at this
  exact this

end Closed

/-! ## Witnesses for both readings -/

section Witness

variable (t t' : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)

/-- Compositions have diagram witnesses in both readings. -/
theorem comp_diagWitness {X Y Z : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ)
    (y : Diagram (Std G) Y Z →₀ ℂ) :
    ∃ z : Diagram (Std G) X Z →₀ ℂ, diagLin t X Z z = diagLin t Y Z y * diagLin t X Y x ∧
      diagLin t' X Z z = diagLin t' Y Z y * diagLin t' X Y x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, r₁, e₁⟩ := h₁
    obtain ⟨z₂, r₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.mul_add],
      by rw [map_add, e₁, e₂, map_add, Matrix.mul_add]⟩
  | single E c =>
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨z₁, r₁, e₁⟩ := h₁
      obtain ⟨z₂, r₂, e₂⟩ := h₂
      exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.add_mul],
        by rw [map_add, e₁, e₂, map_add, Matrix.add_mul]⟩
    | single E' c' =>
      refine ⟨Finsupp.single (.comp E E') (c * c'), ?_, ?_⟩ <;>
      · rw [diagLin_single, diagLin_single, diagLin_single, diagRead_comp, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, mul_comm c' c]

/-- Tensor products have diagram witnesses in both readings. -/
theorem tensor_diagWitness {X Y X' Y' : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ)
    (y : Diagram (Std G) X' Y' →₀ ℂ) :
    ∃ z : Diagram (Std G) (.tensor X X') (.tensor Y Y') →₀ ℂ,
      diagLin t _ _ z = diagLin t X Y x ⊗ₖ diagLin t X' Y' y ∧
      diagLin t' _ _ z = diagLin t' X Y x ⊗ₖ diagLin t' X' Y' y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, r₁, e₁⟩ := h₁
    obtain ⟨z₂, r₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.add_kronecker],
      by rw [map_add, e₁, e₂, map_add, Matrix.add_kronecker]⟩
  | single E c =>
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨z₁, r₁, e₁⟩ := h₁
      obtain ⟨z₂, r₂, e₂⟩ := h₂
      exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.kronecker_add],
        by rw [map_add, e₁, e₂, map_add, Matrix.kronecker_add]⟩
    | single E' c' =>
      refine ⟨Finsupp.single (.tensor E E') (c * c'), ?_, ?_⟩ <;>
      · rw [diagLin_single, diagLin_single, diagLin_single, diagRead_tensor, Matrix.smul_kronecker,
          Matrix.kronecker_smul, smul_smul]

/-- Adjoints have diagram witnesses in both readings. -/
theorem adjoint_diagWitness {X Y : Word Bool} (x : Diagram (Std G) X Y →₀ ℂ) :
    ∃ z : Diagram (Std G) Y X →₀ ℂ, diagLin t Y X z = (diagLin t X Y x)ᴴ ∧
      diagLin t' Y X z = (diagLin t' X Y x)ᴴ := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨z₁, r₁, e₁⟩ := h₁
    obtain ⟨z₂, r₂, e₂⟩ := h₂
    exact ⟨z₁ + z₂, by rw [map_add, r₁, r₂, map_add, Matrix.conjTranspose_add],
      by rw [map_add, e₁, e₂, map_add, Matrix.conjTranspose_add]⟩
  | single E c =>
    refine ⟨Finsupp.single (.adjoint E) (star c), ?_, ?_⟩ <;>
    · rw [diagLin_single, diagLin_single, diagRead_adjoint, Matrix.conjTranspose_smul]

end Witness

/-! ## The second reading as a coordinate reading -/

section Reading

variable {t t' : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y}
  (h : ∀ D : Diagram (Std G) .empty .empty, (ordinary n G t).read' D = (ordinary n G t').read' D)

/-- The identity diagram reads the identity matrix. -/
theorem diagLin_single_id (X : Word Bool) :
    diagLin t' X X (Finsupp.single (.id X) 1) = 1 := by
  rw [diagLin_single, one_smul, diagRead_id]

/-- The second reading on the generated maps of the first. -/
def compPhi {X Y : Obj (ordinaryRange t).F} :
    (X ⟶ Y) →ₗ[ℂ] Word.Mat (fun _ => n) X.word Y.word :=
  compMap h X.word Y.word

/-- The comparison functor is computed by any diagram witness. -/
theorem compPhi_eq {X Y : Obj (ordinaryRange t).F} (f : X ⟶ Y)
    (x : Diagram (Std G) X.word Y.word →₀ ℂ) (hx : diagLin t _ _ x = f.1) :
    compPhi h f = diagLin t' _ _ x :=
  compMap_eq h f x hx

/-- The comparison functor sends a diagram to its other reading. -/
theorem compPhi_diagram {X Y : Obj (ordinaryRange t).F} (E : Diagram (Std G) X.word Y.word) :
    compPhi h (Obj.ofMem _ ((ordinary n G t).read_mem E)) = (ordinary n G t').read' E :=
  compMap_diagram h E

/-- **The second reading of the generated maps of the first, as a coordinate reading.** -/
def compReading : CoordReading t where
  φ := compPhi h
  map_id X := compPhi_diagram h (X := X) (.id X.word)
  map_comp {X Y Z} f g := by
    obtain ⟨x, hx⟩ := exists_diagLin f
    obtain ⟨y, hy⟩ := exists_diagLin g
    obtain ⟨z, hz, hz'⟩ := comp_diagWitness t t' x y
    rw [compPhi_eq h f x hx, compPhi_eq h g y hy]
    exact (compPhi_eq h (f ≫ g) z (hz.trans (by rw [hx, hy]; rfl))).trans hz'
  map_whiskerRight {X Y} f Z := by
    obtain ⟨x, hx⟩ := exists_diagLin f
    obtain ⟨z, hz, hz'⟩ := tensor_diagWitness t t' x (Finsupp.single (.id Z.word) 1)
    rw [compPhi_eq h f x hx]
    exact (compPhi_eq h (f ▷ Z) z (hz.trans (by rw [hx, diagLin_single_id]; rfl))).trans
      (hz'.trans (by rw [diagLin_single_id]; rfl))
  map_whiskerLeft Z {X Y} f := by
    obtain ⟨x, hx⟩ := exists_diagLin f
    obtain ⟨z, hz, hz'⟩ := tensor_diagWitness t t' (Finsupp.single (.id Z.word) 1) x
    rw [compPhi_eq h f x hx]
    exact (compPhi_eq h (Z ◁ f) z (hz.trans (by rw [hx, diagLin_single_id]; rfl))).trans
      (hz'.trans (by rw [diagLin_single_id]; rfl))
  map_adjoint {X Y} f := by
    obtain ⟨x, hx⟩ := exists_diagLin f
    obtain ⟨z, hz, hz'⟩ := adjoint_diagWitness t t' x
    rw [compPhi_eq h f x hx]
    exact (compPhi_eq h (Obj.adjoint f) z (hz.trans (by rw [hx]; rfl))).trans hz'
  map_assoc X Y Z := compPhi_diagram h (.assoc X.word Y.word Z.word)
  map_leftUnitor X := compPhi_diagram h (.unitL X.word)
  map_rightUnitor X := compPhi_diagram h (.unitR X.word)
  map_braiding X Y := by
    have e : (β_ X Y).hom = Obj.ofMem _ ((ordinary n G t).read_mem (flipD X.word Y.word)) :=
      Obj.read_injective (read_flipD t X.word Y.word).symm
    refine (congrArg (compPhi h) e).trans ?_
    exact (compPhi_diagram h (flipD X.word Y.word)).trans (read_flipD t' X.word Y.word)
  map_coev b := compPhi_diagram h (.gen (Std.coev b))

/-- The comparison reading sends a given generator to its other reading. -/
theorem compReading_given {X Y : Word Bool} (g : G X Y) :
    (compReading h).φ (X := ⟨X⟩) (Y := ⟨Y⟩) (Obj.ofMem _ (given_mem g)) = t' g :=
  compPhi_diagram h (X := ⟨X⟩) (Y := ⟨Y⟩) (.gen (.given g))

end Reading

/-- **Unitary comparison** (Theorem 13.32): two ordinary readings of one generator
family in one dimension with equal values on all closed diagrams are carried to one another by a
unitary. -/
theorem unitaryComparisonStatement : UnitaryComparisonStatement := by
  intro G n t t' h
  obtain ⟨ψ, hone, hmul, hstar⟩ := exists_realFunctional_unit (readingReal (compReading h))
    (allMatrices_unitary n) (fun X => Fibres.traceRowState (allMatrices n) X)
    (fun X Y => inferInstance) (Fibres.unit_scalarSimple (allMatrices n))
  refine ⟨charMat (compReading h) ψ (.letter true),
    Matrix.mem_unitaryGroup_iff'.mpr (charMat_unitary (compReading h) ψ hone hmul hstar _), ?_⟩
  intro X Y g
  exact (charMat_carries (compReading h) ψ hone hmul hstar g).trans
    (congrArg (fun M => M * act id (charMat (compReading h) ψ (.letter true)) X)
      (compReading_given h g))

end SymPlGH.Tensor.Symmetry
