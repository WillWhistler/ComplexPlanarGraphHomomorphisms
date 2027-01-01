module

public import SymPlGH.Decision.Even.Exist.NativeClass
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSealedReturn
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBankEncounter
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# The physical sites as native objects

Section 42 (a tree is a finite plane tree of COPY vertices, strips and decoders on that strand joined
along the physical legs, with the counit at a closed root; to root an unmarked tree one may subdivide any
physical edge by a binary COPY with its third leg closed by the counit) and Theorem 42.2 (every unmarked tree and
its adjoint are native by planarity and actualness of the pieces). The physical site of a shore,
read by the pin chart of its
colours, is a native object (`siteObj`): its projection is the neutral wire of the encoder control of the shore. The
coordinate COPY of the site is native (`copy_mem`, the COPY of the neutral control), and so are the cup of the site
(`cup_mem`, the neutral wire with its input bent), the uniform vector (`ones_mem`, the merged cup) and the counit
(`counit_mem`, its adjoint).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted Matrix
open SymPlGH.TwoSorted.MarkedCheckerboardWrapper SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool} {I : Type} [Fintype I]
  [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r}

/-- **The physical site of a shore as a native object** (for Theorem 41.3): one site of the shore with current zero, its
colours read by the pin chart; its projection is the neutral wire of the encoder control. -/
def siteObj (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) : NativeObject R where
  n := 1
  word := fun _ => side
  cur := 0
  X := I
  chart := physicalPinChart (singleHostNumbering colour)
  iso := physicalPinChart_isometry _
  proj := by
    have hs : P.field.complexEmbedding (control.wireScale : P.field.K) ≠ 0 :=
      (map_ne_zero _).mpr control.wireScale.ne_zero
    have h : physicalPinChart (singleHostNumbering colour) * (physicalPinChart (singleHostNumbering colour))ᴴ =
        (P.field.complexEmbedding (control.wireScale : P.field.K))⁻¹ •
          control.wire.table.map P.field.complexEmbedding := by
      rw [table_map_encoderControlWire control, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (table_mem_nativeSpan control.wire)

/-- **The coordinate COPY of a site is native** (Section 42): it is the COPY of the neutral control. -/
theorem copy_mem (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    (coordinateCopy : Matrix (I × I) I ℂ) ∈ (siteObj control).Hom ((siteObj control).tensor (siteObj control)) := by
  refine mem_hom_iff.2 ?_
  have hs : P.field.complexEmbedding (control.conjugate ((control.wireScale : P.field.K) ^ 2)) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (pow_ne_zero _ control.wireScale.ne_zero))
  have e : orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) * (coordinateCopy : Matrix (I × I) I ℂ) *
      (physicalPinChart (singleHostNumbering colour))ᴴ =
      (P.field.complexEmbedding (control.conjugate ((control.wireScale : P.field.K) ^ 2)))⁻¹ •
        (checkerboardControlCopy control).table.map P.field.complexEmbedding := by
    rw [table_map_checkerboardControlCopy control, smul_smul, inv_mul_cancel₀ hs, one_smul]
  show orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) * (coordinateCopy : Matrix (I × I) I ℂ) *
      (physicalPinChart (singleHostNumbering colour))ᴴ ∈ nativeSpan R (fun _ : Fin 1 => side)
        (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)) 0
        (Fin.append (0 : Fin 1 → R.PortCurrent) 0)
  rw [e]
  exact Submodule.smul_mem _ _ (table_mem_nativeSpan _)

/-- The cup of a site: `Σ_i e_i ⊗ e_i`. -/
def cupVec (I : Type) [DecidableEq I] : Matrix (I × I) Unit ℂ := Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- The neutral wire with its input bent into a cup. -/
def siteCup (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))
      0 (Fin.append (0 : Fin 1 → R.PortCurrent) 0) :=
  control.wire.bendInput.castWordsAndCurrents rfl rfl (funext fun i => i.elim0)
    (congrArg (Fin.append (0 : Fin 1 → R.PortCurrent)) (funext fun _ => neg_zero))

/-- The pin chart of a single host has entry `1` where the colour matches and `0` elsewhere. -/
theorem pin_apply (c : Fin 1 → Fin l ⊕ Fin r) (i : I) :
    physicalPinChart (singleHostNumbering colour) c i = if c 0 = colour i then 1 else 0 := by
  simp only [physicalPinChart, Matrix.of_apply, singleHostNumbering]
  congr 1
  exact propext ⟨fun h => congrFun h 0, fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h⟩

/-- **The cup of a site is native** (Section 42): it is the neutral wire with its input bent. -/
theorem cup_mem (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    cupVec I ∈ (unitObj R).Hom ((siteObj control).tensor (siteObj control)) := by
  refine mem_hom_iff.2 ?_
  have hs : P.field.complexEmbedding (control.wireScale : P.field.K) ≠ 0 :=
    (map_ne_zero _).mpr control.wireScale.ne_zero
  have e : orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) * cupVec I * ((unitObj R).chart)ᴴ =
      (P.field.complexEmbedding (control.wireScale : P.field.K))⁻¹ •
        (siteCup control).table.map P.field.complexEmbedding := by
    ext z e0
    obtain ⟨y, x, rfl⟩ : ∃ y x : Fin 1 → Fin l ⊕ Fin r, z = Fin.append y (x ∘ Fin.rev) :=
      ⟨fun i => z (Fin.castAdd 1 i), fun i => z (Fin.natAdd 1 (Fin.rev i)), by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
        · rw [Fin.append_right, Function.comp_apply, Fin.rev_rev]⟩
    have he : e0 = Fin.elim0 := funext fun i => i.elim0
    subst he
    have hcup : (siteCup control).table (Fin.append y (x ∘ Fin.rev)) Fin.elim0 = control.wire.table y x := by
      unfold siteCup
      rw [table_castWordsAndCurrents, table_bendInput]
    have hw := congrFun (congrFun (table_map_encoderControlWire control) y) x
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hw
    have hx : x ∘ Fin.rev = x := funext fun i => by rw [Function.comp_apply, Subsingleton.elim (Fin.rev i) i]
    simp only [Matrix.smul_apply, Matrix.map_apply, hcup, hw, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    simp only [Matrix.mul_apply, orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, cupVec, Matrix.of_apply, Fintype.sum_unique,
      Fin.appendEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right, hx]
    simp only [NativePacketCut.empty, MarkedRectangularOperator.emptyPacketChart, Matrix.of_apply, star_one,
      mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pin_apply, pin_apply]
    split_ifs <;> simp
  show orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) * cupVec I * ((unitObj R).chart)ᴴ ∈
      nativeSpan R (Fin.elim0 : Fin 0 → Bool) (Fin.append (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)) 0
        (Fin.append (0 : Fin 1 → R.PortCurrent) 0)
  rw [e]
  exact Submodule.smul_mem _ _ (table_mem_nativeSpan _)

/-- The uniform vector of a site: every coordinate one. -/
def onesVec (I : Type) : Matrix I Unit ℂ := Matrix.of fun _ _ => 1

/-- The all-ones vector is the adjoint coordinate copy applied to the cup. -/
theorem ones_eq : onesVec I = (coordinateCopy : Matrix (I × I) I ℂ)ᴴ * cupVec I := by
  ext i u
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, i)]
  · simp [onesVec, cupVec, coordinateCopy]
  · intro p _ hp
    simp only [Matrix.conjTranspose_apply, coordinateCopy]
    rw [ite_eq_right hp, star_zero, zero_mul]
  · simp

/-- **The uniform vector of a site is native** (for Lemma 17.27): the merged cup. -/
theorem ones_mem (Mi : MirrorData R) (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    onesVec I ∈ (unitObj R).Hom (siteObj control) := by
  rw [ones_eq]
  exact comp_mem (cup_mem control) (adjoint_mem Mi (copy_mem control))

/-- **The counit of a site is native** (Section 42: the counit at a closed root). -/
theorem counit_mem (Mi : MirrorData R) (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding) :
    (onesVec I)ᴴ ∈ (siteObj control).Hom (unitObj R) :=
  adjoint_mem Mi (ones_mem Mi control)

end SymPlGH.Decision.Even.Exist
