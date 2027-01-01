module

public import SymPlGH.Evaluation.Ordinary.ClassStarBend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code passes the left action on `Xᵛ`

See Section 17. Bend the input of the left action
tilde up to the right: the bent left star `σ'((b', a'), ((a, b), D)) = leftActDualTilde(b', a')(D, (b, a))`
is a state of `Z5` (`leftBent`). It is the conjugate of the bent split star read on permuted
strands (`leftBent_eq`), so it has the same norm and the conjugate sum. Normalised, it is placed
by the left star rotated by three ports (`leftBentT_placed`), so the code passes it
(`leftBent_codePasses`). Unbending by the nested cap `capLeft` of `Xᵛ`'s input word gives
`leftActDualTilde = ρ (1 ⊗ cap) α (σ' ⊗ 1) λ⁻¹` (`leftActDualTilde_unbend`), and the code passes the
left action (`leftActDualTilde_codePasses_of`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)

section Bent

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- The bent left star: the left action tilde with its input bent up to the right. -/
def leftBent (z : (Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) : ℂ :=
  leftActDualTilde D φ z.1 (z.2.2, (z.2.1.2, z.2.1.1))

/-- The permutation of the five strands relating the two bent stars. -/
def leftPerm : (Fin n × Fin n) × ((Fin n × Fin n) × Fin n) ≃
    (Fin n × Fin n) × ((Fin n × Fin n) × Fin n) where
  toFun z := ((z.2.1.2, z.2.1.1), ((z.1.2, z.1.1), z.2.2))
  invFun z := ((z.2.1.2, z.2.1.1), ((z.1.2, z.1.1), z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The left bend is the conjugate of the split bend at the rearranged index. -/
theorem leftBent_eq (z : (Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) :
    leftBent D φ z = star (splitBent D φ (leftPerm z)) := by
  simp only [leftBent, leftActDualTilde_mirror, splitBent, leftPerm, Equiv.coe_fn_mk]

/-- The entries of the left bend sum to the conjugate of `n` times the norm of `φ`. -/
theorem leftBent_sum : ∑ z, leftBent D φ z = star ((n : ℂ) * phiNorm φ) := by
  rw [← splitBent_sum, star_sum]
  simp only [leftBent_eq]
  exact Fintype.sum_equiv (leftPerm (n := n)) _ _ (fun _ => rfl)

/-- The squared norm of the left bend is `n` times the square of the norm of `φ`. -/
theorem leftBent_norm :
    ∑ z, star (leftBent D φ z) * leftBent D φ z = n * (phiNorm φ * phiNorm φ) := by
  rw [← splitBent_norm]
  simp only [leftBent_eq, star_star]
  refine Fintype.sum_equiv (leftPerm (n := n)) _ _ (fun z => ?_)
  exact mul_comm _ _

end Bent


section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The values of the left star function. -/
theorem leftStarFn_apply (hdiag : ∀ a, L.core a a = 1) (r : ℕ) {c : ℂ} (hc : c ≠ 0)
    (p : Fin 5 → Fin L.order) :
    leftStarFn L r p = star (c * star c * (L.order : ℂ)) *
      leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r c) (p 3, p 4) (p 2, (p 1, p 0)) := by
  rw [leftActDualTilde_mirror, leftStarFn, splitStarFn_apply L hdiag r hc, star_mul']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  rfl

/-- The normalised bent left star. -/
def leftBentT (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (c : ℂ)
    (z : (Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) : ℂ :=
  (splitScaleT L r c)⁻¹ * leftBent (triangleDataOfLift L hdiag) (liftPhi L r c) z

/-- The normalized left bend state is a unit vector. -/
theorem leftBentT_norm (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ z, star (leftBentT L hdiag r c z) * leftBentT L hdiag r c z = 1 := by
  have hP := phiNorm_liftPhi_ne_zero L hc hW
  have hs := sqrt_order_mul L
  have hs0 := sqrt_order_ne_zero L
  have hsr : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
  have e : ∀ z, star (leftBentT L hdiag r c z) * leftBentT L hdiag r c z =
      (splitScaleT L r c * splitScaleT L r c)⁻¹ *
        (star (leftBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) *
          leftBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) := by
    intro z
    simp only [leftBentT, splitScaleT, star_mul', star_inv₀, hsr, phiNorm_star, mul_inv]
    ring
  simp only [e, ← Finset.mul_sum, leftBent_norm, splitScaleT]
  rw [← hs]
  field_simp

/-- The entries of the normalized left bend state have a nonzero sum. -/
theorem leftBentT_sum_ne_zero (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) : ∑ z, leftBentT L hdiag r c z ≠ 0 := by
  have hP := phiNorm_liftPhi_ne_zero L hc hW
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  simp only [leftBentT, ← Finset.mul_sum, leftBent_sum]
  refine mul_ne_zero (inv_ne_zero (splitScaleT_ne_zero L hc hW)) ?_
  rw [star_ne_zero]
  exact mul_ne_zero hn hP

/-- **The normalised bent left star is placed** in the class library. -/
theorem leftBentT_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) {r : ℕ} (hr : Odd r)
    (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Z5)
        (Matrix.of fun z _ => leftBentT L hdiag r c z :
          Matrix ((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) Unit ℂ))) := by
  have hg := (classLibrary L).rotateBlocks (a := 3) (b := 2) (leftStar_mem L hdiag scale hr hrh)
  have hscale : star (c * star c * (L.order : ℂ)) * splitScaleT L r c ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (splitScale_ne_zero L hc)) (splitScaleT_ne_zero L hc hW)
  refine ⟨unscale hscale ((boundaryPlace (a := 0) (b := 5) _ hg).congr ?_)⟩
  ext y x
  have hq : (TwoSorted.operatorContour x y ∘ (finAddFlip : Fin (3 + 2) ≃ Fin (2 + 3))) =
      ![y 2, y 3, y 4, y 0, y 1] := by
    funext i
    fin_cases i <;> rfl
  change leftStarFn L r (TwoSorted.operatorContour x y ∘ (finAddFlip : Fin (3 + 2) ≃ Fin (2 + 3))) =
    (star (c * star c * (L.order : ℂ)) * splitScaleT L r c) *
      leftBentT L hdiag r c (((y 0, y 1), ((y 2, y 3), y 4)))
  rw [hq, leftStarFn_apply L hdiag r hc, leftBentT, leftBent]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  rw [← mul_assoc, mul_assoc (star (c * star c * (L.order : ℂ))), mul_inv_cancel₀
    (splitScaleT_ne_zero L hc hW), mul_one]
  rfl

/-- **The code passes the bent left star** (Lemma 17.7 for five strands). -/
theorem leftBent_codePasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    CodePasses (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
      (X := .empty) (Y := Z5)
      (Matrix.of fun z _ => leftBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) := by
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
  have blocks : ∀ a, cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (leftBentT L hdiag r c) a ∈
      (codeAtomsOf (liftCodeModel L frt)).code := fun a =>
    cableKraus_mem_code L (liftCodeModel L frt) (Y := Index (fun _ : Unit => L.order) Z5)
      (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
      (t := leftBentT L hdiag r c) laws (leftBentT_norm L hdiag hc hW) member a
  have passT := codePasses_state (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    (transpose_mem_code (liftCodeModel L frt)) (Z := Z5) (leftBentT L hdiag r c) blocks
  have e : (Matrix.of fun z (_ : cI (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) .empty) =>
      leftBent (triangleDataOfLift L hdiag) (liftPhi L r c) z) =
      splitScaleT L r c • (Matrix.of fun z (_ : cI (triangleDataOfLift L hdiag)
        (codePK (codeAtomsOf (liftCodeModel L frt))) .empty) => leftBentT L hdiag r c z) := by
    ext z u
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, leftBentT]
    rw [← mul_assoc, mul_inv_cancel₀ (splitScaleT_ne_zero L hc hW), one_mul]
  convert passT.smul (splitScaleT L r c) using 1
  exact e

end Lift


section Unbend

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  (φ : Fin n → ℂ)

/-- The nested cap of the input word `A (A A)` of the left action with its reversed copy
`(A A) A`. -/
def capLeft : Matrix Unit (((Fin n × Fin n) × Fin n) × (Fin n × (Fin n × Fin n))) ℂ :=
  fun _ q => if q.1.1.1 = q.2.2.2 ∧ q.1.1.2 = q.2.2.1 ∧ q.1.2 = q.2.1 then 1 else 0

/-- The nested cap as a plane composite: associators, the class cap on the two middle strands,
and the nested cap of the pair. -/
theorem capLeft_eq : capLeft (n := n) = capTilde (n := n) *
    (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
        ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit)) *
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((classDiag (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ) *
          ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n × (Fin n × Fin n)))))) := by
  ext u ⟨⟨⟨a₁, b₁⟩, d₁⟩, ⟨d, b, a⟩⟩
  simp only [capLeft, capTilde, classDiag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, ofEquiv_adj,
    ofEquiv_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.uniqueProd_apply,
    Prod.mk.injEq, star_ite_odd, star_one, star_zero, ite_and, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique]
  by_cases h1 : a₁ = a <;> by_cases h2 : b₁ = b <;> by_cases h3 : d₁ = d <;> simp [h1, h2, h3]

/-- The left cap lies in the span of the code morphisms. -/
theorem capLeft_mem : capLeft (n := n) ∈ (structuralAlphabet D).homSpan
    (.tensor (.tensor pair Ast) (.tensor Ast pair)) .empty := by
  rw [capLeft_eq]
  have m1 := (structuralAlphabet D).read_mem (.assoc pair Ast (.tensor Ast pair))
  have m2 := (structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem pair)
    ((structuralAlphabet D).adjoint_mem ((structuralAlphabet D).read_mem (.assoc Ast Ast pair)))
  have m3 := (structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem pair)
    ((structuralAlphabet D).tensor_mem ((structuralAlphabet D).adjoint_mem (classDiag_mem D))
      ((structuralAlphabet D).one_mem pair))
  have m4 := (structuralAlphabet D).tensor_mem ((structuralAlphabet D).one_mem pair)
    ((structuralAlphabet D).read_mem (.unitL pair))
  exact (structuralAlphabet D).comp_mem ((structuralAlphabet D).comp_mem
    ((structuralAlphabet D).comp_mem ((structuralAlphabet D).comp_mem m1 m2) m3) m4) (capTilde_mem D)

/-- **The left action tilde is the unbent left star.** -/
theorem leftActDualTilde_unbend :
    leftActDualTilde D φ =
      ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ capLeft (n := n)) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) ((Fin n × Fin n) × Fin n)
              (Fin n × (Fin n × Fin n))) *
            (((Matrix.of fun z (_ : Unit) => leftBent D φ z) ⊗ₖ
                (1 : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ)) *
              (ofEquiv (Equiv.uniqueProd (Fin n × (Fin n × Fin n)) Unit))ᴴ))) := by
  ext ⟨b', a'⟩ ⟨d, b, a⟩
  rw [ofEquiv_mul_apply, Matrix.mul_apply]
  simp only [Equiv.symm_symm, Equiv.prodUnique_symm_apply, ofEquiv_adj, ofEquiv_mul_apply,
    mul_ofEquiv_apply', Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.uniqueProd_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, capLeft, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, Fintype.sum_unique]
  rfl

variable {D PK φ}

/-- **The code passes the left action tilde** when it passes the bent left star, given the
naturality of the crossing of the pair for generated maps. -/
theorem leftActDualTilde_codePasses_of
    (natR : ∀ {Y Z : Word Unit} {g : Mat (codeAlphabet D PK).dim Y Z},
      g ∈ (codeAlphabet D PK).homSpan Y Z → NaturalRight (codeAlphabet D PK) (codeCross D PK) pair g)
    (hσ : CodePasses D PK (X := .empty) (Y := Z5) (Matrix.of fun z _ => leftBent D φ z)) :
    CodePasses D PK (X := .tensor Ast pair) (Y := pair) (leftActDualTilde D φ) := by
  have h1 : CodePasses D PK (X := .tensor Ast pair) (Y := .tensor .empty (.tensor Ast pair))
      ((ofEquiv (Equiv.uniqueProd (Fin n × (Fin n × Fin n)) Unit))ᴴ) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).read_mem (.adjoint (.unitL (.tensor Ast pair)))))
  have h2 := hσ.tensor_right (.tensor Ast pair)
  have h3 : CodePasses D PK (X := .tensor Z5 (.tensor Ast pair))
      (Y := .tensor pair (.tensor (.tensor pair Ast) (.tensor Ast pair)))
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)))) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).read_mem
      (.assoc pair (.tensor pair Ast) (.tensor Ast pair))))
  have h4 : CodePasses D PK (X := .tensor pair (.tensor (.tensor pair Ast) (.tensor Ast pair)))
      (Y := .tensor pair .empty)
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ capLeft (n := n)) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem pair)
      (structural_mem D PK (capLeft_mem D))))
  have h5 : CodePasses D PK (X := .tensor pair .empty) (Y := pair)
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit)) :=
    codePasses_of_natural (natR ((codeAlphabet D PK).read_mem (.unitR pair)))
  have total := (((h1.comp h2).comp h3).comp h4).comp h5
  convert total using 1
  exact leftActDualTilde_unbend D φ

end Unbend

end SymPlGH.Evaluation.Ordinary
