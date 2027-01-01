module

public import SymPlGH.Evaluation.Ordinary.OddExtrasCentral

/-!
# Grade-zero words pass the split on the odd strand

See Section 17. The split tilde
`X → X A` is unbent to the left: bending its input `X = A A` to the right of its output gives a
state of five strands (`splitLeftBentT`, the bent split star read on rotated strands,
`splitLeftBentT_eq`), placed in the class library by the split star rotated by two ports
(`splitLeftBentT_placed`), so its passage blocks lie in the code (`splitLeftBentT_blocks`). The
split tilde is this state followed by the nested cap of `X` with its reversed copy
(`splitUnbendMap`, a generated map: `splitUnbendMap_eq`, `splitUnbendMap_mem`;
`splitTilde_unbend_apply`). Hence the total-grade-zero projector of every word passes the split
centrally (`splitTilde_centralPasses`).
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

section Map

variable {n : ℕ}

/-- The rotation of five strands taking the left bending of the split to the right one:
`((y₀, y₁), ((y₂, y₃), y₄)) ↦ ((y₃, y₄), ((y₀, y₁), y₂))`. -/
def splitLeftEquiv :
    (Fin n × Fin n) × ((Fin n × Fin n) × Fin n) ≃ (Fin n × Fin n) × ((Fin n × Fin n) × Fin n) where
  toFun z := ((z.2.1.2, z.2.2), ((z.1.1, z.1.2), z.2.1.1))
  invFun z := ((z.2.1.1, z.2.1.2), ((z.2.2, z.1.1), z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unbending map of the split, in closed form: it keeps the output strands `(y₀, y₁), y₂` and
caps `y₄` with `x₁` and `y₃` with `x₂`. -/
def splitUnbendClosed :
    Matrix ((Fin n × Fin n) × Fin n)
      (((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) × (Fin n × Fin n)) ℂ :=
  fun y q => if q.1.1 = y.1 ∧ q.1.2.1.1 = y.2 ∧ q.1.2.1.2 = q.2.2 ∧ q.1.2.2 = q.2.1 then 1 else 0

/-- The unbending map of the split as a plane composite of associators, the nested cap of the
pair and a unitor. -/
theorem splitUnbendMap_eq : splitUnbendClosed (n := n) =
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ capTilde (n := n))) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n))) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
              (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) ⊗ₖ
                (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
            ofEquiv (Equiv.prodAssoc (Fin n × Fin n) ((Fin n × Fin n) × Fin n) (Fin n × Fin n))))) := by
  ext ⟨⟨p₀, p₁⟩, c⟩ ⟨⟨⟨y₀, y₁⟩, ⟨⟨y₂, y₃⟩, y₄⟩⟩, ⟨x₁, x₂⟩⟩
  simp only [splitUnbendClosed, capTilde, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply, Equiv.prodAssoc_apply,
    Equiv.prodUnique_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  by_cases h0 : y₀ = p₀ <;> by_cases h1 : y₁ = p₁ <;> by_cases h2 : y₂ = c <;>
    by_cases h3 : y₃ = x₂ <;> by_cases h4 : y₄ = x₁ <;> simp_all [eq_comm]

variable (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The closed split unbending lies in the span of the code alphabet. -/
theorem splitUnbendClosed_mem : splitUnbendClosed (n := n) ∈ (codeAlphabet D PK).homSpan
    (.tensor Z5 pair) (.tensor pair Ast) := by
  rw [splitUnbendMap_eq]
  set F := codeAlphabet D PK
  have s1 := F.read_mem (.assoc pair (.tensor pair Ast) pair)
  have s2 := F.tensor_mem (F.one_mem pair)
    (F.tensor_mem (F.read_mem (.assoc Ast Ast Ast)) (F.one_mem pair))
  have s3 := F.tensor_mem (F.one_mem pair) (F.read_mem (.assoc Ast pair pair))
  have s4 := F.tensor_mem (F.one_mem pair)
    (F.tensor_mem (F.one_mem Ast) (structural_mem D PK (capTilde_mem D)))
  have s5 := F.tensor_mem (F.one_mem pair) (F.read_mem (.unitR Ast))
  exact F.comp_mem (F.comp_mem (F.comp_mem (F.comp_mem s1 s2) s3) s4) s5

end Map

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The split bent to the left**, normalised: a state of five strands, the normalised bent split
star read on the rotated strands. -/
def splitLeftBentT (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (c : ℂ)
    (z : (Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) : ℂ :=
  splitBentT L hdiag r c (splitLeftEquiv z)

/-- The normalized split left bend state is a unit vector. -/
theorem splitLeftBentT_norm (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ z, star (splitLeftBentT L hdiag r c z) * splitLeftBentT L hdiag r c z = 1 := by
  rw [← splitBentT_norm L hdiag hc hW]
  exact Fintype.sum_equiv splitLeftEquiv _ _ fun _ => rfl

/-- The entries of the normalized split left bend state have a nonzero sum. -/
theorem splitLeftBentT_sum_ne_zero (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) : ∑ z, splitLeftBentT L hdiag r c z ≠ 0 := by
  have := splitBentT_sum_ne_zero L hdiag hc hW
  rwa [← Fintype.sum_equiv splitLeftEquiv (fun z => splitLeftBentT L hdiag r c z) _ fun _ => rfl]
    at this

/-- **The left-bent split is placed** in the class library: the split star rotated by two ports. -/
theorem splitLeftBentT_placed (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r)
    (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Z5)
        (Matrix.of fun z _ => splitLeftBentT L hdiag r c z :
          Matrix ((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) Unit ℂ))) := by
  have hg := (classLibrary L).rotateBlocks (a := 2) (b := 3) (splitStar_mem L hdiag hr hrh)
  have hscale : (c * star c * (L.order : ℂ)) * splitScaleT L r c ≠ 0 :=
    mul_ne_zero (splitScale_ne_zero L hc) (splitScaleT_ne_zero L hc hW)
  refine ⟨unscale hscale ((boundaryPlace (a := 0) (b := 5) _ hg).congr ?_)⟩
  ext y x
  have hq : (TwoSorted.operatorContour x y ∘ (finAddFlip : Fin (2 + 3) ≃ Fin (3 + 2))) =
      ![y 3, y 4, y 0, y 1, y 2] := by
    funext i
    fin_cases i <;> rfl
  change splitStarFn L r (TwoSorted.operatorContour x y ∘ (finAddFlip : Fin (2 + 3) ≃ Fin (3 + 2))) =
    ((c * star c * (L.order : ℂ)) * splitScaleT L r c) *
      splitLeftBentT L hdiag r c (((y 0, y 1), ((y 2, y 3), y 4)))
  rw [hq, splitStarFn_apply L hdiag r hc, splitLeftBentT, splitBentT, splitBent]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  rw [← mul_assoc, mul_assoc (c * star c * (L.order : ℂ)), mul_inv_cancel₀
    (splitScaleT_ne_zero L hc hW), mul_one]
  rfl

/-- **The passage blocks of the left-bent split lie in the code** (Lemma 17.7 for five strands). -/
theorem splitLeftBentT_blocks (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) (a : Index (fun _ : Unit => L.order) Z5) :
    cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (splitLeftBentT L hdiag r c) a ∈
      (codeAtomsOf (liftCodeModel L frt)).code := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix ((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) Unit ℂ :=
    Matrix.of fun z _ => splitLeftBentT L hdiag r c z
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) Z5 tv L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) (splitLeftBentT_placed L hdiag hr hrh hc hW)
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
          (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (splitLeftBentT L hdiag r c))))
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have laws := wordCable_laws (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5
  have member : cableChannel (wordCable (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) Z5) (splitLeftBentT L hdiag r c) ∈
      PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ) :=
    z5Channel_mem (n := L.order) (Lib := classLibrary L) hstar
      (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
      (t := splitLeftBentT L hdiag r c) laws (splitLeftBentT_norm L hdiag hc hW)
      (splitLeftBentT_sum_ne_zero L hdiag hc hW) F fin4
  exact cableKraus_mem_code L (liftCodeModel L frt) (Y := Index (fun _ : Unit => L.order) Z5)
    (c := wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) Z5)
    (t := splitLeftBentT L hdiag r c) laws (splitLeftBentT_norm L hdiag hc hW) member a

/-- The scaled unbending map of the split. -/
def splitUnbendMap (r : ℕ) (c : ℂ) :
    Matrix ((Fin L.order × Fin L.order) × Fin L.order)
      (((Fin L.order × Fin L.order) × ((Fin L.order × Fin L.order) × Fin L.order)) ×
        (Fin L.order × Fin L.order)) ℂ :=
  splitScaleT L r c • splitUnbendClosed (n := L.order)

/-- **The split tilde is the left-bent split followed by the nested cap.** -/
theorem splitTilde_unbend_apply (hdiag : ∀ a, L.core a a = 1) {r : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) (y : (Fin L.order × Fin L.order) × Fin L.order)
    (x₀ : Fin L.order × Fin L.order) :
    splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c) y x₀ =
      ∑ z, splitUnbendMap L r c y (z, x₀) * splitLeftBentT L hdiag r c z := by
  rw [Fintype.sum_eq_single ((y.1, ((y.2, x₀.2), x₀.1)))]
  · simp only [splitUnbendMap, splitUnbendClosed, Matrix.smul_apply, smul_eq_mul, and_self,
      ite_true, mul_one, splitLeftBentT, splitBentT, splitBent, splitLeftEquiv, Equiv.coe_fn_mk]
    rw [← mul_assoc, mul_inv_cancel₀ (splitScaleT_ne_zero L hc hW), one_mul]
  · intro z hz
    have : ¬ (z.1 = y.1 ∧ z.2.1.1 = y.2 ∧ z.2.1.2 = x₀.2 ∧ z.2.2 = x₀.1) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply hz
      obtain ⟨z1, ⟨z2, z3⟩, z4⟩ := z
      simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      rfl
    simp only [splitUnbendMap, splitUnbendClosed, Matrix.smul_apply, smul_eq_mul]
    rw [ite_eq_right_iff.mpr (fun h => absurd h this), mul_zero, zero_mul]

/-- **hZ for the split tilde**: the total-grade-zero projector of every word passes it centrally. -/
theorem splitTilde_centralPasses (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput) {r : ℕ}
    (hr : Odd r) (hrh : r < L.period) {c : ℂ} (hc : c ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0)
    (W : Word Unit) :
    letI := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
    CentralPasses (D := triangleDataOfLift L hdiag) (PK := codePK (codeAtomsOf (liftCodeModel L frt)))
      W (gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (codeAtomsOf (liftCodeModel L frt)) W 0) (X := pair) (Y := .tensor pair Ast)
      (splitTilde (triangleDataOfLift L hdiag) (liftPhi L r c)) := by
  let _ := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
  have hmem : splitUnbendMap L r c ∈ (codeAlphabet (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan (.tensor Z5 pair) (.tensor pair Ast) :=
    Submodule.smul_mem _ _ (splitUnbendClosed_mem _ _)
  exact centralPasses_unbend
    (state_centralPasses_lift L hdiag scale frt h
      (splitLeftBentT_blocks L hdiag scale frt hr hrh hc hW) W)
    (lift_natural_right L hdiag scale frt W hmem)
    (splitTilde_unbend_apply L hdiag hc hW)

end SymPlGH.Evaluation.Ordinary
