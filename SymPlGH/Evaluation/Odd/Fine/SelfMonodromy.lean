module

public import SymPlGH.Evaluation.Odd.Fine.HostCableLaws
public import SymPlGH.Evaluation.Odd.Fine.LiftOpenedHom
public import SymPlGH.Problem.FineMonodromyBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum of a fine strand has trivial monodromy (Lemma 15.16)

Lemma 15.16 (the monodromy `R R` has its coefficients in `K ⊗ K`; `M:= R R`
fixes `η ⊗ D` and `D ⊗ η` by the two unit flips of `R`; the vacuum position is the opening of
`P_0`; the words of total grade zero lie in the symmetric family).

At a `FineCodeData`, with `M = R_i R_i` the monodromy of the self-passage of the strand `i` and `P_a`
the atoms of its maximal code (`P_0` the vacuum atom, `vacuumProj`):

* `exch_self_atomExpansion`: `M = Σ_{a,b} c(a,b) P_a ⊗ P_b` (the coefficient statement
  `selfMonodromy_atomExpansion` at the fine family);
* `exch_self_vacuum`: the two unit flips force `c(0, b) = c(a, 0) = 1`, so
  **`M (P_0 ⊗ 1) = P_0 ⊗ 1` and `M (1 ⊗ P_0) = 1 ⊗ P_0`**: the vacuum of the strand has trivial monodromy
  with the whole strand, on either side;
* `tensorOpened_exch_self_vacuum_left`, `_right`: the same for the opened self-passage at a component,
  with the opened vacuum projection `F(P_0)`.

The mixed monodromy is the identity by `back` (`exch true false = (exch false true)ᴴ`), so on the
vacuum pieces of the two strands every double passage is the identity.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **The monodromy of a fine self-passage has its coefficients in the maximal code** (Lemma 15.16). -/
theorem exch_self_atomExpansion (i : Bool) :
    ∃ c : Fin (d.D i).blockCount → Fin (d.D i).blockCount → ℂ,
      d.exch i i * d.exch i i = ∑ a, ∑ b, c a b • ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom b) := by
  have : ∀ j, Nonempty (FineProbeLabel S T j) := d.nonempty
  exact d.F.selfMonodromy_atomExpansion i (d.D i) (d.one i) (fun U hU => (d.common i U hU).2) (d.real i)
    X.mirror X.conj X.keep X.edge X.left X.right (X.finite _)

/-- The map `e ↦ Q-column inserted after the unit`: `(η ⊗ Q)`, read as a matrix `Y × Y → Y`. -/
private def leftIns {Y : Type} (Q : Matrix Y Y ℂ) : Matrix (Y × Y) Y ℂ := Matrix.of fun p z => Q p.2 z

/-- The map `(Q ⊗ η)`, read as a matrix `Y × Y → Y`. -/
private def rightIns {Y : Type} (Q : Matrix Y Y ℂ) : Matrix (Y × Y) Y ℂ := Matrix.of fun p z => Q p.1 z

private theorem leftIns_injective {Y : Type} [Nonempty Y] {Q Q' : Matrix Y Y ℂ} (h : leftIns Q = leftIns Q') :
    Q = Q' := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  ext y z
  exact congrFun (congrFun h (y₀, y)) z

private theorem rightIns_injective {Y : Type} [Nonempty Y] {Q Q' : Matrix Y Y ℂ} (h : rightIns Q = rightIns Q') :
    Q = Q' := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  ext y z
  exact congrFun (congrFun h (y, y₀)) z

/-- The monodromy fixes the unit on the left, `M (η ⊗ x) = η ⊗ x`, by the two unit flips. -/
private theorem monodromy_leftIns (i : Bool) :
    d.exch i i * d.exch i i * leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
  have first : d.exch i i * leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
    ext ⟨u, v⟩ b
    have h := (d.F.exchange i i).units.first u v b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [leftIns, rightIns, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h
  have second : d.exch i i * rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
    ext ⟨u, v⟩ a
    have h := (d.F.exchange i i).units.second u v a
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [leftIns, rightIns, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h
  rw [Matrix.mul_assoc, first, second]

/-- The monodromy fixes the unit on the right, `M (x ⊗ η) = x ⊗ η`, by the two unit flips. -/
private theorem monodromy_rightIns (i : Bool) :
    d.exch i i * d.exch i i * rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
  have first : d.exch i i * leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
    ext ⟨u, v⟩ b
    have h := (d.F.exchange i i).units.first u v b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [leftIns, rightIns, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h
  have second : d.exch i i * rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
    ext ⟨u, v⟩ a
    have h := (d.F.exchange i i).units.second u v a
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [leftIns, rightIns, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h
  rw [Matrix.mul_assoc, second, first]

/-- An atom of the maximal code is nonzero. -/
theorem codeAtom_ne_zero (i : Bool) (b : Fin (d.D i).blockCount) : (d.D i).codeAtom b ≠ 0 := by
  intro h
  have t := (d.D i).codeAtom_trace b
  rw [h, Matrix.trace_zero] at t
  have : (((d.D i).size b * (d.D i).multiplicity b : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero ((d.D i).size_pos b).ne' ((d.D i).multiplicity_pos b).ne')
  exact this t.symm

/-- A combination of atoms equal to the identity has all its coefficients `1`. -/
theorem coeff_eq_one_of_sum (i : Bool) (c : Fin (d.D i).blockCount → ℂ)
    (h : ∑ b, c b • (d.D i).codeAtom b = 1) (b : Fin (d.D i).blockCount) : c b = 1 := by
  have e := congrArg (· * (d.D i).codeAtom b) h
  simp only [Finset.sum_mul, Matrix.smul_mul, (d.D i).codeAtom_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_mul] at e
  by_contra hc
  apply d.codeAtom_ne_zero i b
  have e' : (c b - 1) • (d.D i).codeAtom b = 0 := by rw [sub_smul, one_smul, e, sub_self]
  rcases smul_eq_zero.mp e' with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hc
  · exact h1

/-- **The vacuum of a fine strand has trivial monodromy with the whole strand** (Lemma 15.16):
`M (P_0 ⊗ 1) = P_0 ⊗ 1` and `M (1 ⊗ P_0) = 1 ⊗ P_0` for `M = R_i R_i`. -/
theorem exch_self_vacuum (i : Bool) :
    d.exch i i * d.exch i i *
        (d.vacuumProj i ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) =
      d.vacuumProj i ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ∧
    d.exch i i * d.exch i i *
        ((1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ d.vacuumProj i) =
      (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ d.vacuumProj i := by
  have : Nonempty (FineProbeLabel S T i) := d.nonempty i
  obtain ⟨c, hc⟩ := d.exch_self_atomExpansion i
  have line : ∀ a (x : FineProbeLabel S T i),
      ∑ y, (d.D i).codeAtom a x y = if a = d.root i then 1 else 0 := by
    intro a x
    have h := congrFun (d.line i a) x
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h
    rw [h]
    split_ifs <;> rfl
  have atomLeft : ∀ a b, ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom b) *
      leftIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      if a = d.root i then leftIns ((d.D i).codeAtom b) else 0 := by
    intro a b
    ext ⟨x, y⟩ z
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [leftIns, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, line]
    split_ifs <;> simp
  have atomRight : ∀ a b, ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom b) *
      rightIns (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      if b = d.root i then rightIns ((d.D i).codeAtom a) else 0 := by
    intro a b
    ext ⟨x, y⟩ z
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [rightIns, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, line]
    split_ifs <;> simp
  have leftSum : ∀ (Q : Fin (d.D i).blockCount → Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)
      (w : Fin (d.D i).blockCount → ℂ), ∑ b, w b • leftIns (Q b) = leftIns (∑ b, w b • Q b) := by
    intro Q w
    ext p z
    simp [leftIns, Matrix.sum_apply]
  have rightSum : ∀ (Q : Fin (d.D i).blockCount → Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)
      (w : Fin (d.D i).blockCount → ℂ), ∑ a, w a • rightIns (Q a) = rightIns (∑ a, w a • Q a) := by
    intro Q w
    ext p z
    simp [rightIns, Matrix.sum_apply]
  have cl : ∀ b, c (d.root i) b = 1 := by
    have h := d.monodromy_leftIns i
    rw [hc, Matrix.sum_mul] at h
    simp only [Matrix.sum_mul, Matrix.smul_mul, atomLeft, smul_ite, smul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [leftSum] at h
    exact d.coeff_eq_one_of_sum i (c (d.root i)) (leftIns_injective h)
  have cr : ∀ a, c a (d.root i) = 1 := by
    have h := d.monodromy_rightIns i
    rw [hc, Matrix.sum_mul] at h
    simp only [Matrix.sum_mul, Matrix.smul_mul, atomRight, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    rw [rightSum] at h
    exact d.coeff_eq_one_of_sum i (fun a => c a (d.root i)) (rightIns_injective h)
  have kronSumRight : ∀ (A : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)
      (B : Fin (d.D i).blockCount → Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ),
      ∑ b, A ⊗ₖ B b = A ⊗ₖ ∑ b, B b := by
    intro A B
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  have kronSumLeft : ∀ (A : Fin (d.D i).blockCount → Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)
      (B : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ),
      ∑ a, A a ⊗ₖ B = (∑ a, A a) ⊗ₖ B := by
    intro A B
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have termLeft : ∀ a b, (c a b • ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom b)) *
      ((d.D i).codeAtom (d.root i) ⊗ₖ (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ)) =
      if a = d.root i then c a b • ((d.D i).codeAtom (d.root i) ⊗ₖ (d.D i).codeAtom b) else 0 := by
    intro a b
    rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, (d.D i).codeAtom_mul]
    split_ifs with h
    · rw [h]
    · rw [Matrix.zero_kronecker, smul_zero]
  have termRight : ∀ a b, (c a b • ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom b)) *
      ((1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) ⊗ₖ (d.D i).codeAtom (d.root i)) =
      if b = d.root i then c a b • ((d.D i).codeAtom a ⊗ₖ (d.D i).codeAtom (d.root i)) else 0 := by
    intro a b
    rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, (d.D i).codeAtom_mul]
    split_ifs with h
    · rw [h]
    · rw [Matrix.kronecker_zero, smul_zero]
  have hv : d.vacuumProj i = (d.D i).codeAtom (d.root i) := rfl
  constructor
  · rw [hc, Matrix.sum_mul, hv]
    simp only [Matrix.sum_mul, termLeft, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, cl, one_smul]
    rw [kronSumRight, (d.D i).codeAtom_sum]
  · rw [hc, Matrix.sum_mul, hv]
    simp only [Matrix.sum_mul, termRight, Finset.sum_ite_eq', Finset.mem_univ, ite_true, cr, one_smul]
    rw [kronSumLeft, (d.D i).codeAtom_sum]

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- **The opened vacuum of a fine strand has trivial monodromy with the opened strand, on the left**:
`(F(P_0) ▷ F(D)) R R = F(P_0) ▷ F(D)` for the opened self-passage `R`. -/
theorem tensorOpened_exch_self_vacuum_left (i : Bool) :
    (carrierHom R hV hp (d.vacuumProj_hom i) (pass i) (pass i) ▷ FO R hV hp (d.strandCarrier i) (pass i)) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) =
      carrierHom R hV hp (d.vacuumProj_hom i) (pass i) (pass i) ▷ FO R hV hp (d.strandCarrier i) (pass i) := by
  have nl := nat_left (R := R) (hV := hV) (hp := hp) (d.strandCarrier i) (d.vacuumProj_hom i) (pass i) (pass i)
    (pass i) (d.pass_strands R hV hp pass i i) (d.pass_strands R hV hp pass i i)
  apply (cancel_mono (carrierTensorIso R (d.strandCarrier i) (d.strandCarrier i) hV hp (pass i) (pass i)
    (d.pass_strands R hV hp pass i i)).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% nl, nl, carrierHom_comp_assoc, carrierHom_comp]
  congr 1
  apply carrierHom_congr
  rw [← Matrix.mul_assoc]
  exact (d.exch_self_vacuum i).1

/-- **The opened vacuum of a fine strand has trivial monodromy with the opened strand, on the right**:
`(F(D) ◁ F(P_0)) R R = F(D) ◁ F(P_0)` for the opened self-passage `R`. -/
theorem tensorOpened_exch_self_vacuum_right (i : Bool) :
    (FO R hV hp (d.strandCarrier i) (pass i) ◁ carrierHom R hV hp (d.vacuumProj_hom i) (pass i) (pass i)) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) ≫
        tensorOpened R hV hp (d.exch_hom i i) (pass i) (pass i) (d.pass_strands R hV hp pass i i) (pass i)
          (pass i) (d.pass_strands R hV hp pass i i) =
      FO R hV hp (d.strandCarrier i) (pass i) ◁ carrierHom R hV hp (d.vacuumProj_hom i) (pass i) (pass i) := by
  have nr := nat_right (R := R) (hV := hV) (hp := hp) (d.strandCarrier i) (d.vacuumProj_hom i) (pass i) (pass i)
    (pass i) (d.pass_strands R hV hp pass i i) (d.pass_strands R hV hp pass i i)
  apply (cancel_mono (carrierTensorIso R (d.strandCarrier i) (d.strandCarrier i) hV hp (pass i) (pass i)
    (d.pass_strands R hV hp pass i i)).hom).mp
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% nr, nr, carrierHom_comp_assoc, carrierHom_comp]
  congr 1
  apply carrierHom_congr
  rw [← Matrix.mul_assoc]
  exact (d.exch_self_vacuum i).2

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
