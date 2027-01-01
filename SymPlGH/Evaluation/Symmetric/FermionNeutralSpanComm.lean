module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralOddMulR
public import SymPlGH.Evaluation.Symmetric.FermionNeutralLeftMul
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairFields
public import SymPlGH.Evaluation.Symmetric.FermionNeutralFibreFix

/-!
# Endomorphisms commuting with the multiplications by the points of a neutral frame

See Lemma 17.16. On the fibre over the pairs, the vectors of the neutral
letter at `(b, b)` that matter are combinations of the components of the even points `u_i : 1 → N` and the odd points
`w_j : f → N` of a frame (`PointSpan`; every vector when the projections of the points resolve the fibre,
`pointSpan_of_tot`). An endomorphism fixing the points fixes these combinations (`liftPair_fibreMor_fix_of_span`,
`pairFibre_map_fix_of_span`). Take an endomorphism `k` of a letter `X` that commutes with the left (right)
multiplications by the points through an action `N ⊗ X → X` (`X ⊗ N → X`). The left (right) multiplication by the
component of an even point is the lift of the fibre of the multiplication by the point (`pair_vecL_evenComp`), and
the lift of the fibre of `k` commutes with the multiplication by the component of an odd point
(`pair_vecL_oddComp_comm`). By linearity, the lift of the fibre of `k` commutes with the left (right) multiplication
by every combination (`pair_vecL_comm_of_points`, `pair_vecR_comm_of_points`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (RegularFermionFibre RegularFibre)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N X : Word (Option ι)}

/-- **The lift of the fibre of an endomorphism commuting with the left multiplication by an even point commutes with
the left multiplication by the component of the point.** -/
theorem pair_vecL_evenComp_comm (act : F.homSpan (.tensor N X) X) (g : 𝟙_ Q ⟶ R.w N) (k : R.w X ⟶ R.w X)
    (hk : R.pointLMul act g ≫ k = k ≫ R.pointLMul act g) (b c : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c *
        (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.evenComp Mv g b) c =
      (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.evenComp Mv g b) c * (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c := by
  rw [R.pair_vecL_evenComp Mv act g b c]
  refine (R.fermionFibre Mv).liftPair_mul_eq (fun a c => ?_) b c
  exact (R.fibreMor_comp P _ k a c).symm.trans ((congrArg (fun g => R.fibreMor P g a c) hk).trans
    (R.fibreMor_comp P k _ a c))

/-- **The lift of the fibre of an endomorphism commuting with the right multiplication by an even point commutes
with the right multiplication by the component of the point.** -/
theorem pair_vecR_evenComp_comm (act : F.homSpan (.tensor X N) X) (g : 𝟙_ Q ⟶ R.w N) (k : R.w X ⟶ R.w X)
    (hk : R.pointRMul act g ≫ k = k ≫ R.pointRMul act g) (a c : J₀) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c *
        (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.evenComp Mv g c) a =
      (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (R.evenComp Mv g c) a * (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c := by
  rw [R.pair_vecR_evenComp Mv act g a c]
  refine (R.fermionFibre Mv).liftPair_mul_eq (fun a c => ?_) a c
  exact (R.fibreMor_comp P _ k a c).symm.trans ((congrArg (fun g => R.fibreMor P g a c) hk).trans
    (R.fibreMor_comp P k _ a c))

variable {m m' : ℕ} (u : Fin m → (𝟙_ Q ⟶ R.w N)) (w : Fin m' → (f ⟶ R.w N))

/-- **The lift of the fibre of an endomorphism commuting with the left multiplications by the even and the odd points
commutes with the left multiplication by every combination of their components.** -/
theorem pair_vecL_comm_of_comb (act : F.homSpan (.tensor N X) X) (k : R.w X ⟶ R.w X)
    (hu : ∀ i, R.pointLMul act (u i) ≫ k = k ≫ R.pointLMul act (u i))
    (hw : ∀ j, (f ◁ k) ≫ (w j ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act = (w j ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act ≫ k)
    (b c : J₀) (t : Fin m → ℂ) (t' : Fin m' → ℂ) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c *
        (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (∑ i, t i • R.evenComp Mv (u i) b + ∑ j, t' j • R.oddComp Mv Lf (w j) b) c =
      (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (∑ i, t i • R.evenComp Mv (u i) b + ∑ j, t' j • R.oddComp Mv Lf (w j) b) c *
        (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c := by
  rw [RegularFibre.vecL_add, RegularFibre.vecL_sum, RegularFibre.vecL_sum, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [RegularFibre.vecL_smul, Matrix.mul_smul, Matrix.smul_mul, R.pair_vecL_evenComp_comm Mv act (u i) k (hu i)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [RegularFibre.vecL_smul, Matrix.mul_smul, Matrix.smul_mul,
      R.pair_vecL_oddComp_comm Mv Lf act (w j) k (hw j) b c]

/-- **The lift of the fibre of an endomorphism commuting with the right multiplications by the even and the odd
points commutes with the right multiplication by every combination of their components.** -/
theorem pair_vecR_comm_of_comb (act : F.homSpan (.tensor X N) X) (k : R.w X ⟶ R.w X)
    (hu : ∀ i, R.pointRMul act (u i) ≫ k = k ≫ R.pointRMul act (u i))
    (hw : ∀ j, (k ▷ f) ≫ (R.w X ◁ w j) ≫ (R.e X N).inv ≫ R.G act = (R.w X ◁ w j) ≫ (R.e X N).inv ≫ R.G act ≫ k)
    (a c : J₀) (t : Fin m → ℂ) (t' : Fin m' → ℂ) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c *
        (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (∑ i, t i • R.evenComp Mv (u i) c + ∑ j, t' j • R.oddComp Mv Lf (w j) c) a =
      (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c)
          (∑ i, t i • R.evenComp Mv (u i) c + ∑ j, t' j • R.oddComp Mv Lf (w j) c) a *
        (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c := by
  rw [RegularFibre.vecR_add, RegularFibre.vecR_sum, RegularFibre.vecR_sum, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [RegularFibre.vecR_smul, Matrix.mul_smul, Matrix.smul_mul, R.pair_vecR_evenComp_comm Mv act (u i) k (hu i)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [RegularFibre.vecR_smul, Matrix.mul_smul, Matrix.smul_mul,
      R.pair_vecR_oddComp_comm Mv Lf act (w j) k (hw j) a c]

/-- **A vector of the neutral fibre over the pairs is a combination of the components of the points** `u_i`, `w_j`. -/
def PointSpan (b : J₀) (y : (R.fermionFibre Mv).fermionIdx N b b → ℂ) : Prop :=
  ∃ (t : Fin m → ℂ) (t' : Fin m' → ℂ), y = ∑ i, t i • R.evenComp Mv (u i) b + ∑ j, t' j • R.oddComp Mv Lf (w j) b

/-- **An endomorphism fixing the points fixes every combination of their components** on the fibre over the pairs
Lemma 17.16. -/
theorem liftPair_fibreMor_fix_of_span (k : R.w N ⟶ R.w N) (hu : ∀ i, u i ≫ k = u i) (hw : ∀ j, w j ≫ k = w j)
    (b : J₀) (y : (R.fermionFibre Mv).fermionIdx N b b → ℂ) (hy : R.PointSpan Mv Lf u w b y) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) b b *ᵥ y = y := by
  obtain ⟨t, t', rfl⟩ := hy
  rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, R.liftPair_fibreMor_evenComp Mv k (u i) b, hu]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, R.liftPair_fibreMor_oddComp Mv Lf k (w j) b, hw]

/-- **The lift of the fibre of an endomorphism commuting with the left multiplications by the points commutes with the
left multiplication by every combination of their components** (Lemma 17.16). -/
theorem pair_vecL_comm_of_points (act : F.homSpan (.tensor N X) X) (k : R.w X ⟶ R.w X)
    (hu : ∀ i, R.pointLMul act (u i) ≫ k = k ≫ R.pointLMul act (u i))
    (hw : ∀ j, (f ◁ k) ≫ (w j ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act = (w j ▷ R.w X) ≫ (R.e N X).inv ≫ R.G act ≫ k)
    (b c : J₀) (y : (R.fermionFibre Mv).fermionIdx N b b → ℂ) (hy : R.PointSpan Mv Lf u w b y) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c *
        (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c) y c =
      (R.fermionFibre Mv).pairFibre.vecL (fun a c => (R.fermionFibre Mv).pairFibre.map act a c) y c *
        (R.fermionFibre Mv).liftPair (R.fibreMor P k) b c := by
  obtain ⟨t, t', rfl⟩ := hy
  exact R.pair_vecL_comm_of_comb Mv Lf u w act k hu hw b c t t'

/-- **The lift of the fibre of an endomorphism commuting with the right multiplications by the points commutes with
the right multiplication by every combination of their components** (Lemma 17.16). -/
theorem pair_vecR_comm_of_points (act : F.homSpan (.tensor X N) X) (k : R.w X ⟶ R.w X)
    (hu : ∀ i, R.pointRMul act (u i) ≫ k = k ≫ R.pointRMul act (u i))
    (hw : ∀ j, (k ▷ f) ≫ (R.w X ◁ w j) ≫ (R.e X N).inv ≫ R.G act = (R.w X ◁ w j) ≫ (R.e X N).inv ≫ R.G act ≫ k)
    (a c : J₀) (y : (R.fermionFibre Mv).fermionIdx N c c → ℂ) (hy : R.PointSpan Mv Lf u w c y) :
    (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c *
        (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c) y a =
      (R.fermionFibre Mv).pairFibre.vecR (fun a c => (R.fermionFibre Mv).pairFibre.map act a c) y a *
        (R.fermionFibre Mv).liftPair (R.fibreMor P k) a c := by
  obtain ⟨t, t', rfl⟩ := hy
  exact R.pair_vecR_comm_of_comb Mv Lf u w act k hu hw a c t t'

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
