module

public import SymPlGH.Paper.Section15RefinedLoopFrames
public import SymPlGH.Paper.Section15ReferenceLoops
public import SymPlGH.Paper.Section15EndCutFlat
public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCopies
public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedLiteral
public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCount
public import SymPlGH.Evaluation.Odd.Fine.HostFlatCrossedKer
public import SymPlGH.Evaluation.Odd.Selection.CopyBlocks

/-!
# The summands of a centre-refined cut (Lemma 15.17(b), Section 15.12, Step 4)

At a cut refined by the centre code (`CentreRefinedCut`) the summands `p_i` of the grade-zero algebra are the left
multiplications by the values `v_i` of states `c_i` of the host, the summand units. Step 4 of the proof of
Lemma 15.17 shows that the summands are central idempotents permuted by the grades, and that the natural idempotent
loops of grade zero are sums of summands. Here the states `c_i` are arbitrary, subject to the following:

* `NaturalStateC`: the strands pass them (the summand numbered `i` is passed unchanged by every string of fine
  classes);
* they are fixed by the vacuum and loop projections, and their left multiplications are orthogonal idempotents
  with sum `1`;
* `ClosedScalarC`: the closed arrows natural for both strands are scalars (`CutCrossings.scalar`);
* `CentreLinesC`: each numbered summand is a line over the corner. The part `p_j w` of the value of a state of the
  vacuum fixed by the centre projection is `l(t) v_j` for an element `t` of the corner (Lemma 13.19(c):
  the centre with the numbering adjoined is `Σ_j ζ_j p_j`). `centreLines_of_traceCount` derives it from the trace
  count (`TraceCountC`): the trace of the centre projection is the dimension of `Σ_j l(K) v_j`.

The results are stated for a cut with its crossings and vacuum, and then at a centre-refined cut:

* `copies_central`: the summands are central in the vacuum, since natural loops commute with the vacuum;
* `natural_image_smul`: a natural state whose value is `l(t) v_u`, with `u` a natural state of value `v_u`, has the
  value `c v_u`. Its composite with the adjoint of `u` is a natural closed arrow, hence a scalar, and on values it
  is `t` times the scalar `u* u`;
* `natural_span`: **the span condition**, the value of a natural loop state of the vacuum is a combination of the
  summand units;
* `theta_eq_state`, `theta_mem_span`: **the grades permute the summands**. The moved summand
  `θ_g(p_i) = Σ_k x_k p_i y_k` does not depend on the splitting (`Grading.Split.theta_mul_sum`), and up to the
  column scalar it is the value of the state `m (P_g ⊗ P_{-g} L_{c_i}) m^* η` (`movedState`). That state is built
  from the product, the unit, the grade projections and `c_i`, so the strands pass it; it is central, hence a loop
  (`loop_fixed_of_natural`); and by the span condition it lies in the span of the summands;
* `refinedBlocks`: the block units, with `S` the span of the summands; `refinedBlocks_mem_loop`,
  `refinedBlocks_splitNatural` (`BlocksSplitNatural`), and `refinedBlocks_frameLoops`, the frame law over them;
* `refined_loopZero_le`: with the trace count, every loop of grade zero is `Σ_j l(t_j) p_j`, `t_j` in the corner.

A side lemma, `natural_copies_single_block`: if the summand units are the images `l(x_i) η` of elements of the
corner, naturality and the scalar closed arrows leave each `l(x_i)` equal to `0` or `1`, so at most one summand is
nonzero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Spaces.Pair.DetectorPassage
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

attribute [local instance] StrandComponent.positionGroup

/-! ### Linear algebra -/

section Linear

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The fixed vectors of an idempotent lie in a subspace of fixed vectors whose dimension is its trace.** -/
theorem fixed_mem_of_trace {P : Matrix ι ι ℂ} (hP : P * P = P) (U : Submodule ℂ (ι → ℂ))
    (hU : ∀ u ∈ U, P *ᵥ u = u) (htr : P.trace = (Module.finrank ℂ U : ℂ)) {v : ι → ℂ} (hv : P *ᵥ v = v) :
    v ∈ U := by
  have hidem : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have htrace : LinearMap.trace ℂ _ (Matrix.toLin' P) =
      (Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
  rw [Matrix.trace_toLin'_eq] at htrace
  have hle : U ≤ LinearMap.range (Matrix.toLin' P) := fun u hu =>
    ⟨u, by rw [Matrix.toLin'_apply]; exact hU u hu⟩
  have hdim : Module.finrank ℂ U = Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) := by
    have h := htr.symm.trans htrace
    exact_mod_cast h
  have heq := Submodule.eq_of_le_of_finrank_eq hle hdim
  rw [heq]
  exact ⟨v, by rw [Matrix.toLin'_apply]; exact hv⟩

/-- Matrices act on columns as on functions. -/
theorem col_mulVec (M : Matrix ι ι ℂ) (w : Matrix ι Unit ℂ) :
    M *ᵥ (fun i => w i ()) = fun i => (M * w) i () := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- The product of two commuting idempotents is idempotent. -/
theorem idem_of_comm {L V Z : Matrix ι ι ℂ} (h1 : L * V = Z) (h2 : L * V = V * L) (h3 : L * L = L)
    (h4 : V * V = V) : Z * Z = Z := by
  rw [← h1, Matrix.mul_assoc, ← Matrix.mul_assoc V, ← h2, Matrix.mul_assoc, h4, ← Matrix.mul_assoc, h3]

/-- **A vector `S r = T (U r)` with `Uᴴ S` and `Uᴴ U` scalars is a multiple of `U r`**, when `T` and `t` are
intertwined by `U` and `Uᴴ`. -/
theorem smul_of_adjoint_scalar {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (U S : Matrix Y Z ℂ) (r : Matrix Z Unit ℂ) (T : Matrix Y Y ℂ) (t : Matrix Z Z ℂ) (h1 : Uᴴ * T = t * Uᴴ)
    (h2 : U * t = T * U) {a b : ℂ} (ha : Uᴴ * S = a • 1) (hb : Uᴴ * U = b • 1) (hS : S * r = T * (U * r)) :
    ∃ c : ℂ, S * r = c • (U * r) := by
  have key : b • (t * r) = a • r := by
    have e1 : Uᴴ * (S * r) = a • r := by rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.one_mul]
    rw [hS, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hb, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul] at e1
    exact e1
  have hback : T * (U * r) = U * (t * r) := by rw [← Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
  by_cases hb0 : b = 0
  · refine ⟨0, ?_⟩
    have hu0 : U = 0 := by
      rw [hb0, zero_smul] at hb
      exact Matrix.conjTranspose_mul_self_eq_zero.mp hb
    rw [hS, hu0, Matrix.zero_mul, Matrix.mul_zero, zero_smul]
  · refine ⟨a / b, ?_⟩
    have hc : t * r = (a / b) • r := by
      rw [div_eq_inv_mul, ← smul_smul, ← key, smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rw [hS, hback, hc, Matrix.mul_smul]

/-- The standard basis column at `a`. -/
def basisCol (a : ι) : Matrix ι Unit ℂ := Matrix.of fun i _ => if i = a then 1 else 0

/-- The column of a pair of columns. -/
def colKronSq (a b : Matrix ι Unit ℂ) : Matrix (ι × ι) Unit ℂ := Matrix.of fun p _ => a p.1 () * b p.2 ()

/-- A left multiplication applied to a column is the product applied to the pair. -/
theorem leftAction_mul_col (M : Matrix ι (ι × ι) ℂ) (a b : Matrix ι Unit ℂ) :
    frobeniusLeftAction M a * b = M * colKronSq a b := by
  ext i u
  rw [leftAction_mul_eq_kron]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, colKronSq, Matrix.of_apply]

/-- **A vector of pairs read as a sum over its coordinates.** -/
theorem sum_leftAction_kron (M : Matrix ι (ι × ι) ℂ) (cv : Matrix (ι × ι) Unit ℂ) (P Q : Matrix ι ι ℂ) :
    ∑ q : ι × ι, frobeniusLeftAction M (cv q () • (P * basisCol q.1)) * (Q * basisCol q.2) =
      M * (P ⊗ₖ Q) * cv := by
  simp only [leftAction_mul_col]
  rw [← Matrix.mul_sum, Matrix.mul_assoc]
  congr 1
  ext p u
  simp only [Matrix.sum_apply, colKronSq, basisCol, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

variable {m : ℕ} (p : Fin m → Matrix ι ι ℂ) (hp : ∀ i j, p i * p j = if i = j then p i else 0)
include hp

/-- A combination of orthogonal idempotents cut by one of them. -/
theorem orthIdem_cut (t : Fin m → ℂ) (j : Fin m) : p j * (∑ i, t i • p i) * p j = t j • p j := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hp, ite_eq_left rfl, hp, ite_eq_left rfl]
  · intro i _ hij
    rw [Matrix.mul_smul, hp, ite_eq_right (Ne.symm hij), smul_zero, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- The square of a combination of orthogonal idempotents. -/
theorem orthIdem_sq (t : Fin m → ℂ) : (∑ i, t i • p i) * (∑ i, t i • p i) = ∑ i, (t i * t i) • p i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.mul_smul, hp, ite_eq_left rfl, smul_smul]
  · intro j _ hji
    rw [Matrix.mul_smul, hp, ite_eq_right (Ne.symm hji), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **An idempotent combination of orthogonal idempotents is `0` or `p_j` when cut by `p_j`.** -/
theorem orthIdem_cut_idem (t : Fin m → ℂ) (j : Fin m) (hpj : p j ≠ 0)
    (hsq : (∑ i, t i • p i) * (∑ i, t i • p i) = ∑ i, t i • p i) :
    p j * (∑ i, t i • p i) * p j = 0 ∨ p j * (∑ i, t i • p i) * p j = p j := by
  have htj : t j * t j = t j := by
    have h2 : p j * ((∑ i, t i • p i) * (∑ i, t i • p i)) * p j = p j * (∑ i, t i • p i) * p j := by rw [hsq]
    rw [orthIdem_sq p hp, orthIdem_cut p hp, orthIdem_cut p hp] at h2
    by_contra hne
    apply hpj
    have h3 : (t j * t j - t j) • p j = 0 := by rw [sub_smul, h2, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)
  rw [orthIdem_cut p hp]
  have : t j * (t j - 1) = 0 := by rw [mul_sub, mul_one, htj, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · left; rw [h, zero_smul]
  · right; rw [sub_eq_zero.mp h, one_smul]

end Linear

/-! ### Moves through a split -/

section Split

variable {X : Type} [Fintype X] [DecidableEq X] {G : Type} [AddCommGroup G] (Γ : Grading G (Matrix X X ℂ))

/-- **The move does not depend on the split** (Step 4: `z` does not depend on the splitting): for a central `P` and
families `X_q ∈ C_g`, `Y_q`, `θ_g(P) Σ_q X_q Y_q = Σ_q X_q P Y_q`. -/
theorem Grading.Split.theta_mul_sum {g : G} (s : Γ.Split g) {P : Matrix X X ℂ} (hP : Γ.Central P) {κ : Type}
    [Fintype κ] (Xq Yq : κ → Matrix X X ℂ) (hX : ∀ q, Xq q ∈ Γ.part g) :
    s.theta P * ∑ q, Xq q * Yq q = ∑ q, Xq q * P * Yq q := by
  have hc : ∀ k q, P * (s.y k * Xq q) = s.y k * Xq q * P := fun k q => by
    have hm : s.y k * Xq q ∈ Γ.part 0 := by
      have h := Γ.mul_mem (s.y_mem k) (hX q)
      rwa [neg_add_cancel] at h
    exact hP.2 _ hm
  have e1 : s.theta P * ∑ q, Xq q * Yq q = ∑ k, ∑ q, s.x k * (P * (s.y k * Xq q)) * Yq q := by
    unfold Grading.Split.theta
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.mul_assoc]
  rw [e1]
  calc ∑ k, ∑ q, s.x k * (P * (s.y k * Xq q)) * Yq q = ∑ k, ∑ q, s.x k * s.y k * (Xq q * P * Yq q) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = ∑ q, Xq q * P * Yq q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, s.sum, Matrix.one_mul]

end Split

/-! ### Hosts read flat -/

section IdemState

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger Aw) Γ) (laws : Hs.FrobeniusLaws)

include laws in
/-- **An idempotent state reads as an idempotent left multiplication.** -/
theorem leftAction_stateVec_idem (s : 𝟙_ (BalObj Aw) ⟶ Hs.H) (h : s ≫ stateRMul Hs.mul s = s) :
    frobeniusLeftAction (hostFlatMul Hs) (hostStateVec Hs s) *
        frobeniusLeftAction (hostFlatMul Hs) (hostStateVec Hs s) =
      frobeniusLeftAction (hostFlatMul Hs) (hostStateVec Hs s) := by
  have h0 := hostStateVec_rmul Hs s s
  rw [h] at h0
  rw [← leftAction_leftAction (hostFlat_laws Hs laws), ← h0]

include laws in
/-- The left multiplication by the flat unit is the identity. -/
theorem leftAction_hostFlatUnit :
    frobeniusLeftAction (hostFlatMul Hs) (hostFlatUnit Hs) = 1 := by
  have h := hostFlat_mulLeft Hs laws 1
  rw [map_one, Matrix.one_mul] at h
  exact h

include laws in
/-- A vector is its left multiplication applied to the flat unit. -/
theorem leftAction_unit_eq (v : Matrix Hs.H.bo.bim.ι Unit ℂ) :
    frobeniusLeftAction (hostFlatMul Hs) v * hostFlatUnit Hs = v := by
  rw [leftAction_mul_eq_frobRight_mul, frobRight_unit (hostFlat_laws Hs laws), Matrix.one_mul]

include laws in
/-- The left multiplication by `l(x) b` is `l(x) L(b)`. -/
theorem leftAction_left_mul (x : K) (b : Matrix Hs.H.bo.bim.ι Unit ℂ) :
    frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * b) =
      Hs.H.bo.bim.left x * frobeniusLeftAction (hostFlatMul Hs) b := by
  change hostFlatMul Hs * insertLeftUnit (Hs.H.bo.bim.left x * b) =
    Hs.H.bo.bim.left x * (hostFlatMul Hs * insertLeftUnit b)
  rw [← kron_one_insertLeftUnit, ← Matrix.mul_assoc, hostFlat_left_kron_one Hs laws x, Matrix.mul_assoc]

end IdemState

/-- The inverse of a natural isomorphism is natural. -/
theorem natural_iso_inv {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {e : SymPlGH.MonoidalDagger C} {Y : DetectorPassage e}
    {A B : C} (f : A ≅ B) (h : Y.Natural f.hom) : Y.Natural f.inv := by
  unfold Natural at *
  calc Y.obj ◁ f.inv ≫ Y.pass A = Y.obj ◁ f.inv ≫ Y.pass A ≫ (f.hom ≫ f.inv) ▷ Y.obj := by simp
    _ = Y.obj ◁ f.inv ≫ (Y.pass A ≫ f.hom ▷ Y.obj) ≫ f.inv ▷ Y.obj := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = Y.obj ◁ f.inv ≫ (Y.obj ◁ f.hom ≫ Y.pass B) ≫ f.inv ▷ Y.obj := by rw [← h]
    _ = Y.pass B ≫ f.inv ▷ Y.obj := by
        rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-! ### A cut with its crossings and vacuum -/

section Cut

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)

/-- The flat vacuum projection. -/
abbrev vacF : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ := mat (BalObj.hom W.V.e)

/-- The flat loop projection of the whole host. -/
abbrev loopF : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ := mat (BalObj.hom W.whole.loopProjH)

/-- The flat centre projection of the vacuum. -/
abbrev centreF : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (W.V.e ≫ sepMorW (BalObj.monoidalDagger Aw) W.V.mul W.V.unit W.V.self))

/-- A state of the host natural for both strands. -/
def NaturalStateC (Cr : CutCrossingsCore Ks) (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) : Prop :=
  ∀ p, (Cr.Xs p).Natural s

/-- **The closed arrows natural for both strands are scalars** (the field `CutCrossings.scalar`). -/
def ClosedScalarC (Cr : CutCrossingsCore Ks) : Prop :=
  ∀ z : 𝟙_ (BalObj Aw) ⟶ 𝟙_ (BalObj Aw), (∀ p, (Cr.Xs p).Natural z) → ∃ a : ℂ, z = a • 𝟙 _

theorem vacF_eq : vacF W = hostFlatProj Ks.host 0 := by
  unfold vacF hostFlatProj
  rw [W.e_proj_zero]
  rfl

theorem vacF_idem : vacF W * vacF W = vacF W := by
  have e := congrArg (fun f => mat (BalObj.hom f)) W.vac_idem
  simp only [bal_mat_comp] at e
  exact e

theorem loopF_idem : loopF W * loopF W = loopF W := loopFlat_idem W

theorem loopF_vacF_comm : loopF W * vacF W = vacF W * loopF W := by
  have e := congrArg (fun f => mat (BalObj.hom f)) (W.whole_loopProjH_comm (W.hostCut_proj 0))
  simp only [bal_mat_comp] at e
  rw [vacF_eq]
  exact e.symm

theorem loopF_vacF : loopF W * vacF W = centreF W := by
  have e := congrArg (fun f => mat (BalObj.hom f)) W.vac_loopProjH
  simp only [bal_mat_comp] at e
  exact e

theorem centreF_idem : centreF W * centreF W = centreF W :=
  idem_of_comm (loopF_vacF W) (loopF_vacF_comm W) (loopF_idem W) (vacF_idem W)

/-- The centre projection commutes with the left action of the corner. -/
theorem centreF_left (t : K) : centreF W * Ks.host.H.bo.bim.left t = Ks.host.H.bo.bim.left t * centreF W :=
  (BalObj.hom (W.V.e ≫ sepMorW (BalObj.monoidalDagger Aw) W.V.mul W.V.unit W.V.self)).left_comm t

/-- A vector of the vacuum fixed by the loop projection is fixed by the centre projection. -/
theorem centreF_fix {w : Matrix Ks.host.H.bo.bim.ι Unit ℂ} (hv : vacF W * w = w) (hl : loopF W * w = w) :
    centreF W * w = w := by
  rw [← loopF_vacF, Matrix.mul_assoc, hv, hl]

/-- A state fixed by the loop projection of grade zero has a value in the vacuum fixed by the loop projection. -/
theorem stateVec_fixed {s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hfix : s ≫ (W.piece 0).loopProjH = s) :
    vacF W * hostStateVec Ks.host s = hostStateVec Ks.host s ∧
      loopF W * hostStateVec Ks.host s = hostStateVec Ks.host s := by
  have e := congrArg (fun f : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj => mat (BalObj.hom f) * refOne Fr) hfix
  simp only [bal_mat_comp, Matrix.mul_assoc] at e
  have e1 : vacF W * (loopF W * hostStateVec Ks.host s) = hostStateVec Ks.host s := by
    have h := loopFlatGrade_eq W 0
    rw [vacF_eq, ← Matrix.mul_assoc]
    change hostFlatProj Ks.host 0 * W.hostLoopProj.flat * hostStateVec Ks.host s = _
    rw [← h]
    exact e
  constructor
  · rw [← e1, ← Matrix.mul_assoc, vacF_idem]
  · rw [← e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, loopF_vacF_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (loopF W) (loopF W), loopF_idem]

/-! #### Natural states -/

variable {W}

include laws in
/-- **A natural state central in the vacuum is a loop**: the strands pass its value literally, so the crossed
product with a vacuum vector is the plain product, and centrality makes it crossed-central. -/
theorem loop_fixed_of_natural {s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hs : NaturalStateC Cr s)
    (hcen : ∀ b : Matrix Ks.host.H.bo.bim.ι Unit ℂ, vacF W * b = b →
      frobeniusLeftAction (hostFlatMul Ks.host) b * hostStateVec Ks.host s = frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * b) :
    loopF W * hostStateVec Ks.host s = hostStateVec Ks.host s := by
  refine W.loopFlat_fix_of_crossed laws fun b hb => ?_
  have hc := Cr.hostFlat_cable_state s hs b
  have e : cutFlatMul Ks * hostFlatCable Cr * (b ⊗ₖ (mat (BalObj.hom s) * refOne Fr)) =
      cutFlatMul Ks * ((mat (BalObj.hom s) * refOne Fr) ⊗ₖ b) := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, cutFlatMul_bal]
  change cutFlatMul Ks * (b ⊗ₖ (mat (BalObj.hom s) * refOne Fr)) =
    cutFlatMul Ks * hostFlatCable Cr * (b ⊗ₖ (mat (BalObj.hom s) * refOne Fr))
  rw [e]
  ext i u
  have h1 := leftAction_mul_eq_kron (cutFlatMul Ks) b (mat (BalObj.hom s) * refOne Fr) i
  have h2 := leftAction_mul_eq_kron (cutFlatMul Ks) (mat (BalObj.hom s) * refOne Fr) b i
  have h3 := congrFun (congrFun (hcen b hb) i) ()
  rcases u with ⟨⟨⟩, ⟨⟩⟩
  rw [← h1, ← h2]
  exact h3

/-- A natural loop state commutes with the vacuum. -/
theorem natural_comm_vacuum {s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hs : NaturalStateC Cr s)
    (hl : loopF W * hostStateVec Ks.host s = hostStateVec Ks.host s)
    {b : Matrix Ks.host.H.bo.bim.ι Unit ℂ} (hb : vacF W * b = b) :
    frobeniusLeftAction (hostFlatMul Ks.host) b * hostStateVec Ks.host s = frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * b :=
  W.hostFlat_comm_states {hostStateVec Ks.host s} (fun a ha => by rw [ha]; exact hl)
    (fun a ha => ⟨s, hs, ha.symm⟩) rfl hb

include laws in
/-- The left multiplication by a vacuum vector lies in the vacuum of the cut algebra. -/
theorem leftV_mem_vacuum {w : Matrix Ks.host.H.bo.bim.ι Unit ℂ} (hv : vacF W * w = w) :
    frobeniusLeftAction (hostFlatMul Ks.host) w ∈ (hostMatchingCut Ks.host laws hstd).part 0 := by
  refine (hostFlatGraded Ks.host laws hstd).mem_part.mpr ⟨w, ?_, rfl⟩
  have h : hostFlatProj Ks.host 0 * w = w := by rw [← vacF_eq W]; exact hv
  exact h

include laws in
/-- An element of the vacuum of the cut algebra is the left multiplication by a vacuum vector, its value at the
unit. -/
theorem vacuum_leftV {M : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ}
    (hM : M ∈ (hostMatchingCut Ks.host laws hstd).part 0) :
    vacF W * (M * hostFlatUnit Ks.host) = M * hostFlatUnit Ks.host ∧ frobeniusLeftAction (hostFlatMul Ks.host) (M * hostFlatUnit Ks.host) = M := by
  obtain ⟨b, hb, hbM⟩ := (hostFlatGraded Ks.host laws hstd).mem_part.mp hM
  have hb' : hostFlatProj Ks.host 0 * b = b := hb
  have e : M * hostFlatUnit Ks.host = b := by
    rw [← hbM]
    exact leftAction_unit_eq Ks.host laws b
  rw [e, vacF_eq W]
  exact ⟨hb', hbM⟩

include laws in
/-- A natural loop state commutes with every element of the vacuum of the cut algebra. -/
theorem natural_comm_cut {s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hs : NaturalStateC Cr s)
    (hl : loopF W * hostStateVec Ks.host s = hostStateVec Ks.host s)
    (M : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) (hM : M ∈ (hostMatchingCut Ks.host laws hstd).part 0) :
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * M =
      M * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) := by
  have lw := hostFlat_laws Ks.host laws
  obtain ⟨hcv, hc_l⟩ := vacuum_leftV laws hstd (W := W) hM
  have e := natural_comm_vacuum hs hl hcv
  rw [← hc_l, ← leftAction_leftAction lw, ← leftAction_leftAction lw]
  exact congrArg _ e.symm

include laws in
/-- **A natural loop state of the vacuum is central in the vacuum.** -/
theorem natural_central {s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hs : NaturalStateC Cr s)
    (hv : vacF W * hostStateVec Ks.host s = hostStateVec Ks.host s)
    (hl : loopF W * hostStateVec Ks.host s = hostStateVec Ks.host s) :
    (hostMatchingCut Ks.host laws hstd).grading.Central (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s)) := by
  exact ⟨leftV_mem_vacuum laws hstd hv, fun c hc => natural_comm_cut laws hstd hs hl c hc⟩

/-- **A natural state with the value `l(t) v_u`, for a natural state `u` of value `v_u`, has the value `c v_u`**:
its composite with the adjoint of `u` is a natural closed arrow, a scalar `a`; on values it is `t` times the scalar
`b` of `u* u`; so `t` acts as `a / b` on the unit of the reference, or `u = 0`. -/
theorem natural_image_smul (hscal : ClosedScalarC Cr) {s u : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hs : NaturalStateC Cr s) (hun : NaturalStateC Cr u) {t : K}
    (ht : hostStateVec Ks.host s = Ks.host.H.bo.bim.left t * hostStateVec Ks.host u) :
    ∃ c : ℂ, hostStateVec Ks.host s = c • hostStateVec Ks.host u := by
  obtain ⟨a, ha⟩ := hscal (s ≫ (BalObj.monoidalDagger Aw).adjoint u)
    (fun p => natural_comp (hs p) (natural_adjoint (hun p)))
  obtain ⟨b, hb⟩ := hscal (u ≫ (BalObj.monoidalDagger Aw).adjoint u)
    (fun p => natural_comp (hun p) (natural_adjoint (hun p)))
  have hmat_a := congrArg (fun f => mat (BalObj.hom f)) ha
  have hmat_b := congrArg (fun f => mat (BalObj.hom f)) hb
  simp only [bal_mat_comp, bal_mat_adjoint] at hmat_a hmat_b
  exact smul_of_adjoint_scalar (mat (BalObj.hom u)) (mat (BalObj.hom s)) (refOne Fr)
    (Ks.hostObj.bo.bim.left t) ((𝟙_ (BalObj Aw)).bo.bim.left t)
    ((BalObj.hom ((BalObj.monoidalDagger Aw).adjoint u)).left_comm t) ((BalObj.hom u).left_comm t)
    hmat_a hmat_b ht

/-- The product of two natural states is natural. -/
theorem natural_rmul {s t : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hs : NaturalStateC Cr s) (ht : NaturalStateC Cr t) :
    NaturalStateC Cr (s ≫ stateRMul Ks.hostMul t) := fun p =>
  natural_comp (hs p) (natural_comp (natural_iso_inv _ (natural_rightUnitor _))
    (natural_comp (natural_whiskerLeft _ (ht p)) (Cr.strand_natural_hostMul p)))

/-! #### The summands -/

variable (W) {nc : ℕ} (c : Fin nc → (𝟙_ (BalObj Aw) ⟶ Ks.hostObj))

/-- The map `t ↦ Σ_j l(t_j) v_j` from tuples of elements of the corner to the host, on column functions. -/
def summandMap : (Fin nc → K) →ₗ[ℂ] (Ks.host.H.bo.bim.ι → ℂ) where
  toFun t i := (∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j)) i ()
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, map_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.add_apply]
  map_smul' a t := by
    have e : ∑ j, Ks.host.H.bo.bim.left ((a • t) j) * hostStateVec Ks.host (c j) =
        a • ∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, map_smul, Matrix.smul_mul]
    funext i
    rw [e]
    rfl

/-- The module `Σ_j l(K) v_j` over the corner spanned by the summand units, on column functions. -/
def summandModule : Submodule ℂ (Ks.host.H.bo.bim.ι → ℂ) := LinearMap.range (summandMap c)

/-- **The trace count**: the trace of the centre projection is the dimension of the module over the corner spanned
by the summand units. -/
def TraceCountC : Prop := (centreF W).trace = (Module.finrank ℂ (summandModule c) : ℂ)

/-- **Each numbered summand is a line over the corner** (Step 4, Lemma 13.19(c)): the part at the summand
`p_j` of the value of a state of the vacuum fixed by the centre projection is `l(t) v_j` for an element `t` of the
corner. -/
def CentreLinesC : Prop :=
  ∀ s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj, vacF W * hostStateVec Ks.host s = hostStateVec Ks.host s →
    centreF W * hostStateVec Ks.host s = hostStateVec Ks.host s →
    ∀ j, ∃ t : K, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) * hostStateVec Ks.host s = Ks.host.H.bo.bim.left t * hostStateVec Ks.host (c j)

/-- **The span condition** for the summand units: the value of every natural state of the vacuum fixed by the loop
projection is a combination of them. -/
def NaturalSpanC : Prop :=
  ∀ s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj, NaturalStateC Cr s → vacF W * hostStateVec Ks.host s = hostStateVec Ks.host s →
    loopF W * hostStateVec Ks.host s = hostStateVec Ks.host s →
    ∃ t : Fin nc → ℂ, hostStateVec Ks.host s = ∑ i, t i • hostStateVec Ks.host (c i)

variable {W} {c}
  (hnat : ∀ i, NaturalStateC Cr (c i))
  (hvac : ∀ i, vacF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hloop : ∀ i, loopF W * hostStateVec Ks.host (c i) = hostStateVec Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) = if i = j then frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 1)

include laws hnat hvac hloop in
/-- **The summands are central in the vacuum** (Step 4: each `p_i` is central). -/
theorem copies_central (i : Fin nc) :
    (hostMatchingCut Ks.host laws hstd).grading.Central (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i))) :=
  natural_central laws hstd (hnat i) (hvac i) (hloop i)

include laws hstd hnat hvac hloop in
/-- The left multiplication by a summand commutes with the left action of the corner. -/
theorem copy_left_comm (i : Fin nc) (t : K) :
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) * Ks.host.H.bo.bim.left t = Ks.host.H.bo.bim.left t * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) :=
  (copies_central laws hstd hnat hvac hloop i).2 _ (left_mem_hostVacuum laws hstd t)

include laws hvv in
/-- A summand applied to a summand unit. -/
theorem copy_mul_sumVec (i j : Fin nc) :
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) * hostStateVec Ks.host (c j) = if i = j then hostStateVec Ks.host (c i) else 0 := by
  have e := congrArg (· * hostFlatUnit Ks.host) (hvv i j)
  simp only [Matrix.mul_assoc, leftAction_unit_eq Ks.host laws] at e
  rw [e]
  split_ifs
  · exact leftAction_unit_eq Ks.host laws _
  · exact Matrix.zero_mul _

include laws hstd hnat hvac hloop hvv in
/-- A summand applied to a combination `Σ_k l(t_k) v_k` of the summand units picks out `l(t_j) v_j`. -/
theorem copy_mul_combination (t : Fin nc → K) (j : Fin nc) :
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) * ∑ k, Ks.host.H.bo.bim.left (t k) * hostStateVec Ks.host (c k) =
      Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j) := by
  rw [Matrix.mul_sum, Finset.sum_eq_single j]
  · rw [← Matrix.mul_assoc, copy_left_comm laws hstd hnat hvac hloop, Matrix.mul_assoc,
      copy_mul_sumVec laws hvv, ite_eq_left rfl]
  · intro i _ hij
    rw [← Matrix.mul_assoc, copy_left_comm laws hstd hnat hvac hloop, Matrix.mul_assoc,
      copy_mul_sumVec laws hvv, ite_eq_right (Ne.symm hij), Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

include hvac hloop in
/-- A vector fixed by the centre projection is, with the trace count, a combination `Σ_j l(t_j) v_j`. -/
theorem centre_fixed_combination (htr : TraceCountC W c) {w : Matrix Ks.host.H.bo.bim.ι Unit ℂ}
    (hw : centreF W * w = w) : ∃ t : Fin nc → K, w = ∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j) := by
  have hfixU : ∀ y ∈ summandModule c, centreF W *ᵥ y = y := by
    intro y hy
    obtain ⟨t, rfl⟩ := (LinearMap.mem_range (f := summandMap c)).mp hy
    show centreF W *ᵥ (fun i => (∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j)) i ()) =
      (fun i => (∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j)) i ())
    have e : centreF W * ∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j) =
        ∑ j, Ks.host.H.bo.bim.left (t j) * hostStateVec Ks.host (c j) := by
      simp only [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_assoc, centreF_left, Matrix.mul_assoc, centreF_fix W (hvac j) (hloop j)]
    rw [col_mulVec, e]
  obtain ⟨t, ht⟩ := (LinearMap.mem_range (f := summandMap c)).mp (fixed_mem_of_trace (centreF_idem W) (summandModule c) hfixU htr
    (v := fun i => w i ()) (by rw [col_mulVec, hw]))
  refine ⟨t, ?_⟩
  ext i u
  rcases u
  exact (congrFun ht i).symm

include laws hstd hnat hvac hloop hvv in
/-- **The trace count makes each numbered summand a line over the corner.** -/
theorem centreLines_of_traceCount (htr : TraceCountC W c) : CentreLinesC W c := by
  intro s _ hz j
  obtain ⟨t, ht⟩ := centre_fixed_combination hvac hloop htr hz
  exact ⟨t j, by rw [ht, copy_mul_combination laws hstd hnat hvac hloop hvv]⟩

include hnat hv1 in
/-- **The span condition** (Step 4): with the closed arrows scalars and each numbered summand a line over the
corner, the value of a natural loop state of the vacuum is a combination of the summand units: its part
`v_j · w = l(t_j) v_j` is natural, hence a multiple of `v_j`. -/
theorem natural_span (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c) : NaturalSpanC W c := by
  intro s hs hv hl
  have hpart : ∀ j, ∃ a : ℂ, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) * hostStateVec Ks.host s = a • hostStateVec Ks.host (c j) := by
    intro j
    obtain ⟨t, ht⟩ := hlines s hv (centreF_fix W hv hl) j
    have hval : hostStateVec Ks.host (c j ≫ stateRMul Ks.hostMul s) =
        Ks.host.H.bo.bim.left t * hostStateVec Ks.host (c j) := by
      exact (hostStateVec_rmul Ks.host (c j) s).trans ht
    obtain ⟨a, ha⟩ := natural_image_smul hscal (natural_rmul (hnat j) hs) (hnat j) hval
    exact ⟨a, (hostStateVec_rmul Ks.host (c j) s).symm.trans ha⟩
  choose a ha using hpart
  refine ⟨a, ?_⟩
  calc hostStateVec Ks.host s = (∑ j, frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j))) * hostStateVec Ks.host s := by
        rw [hv1, Matrix.one_mul]
    _ = ∑ j, a j • hostStateVec Ks.host (c j) := by
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun j _ => ha j

/-! #### The grades permute the summands -/

variable (Ks) in
/-- The flat cup of the host. -/
abbrev hostCup : Matrix (Ks.host.H.bo.bim.ι × Ks.host.H.bo.bim.ι) Unit ℂ :=
  (hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host

variable (Ks) in
/-- The first leg of the cup cut to the grade `g`, at the coordinate pair `q`. -/
def cupFirst (g : Ks.KR.ι × Ks.KL.ι) (q : Ks.host.H.bo.bim.ι × Ks.host.H.bo.bim.ι) :
    Matrix Ks.host.H.bo.bim.ι Unit ℂ :=
  hostCup Ks q () • (hostFlatProj Ks.host g * basisCol q.1)

variable (Ks) in
/-- The second leg of the cup cut to the grade `-g`, at the coordinate pair `q`. -/
def cupSecond (g : Ks.KR.ι × Ks.KL.ι) (q : Ks.host.H.bo.bim.ι × Ks.host.H.bo.bim.ι) :
    Matrix Ks.host.H.bo.bim.ι Unit ℂ :=
  hostFlatProj Ks.host (-g) * basisCol q.2

/-- **The cup read as a sum over its coordinates**: `Σ_q L(a_q) (Q b_q) = m (P_g ⊗ Q P_{-g}) m^* η`. -/
theorem sum_cup_legs (g : Ks.KR.ι × Ks.KL.ι) (Q : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) :
    ∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * (Q * cupSecond Ks g q) =
      hostFlatMul Ks.host * (hostFlatProj Ks.host g ⊗ₖ (Q * hostFlatProj Ks.host (-g))) * hostCup Ks := by
  rw [← sum_leftAction_kron]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cupFirst, cupSecond, Matrix.mul_assoc]

include laws hstd in
/-- **The cup cut to the grades `g` and `-g` multiplies to the column scalar times the unit.** -/
theorem cup_grade_unit (g : Ks.KR.ι × Ks.KL.ι) :
    hostFlatMul Ks.host * (hostFlatProj Ks.host g ⊗ₖ hostFlatProj Ks.host (-g)) * hostCup Ks =
      ((hostFlatGraded Ks.host laws hstd).σ : ℂ) • hostFlatUnit Ks.host := by
  have hcup := gradedCup_grade (hostFlatGraded Ks.host laws hstd) (-g)
  rw [neg_neg] at hcup
  have hcup' : (hostFlatProj Ks.host g ⊗ₖ (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) * ((hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host) =
      ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) * ((hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host) := by
    have h : (hostFlatProj Ks.host g ⊗ₖ (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) * (hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host =
        ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) * (hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host := hcup
    simpa only [Matrix.mul_assoc] using h
  have hP : hostFlatProj Ks.host (-g) * hostFlatProj Ks.host (-g) = hostFlatProj Ks.host (-g) := by
    rw [hostFlatProj_mul, ite_eq_left rfl]
  have hcol : hostFlatMul Ks.host * ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) * (hostFlatMul Ks.host)ᴴ =
      ((hostFlatGraded Ks.host laws hstd).σ : ℂ) • 1 := (hostFlatGraded Ks.host laws hstd).column (-g)
  have hsplit : hostFlatProj Ks.host g ⊗ₖ hostFlatProj Ks.host (-g) =
      ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) * (hostFlatProj Ks.host g ⊗ₖ (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hsq : ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) * ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) =
      (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have e2 : hostFlatMul Ks.host * (hostFlatProj Ks.host g ⊗ₖ hostFlatProj Ks.host (-g)) * hostCup Ks =
      hostFlatMul Ks.host * ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host (-g)) *
        ((hostFlatProj Ks.host g ⊗ₖ (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) * ((hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host)) := by
    rw [hsplit]; simp only [hostCup, Matrix.mul_assoc]
  rw [e2, hcup', ← Matrix.mul_assoc, Matrix.mul_assoc (hostFlatMul Ks.host), hsq, ← Matrix.mul_assoc, hcol,
    Matrix.smul_mul, Matrix.one_mul]

include laws in
theorem cupFirst_mem (g : Ks.KR.ι × Ks.KL.ι) (q) :
    frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) ∈ (hostMatchingCut Ks.host laws hstd).part g := by
  refine (hostFlatGraded Ks.host laws hstd).mem_part.mpr ⟨_, ?_, rfl⟩
  show hostFlatProj Ks.host g * cupFirst Ks g q = cupFirst Ks g q
  unfold cupFirst
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hostFlatProj_mul, ite_eq_left rfl]

/-- The left multiplication by a state, read flat, is the left multiplication by its value. -/
theorem mat_stateLMul_eq (W : CutVacuumCentre Cr) (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) :
    mat (BalObj.hom (stateLMul Ks.hostMul s)) = frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) := by
  have h := mat_stateLMul W s
  have hk : (W.k : ℂ) ≠ 0 := by
    intro h0
    have := W.k_mul
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hcol : vecCol (scaledStateVec W s) = (W.k : ℂ) • hostStateVec Ks.host s := by
    ext i u
    simp only [vecCol, scaledStateVec, Matrix.of_apply, Pi.smul_apply, hostStateVec,
      Matrix.mulVec, dotProduct, unitVec, smul_eq_mul]
    show _ = (W.k : ℂ) * (mat (BalObj.hom s) * refOne Fr) i u
    simp only [Matrix.mul_apply, refOne, Matrix.of_apply]
  have h2 : (W.k : ℂ) • mat (BalObj.hom (stateLMul Ks.hostMul s)) =
      (W.k : ℂ) • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) :=
    h.trans ((congrArg (frobeniusLeftAction (hostFlatMul Ks.host)) hcol).trans (leftAction_smul _ _))
  exact smul_right_injective _ hk h2

/-- **The state of the moved summand**: `m (P_g ⊗ P_{-g} L_s) m^* η`, built from the product, the unit, the grade
projections and the state `s`. -/
def movedState (g : Ks.KR.ι × Ks.KL.ι) (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj :=
  (Ks.host.unit ≫ (BalObj.monoidalDagger Aw).adjoint Ks.host.mul) ≫
    (Ks.hostProj g ⊗ₘ (Ks.hostProj (-g) ≫ stateLMul Ks.hostMul s)) ≫ Ks.host.mul

theorem movedState_natural (g : Ks.KR.ι × Ks.KL.ι) {s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hs : NaturalStateC Cr s) : NaturalStateC Cr (movedState g s) := fun p =>
  natural_comp (natural_comp (Cr.strand_natural_hostUnit p) (natural_adjoint (Cr.strand_natural_hostMul p)))
    (natural_comp (natural_tensorHom (Cr.strand_natural_hostProj p g)
      (natural_comp (Cr.strand_natural_hostProj p (-g))
        (natural_comp (natural_iso_inv _ (natural_leftUnitor _))
          (natural_comp (natural_whiskerRight (hs p) _) (Cr.strand_natural_hostMul p)))))
      (Cr.strand_natural_hostMul p))

theorem movedState_val (W : CutVacuumCentre Cr) (g : Ks.KR.ι × Ks.KL.ι) (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) :
    hostStateVec Ks.host (movedState g s) =
      hostFlatMul Ks.host * (hostFlatProj Ks.host g ⊗ₖ
        (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * hostFlatProj Ks.host (-g))) *
        hostCup Ks := by
  have h := hostStateVec_cup Ks.host (Ks.hostProj g) (Ks.hostProj (-g) ≫ stateLMul Ks.hostMul s)
  have hm : mat (BalObj.hom (Ks.hostProj (-g) ≫ stateLMul Ks.hostMul s)) =
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * hostFlatProj Ks.host (-g) :=
    (bal_mat_comp _ _).trans (congrArg (· * _) (mat_stateLMul_eq W s))
  have hp : mat (BalObj.hom (Ks.hostProj g)) = hostFlatProj Ks.host g := rfl
  refine h.trans ?_
  erw [hm, hp]
  simp only [hostCup, Matrix.mul_assoc]

include laws in
/-- **The moved summand is the value of a natural state, up to the column scalar** (Step 4: `z` is the value of
one realisable map): `σ θ_g(L(v)) = L(m (P_g ⊗ P_{-g} L_v) m^* η)` for `L(v)` central in the vacuum. -/
theorem theta_eq_state (W : CutVacuumCentre Cr) (g : Ks.KR.ι × Ks.KL.ι) (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj)
    (hcen : (hostMatchingCut Ks.host laws hstd).grading.Central (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s)))
    (M : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) (hM : M = ((hostMatchingCut Ks.host laws hstd).split g).theta (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s))) :
    (((hostFlatGraded Ks.host laws hstd).σ : ℂ)) • M = frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (movedState g s)) := by
  have lw := hostFlat_laws Ks.host laws
  have hsum1 : ∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * frobeniusLeftAction (hostFlatMul Ks.host) (cupSecond Ks g q) = (((hostFlatGraded Ks.host laws hstd).σ : ℂ)) • 1 := by
    have e := sum_cup_legs g (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)
    simp only [Matrix.one_mul] at e
    rw [cup_grade_unit laws hstd] at e
    calc ∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * frobeniusLeftAction (hostFlatMul Ks.host) (cupSecond Ks g q)
        = frobeniusLeftAction (hostFlatMul Ks.host) (∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * cupSecond Ks g q) := by
          rw [leftAction_sum]
          exact Finset.sum_congr rfl fun q _ => (leftAction_leftAction lw _ _).symm
      _ = (((hostFlatGraded Ks.host laws hstd).σ : ℂ)) • 1 := by
          rw [e, leftAction_smul, leftAction_hostFlatUnit Ks.host laws]
  have hsumv : ∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * frobeniusLeftAction (hostFlatMul Ks.host) (cupSecond Ks g q) =
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (movedState g s)) := by
    rw [movedState_val W, ← sum_cup_legs, leftAction_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [leftAction_leftAction lw, leftAction_leftAction lw, Matrix.mul_assoc]
  have h : M * ∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * frobeniusLeftAction (hostFlatMul Ks.host) (cupSecond Ks g q) =
      ∑ q, frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q) * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) * frobeniusLeftAction (hostFlatMul Ks.host) (cupSecond Ks g q) := by
    rw [hM]
    exact Grading.Split.theta_mul_sum (hostMatchingCut Ks.host laws hstd).grading
      ((hostMatchingCut Ks.host laws hstd).split g) hcen
      (fun q => frobeniusLeftAction (hostFlatMul Ks.host) (cupFirst Ks g q)) (fun q => frobeniusLeftAction (hostFlatMul Ks.host) (cupSecond Ks g q))
      (fun q => cupFirst_mem laws hstd g q)
  rw [hsum1, Matrix.mul_smul, Matrix.mul_one, hsumv] at h
  exact h

include laws hnat hvac hloop hv1 in
/-- **The grades permute the summands** (Step 4): with the closed arrows scalars and each numbered summand a line
over the corner, each move `θ_g(p_i)` lies in the span of the summands. -/
theorem theta_mem_span (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c) (g : Ks.KR.ι × Ks.KL.ι)
    (i : Fin nc) :
    ((hostMatchingCut Ks.host laws hstd).split g).theta (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i))) ∈
      (Submodule.span ℂ (Set.range fun j => frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j))) :
        Submodule ℂ (Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) := by
  have hcen := copies_central laws hstd hnat hvac hloop i
  have hθ := ((hostMatchingCut Ks.host laws hstd).split g).theta_central hcen
  obtain ⟨M, hM⟩ : ∃ M : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ, M = ((hostMatchingCut Ks.host laws hstd).split g).theta (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i))) := ⟨_, rfl⟩
  have hσ : (((hostFlatGraded Ks.host laws hstd).σ : ℂ)) ≠ 0 := by exact_mod_cast (hostFlatGraded Ks.host laws hstd).σ_pos.ne'
  let z := (((hostFlatGraded Ks.host laws hstd).σ : ℂ))⁻¹ • movedState g (c i)
  have hzn : NaturalStateC Cr z := fun p => natural_smul _ (movedState_natural g (hnat i) p)
  have hzL : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host z) = M := by
    have hv : hostStateVec Ks.host z = (((hostFlatGraded Ks.host laws hstd).σ : ℂ))⁻¹ • hostStateVec Ks.host (movedState g (c i)) :=
      hostStateVec_smul Ks.host _ _
    rw [hv, leftAction_smul, ← theta_eq_state laws hstd W g (c i) hcen M hM, smul_smul, inv_mul_cancel₀ hσ,
      one_smul]
  have hM0 : M ∈ (hostMatchingCut Ks.host laws hstd).part 0 := by rw [hM]; exact hθ.1
  have hMc : ∀ b : Matrix Ks.host.H.bo.bim.ι Unit ℂ, vacF W * b = b → M * frobeniusLeftAction (hostFlatMul Ks.host) b = frobeniusLeftAction (hostFlatMul Ks.host) b * M := by
    intro b hb
    rw [hM]
    exact hθ.2 _ (leftV_mem_vacuum laws hstd hb)
  have hzv : vacF W * hostStateVec Ks.host z = hostStateVec Ks.host z := by
    have h1 := (vacuum_leftV laws hstd (W := W) (M := frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host z)) (by rw [hzL]; exact hM0)).1
    rw [leftAction_unit_eq Ks.host laws] at h1
    exact h1
  have hzl : loopF W * hostStateVec Ks.host z = hostStateVec Ks.host z := by
    refine loop_fixed_of_natural laws hzn fun b hb => ?_
    have hbc := hMc b hb
    rw [← hzL] at hbc
    have e := congrArg (· * hostFlatUnit Ks.host) hbc
    simp only [Matrix.mul_assoc, leftAction_unit_eq Ks.host laws] at e
    exact e.symm
  obtain ⟨t, ht⟩ := natural_span hnat hv1 hscal hlines z hzn hzv hzl
  have hmem : ∀ j, frobeniusLeftAction (hostFlatMul Ks.host) (t j • hostStateVec Ks.host (c j)) ∈
      (Submodule.span ℂ (Set.range fun j => frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j))) :
        Submodule ℂ (Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) := fun j => by
    rw [leftAction_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← hM, ← hzL, ht, leftAction_sum]
  exact Submodule.sum_mem _ fun j _ => hmem j

/-! #### The block units -/

include hnat hvac hloop hvv hv1 in
/-- **The block units** (Step 4): the nonzero summands, central in the vacuum, orthogonal idempotents with sum `1`,
whose span `S` the moves keep. -/
def summandBlocks (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c) :
    CentralBlocks (hostMatchingCut Ks.host laws hstd) :=
  CentralBlocks.ofCopies (copies_central laws hstd hnat hvac hloop) hvv hv1
    (theta_mem_span laws hstd hnat hvac hloop hv1 hscal hlines)

variable (hscal : ClosedScalarC Cr) (hlines : CentreLinesC W c)

include hscal hlines in
/-- Every block unit is a nonzero summand. -/
theorem summandBlocks_p (a : Fin (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).r) :
    ∃ i, (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a = frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) ∧
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) ≠ 0 :=
  CentralBlocks.ofCopies_p _ _ _ _ a

include hscal hlines in
/-- The set `S` of the block units is the span of the summands. -/
theorem summandBlocks_S : (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).S =
    (((Submodule.span ℂ (Set.range fun j => frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)))) :
      Submodule ℂ (Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) : Set (Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) :=
  CentralBlocks.ofCopies_S _ _ _ _

include hscal hlines in
/-- The block units are loops. -/
theorem summandBlocks_mem_loop (a : Fin (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).r) :
    (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a ∈
      hostLoopAlgebra W.hostLoopProj laws hstd := by
  obtain ⟨i, hi, -⟩ := summandBlocks_p laws hstd hnat hvac hloop hvv hv1 hscal hlines a
  rw [hi]
  exact (mem_hostLoopAlgebra W.hostLoopProj laws hstd _).mpr ⟨_, hloop i, rfl⟩

include hscal hlines in
/-- **The block units split the natural idempotent loops of grade zero.** -/
theorem summandBlocks_split (a : Fin (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).r)
    (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) (hs : NaturalStateC Cr s) (hfix : s ≫ (W.piece 0).loopProjH = s)
    (hidem : s ≫ stateRMul Ks.hostMul s = s) :
    let e : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ :=
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s)
    (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a * e * (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a = 0 ∨ (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a * e * (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a = (summandBlocks laws hstd hnat hvac hloop hvv hv1 hscal hlines).p a := by
  intro e
  obtain ⟨hv, hl⟩ := stateVec_fixed W hfix
  obtain ⟨t, ht⟩ := natural_span hnat hv1 hscal hlines s hs hv hl
  obtain ⟨j, hj, hpj⟩ := summandBlocks_p laws hstd hnat hvac hloop hvv hv1 hscal hlines a
  have he : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s) = ∑ i, t i • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) := by
    rw [ht, leftAction_sum]
    exact Finset.sum_congr rfl fun i _ => leftAction_smul _ _
  have hsq : (∑ i, t i • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i))) * (∑ i, t i • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i))) =
      ∑ i, t i • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) := by
    rw [← he]
    exact leftAction_stateVec_idem Ks.host laws s hidem
  rw [hj, show e = ∑ i, t i • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) from he]
  exact orthIdem_cut_idem _ hvv t j hpj hsq

include hvac hloop laws in
/-- **The loops of grade zero lie in `Σ_j l(K) p_j`** (Step 4, the centre with the numbering adjoined): with the
trace count, every loop of grade zero is `Σ_j l(t_j) p_j` for elements `t_j` of the corner. -/
theorem loopZero_le (htr : TraceCountC W c) {y : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ}
    (hy : y ∈ hostLoopAlgebra W.hostLoopProj laws hstd) (h0 : y ∈ (hostMatchingCut Ks.host laws hstd).part 0) :
    ∃ t : Fin nc → K, y = ∑ j, Ks.host.H.bo.bim.left (t j) * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c j)) := by
  obtain ⟨w, hwl, rfl⟩ := (mem_hostLoopAlgebra W.hostLoopProj laws hstd y).mp hy
  have hv := (vacuum_leftV laws hstd (W := W) (M := frobeniusLeftAction (hostFlatMul Ks.host) w) h0).1
  rw [leftAction_unit_eq Ks.host laws] at hv
  obtain ⟨t, hbt⟩ := centre_fixed_combination hvac hloop htr (centreF_fix W hv hwl)
  refine ⟨t, ?_⟩
  rw [hbt, leftAction_sum]
  exact Finset.sum_congr rfl fun j _ => leftAction_left_mul Ks.host laws (t j) _

include laws hnat hvv hscal in
/-- **Natural summand units of the form `l(x_i) η` collapse to one block**: with the closed arrows scalars, the left
multiplication by each summand is then `0` or `1`. -/
theorem natural_copies_single_block {x : Fin nc → K}
    (hcopy : ∀ i, hostStateVec Ks.host (c i) = Ks.host.H.bo.bim.left (x i) * hostFlatUnit Ks.host) (i : Fin nc) :
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 0 ∨ frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = 1 := by
  have hu : NaturalStateC Cr Ks.host.unit := fun p => Cr.strand_natural_hostUnit p
  obtain ⟨a, ha⟩ := natural_image_smul hscal (hnat i) hu (t := x i) (hcopy i)
  have hL : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (c i)) = a • (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) := by
    rw [ha, leftAction_smul]
    change a • frobeniusLeftAction (hostFlatMul Ks.host) (hostFlatUnit Ks.host) = _
    rw [leftAction_hostFlatUnit Ks.host laws]
  have hid := hvv i i
  rw [ite_eq_left rfl, hL, smul_mul_smul, Matrix.one_mul] at hid
  have h0 : (a * a - a) • (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) = 0 := by
    rw [sub_smul, hid, sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  · have : a * (a - 1) = 0 := by rw [mul_sub, mul_one]; exact h
    rcases mul_eq_zero.mp this with h' | h'
    · left; rw [hL, h', zero_smul]
    · right; rw [hL, sub_eq_zero.mp h', one_smul]
  · left; rw [hL, h, smul_zero]

end Cut

/-! ### At a centre-refined cut -/

section Refined

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} (A : CentreRefinedCut R) {nc : ℕ}
  {c : Fin nc → (𝟙_ (BalObj (openedLetters A.Dl)) ⟶ A.Ks.hostObj)}
  (hnat : ∀ i, NaturalStateC A.Cr (c i))
  (hvac : ∀ i, vacF A.W * hostStateVec A.Ks.host (c i) = hostStateVec A.Ks.host (c i))
  (hloop : ∀ i, loopF A.W * hostStateVec A.Ks.host (c i) = hostStateVec A.Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c i)) * frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c j)) = if i = j then frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c i)) else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c i)) = 1)
  (hscal : ClosedScalarC A.Cr) (hlines : CentreLinesC A.W c)

include hnat hvac hloop hvv hv1 hscal hlines in
/-- **The block units of the centre-refined cut** (Lemma 15.17(b), Step 4): the nonzero summands, with `S` the span
of the summands, kept by the moves. -/
def refinedBlocks : CentralBlocks A.cutAlg :=
  summandBlocks A.hostLaws A.hostStd hnat hvac hloop hvv hv1 hscal hlines

include hscal hlines in
/-- Every block unit of the centre-refined cut is a nonzero summand. -/
theorem refinedBlocks_p (a : Fin (refinedBlocks A hnat hvac hloop hvv hv1 hscal hlines).r) :
    ∃ i, (refinedBlocks A hnat hvac hloop hvv hv1 hscal hlines).p a = frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c i)) ∧
      frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c i)) ≠ 0 :=
  summandBlocks_p A.hostLaws A.hostStd hnat hvac hloop hvv hv1 hscal hlines a

include hscal hlines in
/-- **The block units of the centre-refined cut are loops.** -/
theorem refinedBlocks_mem_loop (a : Fin (refinedBlocks A hnat hvac hloop hvv hv1 hscal hlines).r) :
    (refinedBlocks A hnat hvac hloop hvv hv1 hscal hlines).p a ∈ A.loopAlg :=
  summandBlocks_mem_loop A.hostLaws A.hostStd hnat hvac hloop hvv hv1 hscal hlines a

include hscal hlines in
/-- **The block units split the natural idempotent loops of grade zero** (`BlocksSplitNatural`, the input of
`refined_frameLoops`). -/
theorem refinedBlocks_splitNatural :
    BlocksSplitNatural A (refinedBlocks A hnat hvac hloop hvv hv1 hscal hlines) := fun a s hs hfix hidem =>
  summandBlocks_split A.hostLaws A.hostStd hnat hvac hloop hvv hv1 hscal hlines a s hs hfix hidem

include hscal hlines in
/-- **The frame law of the loops over the block units of the centre-refined cut** (Lemma 15.17(b), Step 4). -/
theorem refinedBlocks_frameLoops :
    FrameLoops (refinedBlocks A hnat hvac hloop hvv hv1 hscal hlines) A.loopAlg (A.W.V.dB * A.W.k ^ 2) :=
  refined_frameLoops A _ (refinedBlocks_mem_loop A hnat hvac hloop hvv hv1 hscal hlines)
    (refinedBlocks_splitNatural A hnat hvac hloop hvv hv1 hscal hlines)

include hvac hloop in
/-- **The loops of grade zero of the centre-refined cut lie in `Σ_j l(K) p_j`**, with the trace count. -/
theorem refined_loopZero_le (htr : TraceCountC A.W c) {y : Matrix A.cutAlg.ι A.cutAlg.ι ℂ}
    (hy : y ∈ A.loopAlg) (h0 : y ∈ A.cutAlg.part 0) :
    ∃ t : Fin nc → cornerAlg A.hV, y = ∑ j, A.Ks.host.H.bo.bim.left (t j) * frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host (c j)) :=
  loopZero_le A.hostLaws A.hostStd hvac hloop htr hy h0

end Refined

end SymPlGH.Paper.Section15
