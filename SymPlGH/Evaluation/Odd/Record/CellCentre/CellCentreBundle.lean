module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdem
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.RealizedStructural
public import SymPlGH.Evaluation.Odd.Record.ChainRealizationWords
public import SymPlGH.Evaluation.Odd.Fine.PlacedColumns
public import SymPlGH.Evaluation.Odd.Fine.PairReadLinear
public import SymPlGH.Evaluation.Odd.Fine.ChainCoupon
public import SymPlGH.Evaluation.Odd.Codes.PairColumns
public import SymPlGH.Evaluation.Odd.Structure.CentreMulClosed
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The realized bundle columns multiply as the code of the centre (Lemma 15.17)

Lemma 15.17 (the bundle product `X_ ⊗ Y_` is `U_K(X^1 ⊗_K Y^2)`; the bundle of a
lifted code is a special dagger Frobenius algebra, onto in coordinate copies; the
code of the centre: the product multiplied by `d_B^(1/2)`; the reading of the diagonal at the common reference).

* `Fine.cmp_eq_of_pairOpened_unit`: two compressed regular opened maps from the unit, commuting with the left
  multiplications of the reference, agree when their matrices of the last two slots agree at the COPY unit;
* `Codes.ltensor_diagCol_colA`, `Codes.mul_colPairVec_of_cut`: at the unit, the left tensor rule of a column map
  after another is the multiplication map of the two columns; for reads of a product cut on both inputs by a
  projection, the product of two range columns is the combination of the columns with the compressed product;
* `RecordDatum.recordWordRealizeAtL_add`, `RecordDatum.recordWordRealizeAtL_sum_smul`: the realization over `L` is
  linear;
* `RNatCell.colU_mul_whole`: the transported product of two bundle columns over the whole old reference;
* `RNatCell.cellHostMul_centreCol`: the realized product of a code carries `(1 ⊗ F(col x)) F(col y)` to the columns
  of a code whose product is the first product cut on both inputs, with the coefficients `(a_H / a_Z) m_Z(c; y, x)`;
* `RNatCell.centreCopy_hbundle`: for the uncut host and the code of its centre, the coefficients `root⁻¹ m_Z(c; y, x)`
  with `root = √d_B` (`hbundle` of `centreCopy_idem`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

section UnitExt

without_info_trees
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {Yb : Type} [Fintype Yb] [DecidableEq Yb]

/-- The value of a map at the unit, entrywise. -/
theorem fcol_apply_unit {X Z : Type} [Fintype X] [DecidableEq X] (η : Matrix X Unit ℂ)
    (f : Matrix (X × Z) (X × Unit) ℂ) (z : Z) (x : X) :
    fcol η f z () x () = (f * Matrix.of fun (p : X × Unit) (_ : Unit) => η p.1 ()) (x, z) () := by
  simp [fcol, blockAt, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The compressed unit is the compression of the frame unit. -/
theorem unitCol_eq_mul : R.unitCol = R.ιᴴ * Matrix.of fun (_ : F.Tup sort) (_ : Unit) => (1 : ℂ) := by
  ext i u
  simp [CodeFamily.SlotResolution.unitCol, Matrix.mulVec, Matrix.mul_apply, dotProduct, CodeFamily.frameUnit]

/-- **A compressed regular opened matrix at the unit of the reference** is the compression of the frame units placed
before its matrix of the last two slots at the unit. -/
theorem cmp_mul_unitCol {B : Matrix (F.Tup sort × Yb) (F.Tup sort × Unit) ℂ}
    {f : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Unit) ℂ} (hB : PairOpened sort B f)
    (rB : FrameBank.Regular (R := R) B) :
    FrameBank.cmp (R := R) B * (Matrix.of fun (p : Fin k × Unit) (_ : Unit) => R.unitCol p.1 ()) =
      R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (lastPairUnits F sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) *
        (f * Codes.BundleCodeReads.colA (F.Tup (lastTwo sort))) := by
  have hones : (Matrix.of fun (_ : F.Tup sort × Unit) (_ : Unit) => (1 : ℂ)) =
      (lastPairUnits F sort ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Codes.BundleCodeReads.colA (F.Tup (lastTwo sort)) := by
    have e := lastPairUnits_mul (F := F) sort (Matrix.of fun _ _ => (1 : ℂ))
    ext ⟨τ, u⟩ v
    have e' := congrFun (congrFun e τ) v
    simp only [placeLast, Matrix.of_apply] at e'
    rw [← e']
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Codes.BundleCodeReads.colA]
  have e1 : (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (Matrix.of fun (p : Fin k × Unit) (_ : Unit) => R.unitCol p.1 ()) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (Matrix.of fun (_ : F.Tup sort × Unit) (_ : Unit) => (1 : ℂ)) := by
    rw [unitCol_eq_mul]
    ext ⟨τ, u⟩ v
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have e2 : R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) = R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.one_mul]
  calc FrameBank.cmp (R := R) B * (Matrix.of fun (p : Fin k × Unit) (_ : Unit) => R.unitCol p.1 ())
      = R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (B * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          (Matrix.of fun (_ : F.Tup sort × Unit) (_ : Unit) => (1 : ℂ)) := by
        rw [FrameBank.cmp, Matrix.mul_assoc _ (R.ι ⊗ₖ _), e1]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ) * (B * ((lastPairUnits F sort ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          Codes.BundleCodeReads.colA (F.Tup (lastTwo sort)))) := by
        rw [rB, ← Matrix.mul_assoc, e2, hones]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc B, hB.mul_lastPairUnits]; simp only [Matrix.mul_assoc]

/-- **A product of five compressed matrices** is the compression of the product, when the right factors are regular
(two of them identities beside matrices of the letters). -/
theorem cmp_mul_five {A₁ A₂ A₃ A₄ A₅ A₆ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃] [Fintype A₄] [DecidableEq A₄] [Fintype A₅] [DecidableEq A₅] [Fintype A₆]
    [DecidableEq A₆] (c : ℂ) (M : Matrix (F.Tup sort × A₆) (F.Tup sort × A₅) ℂ) (G : Matrix A₅ A₄ ℂ)
    {L : Matrix (F.Tup sort × A₄) (F.Tup sort × A₃) ℂ} (H : Matrix A₃ A₂ ℂ)
    {Q : Matrix (F.Tup sort × A₂) (F.Tup sort × A₁) ℂ} (rL : FrameBank.Regular (R := R) L)
    (rQ : FrameBank.Regular (R := R) Q) :
    c • (FrameBank.cmp (R := R) M * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ G) * FrameBank.cmp (R := R) L *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ H) * FrameBank.cmp (R := R) Q) =
    FrameBank.cmp (R := R) (c • (M * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ G) * L *
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ H) * Q)) := by
  rw [← FrameBank.cmp_one_kron (R := R) G, ← FrameBank.cmp_one_kron (R := R) H,
    FrameBank.cmp_mul (FrameBank.regular_one_kron G), FrameBank.cmp_mul rL,
    FrameBank.cmp_mul (FrameBank.regular_one_kron H), FrameBank.cmp_mul rQ]
  simp only [FrameBank.cmp, Matrix.mul_smul, Matrix.smul_mul]

/-- **Two compressed regular opened maps from the unit commuting with the left multiplications of the reference are
equal when their matrices of the last two slots agree at the unit.** -/
theorem cmp_eq_of_pairOpened_unit {B₁ B₂ : Matrix (F.Tup sort × Yb) (F.Tup sort × Unit) ℂ}
    {f₁ f₂ : Matrix (F.Tup (lastTwo sort) × Yb) (F.Tup (lastTwo sort) × Unit) ℂ} (h₁ : PairOpened sort B₁ f₁)
    (h₂ : PairOpened sort B₂ f₂) (r₁ : FrameBank.Regular (R := R) B₁) (r₂ : FrameBank.Regular (R := R) B₂)
    (l₁ : LeftLin (F.compMulOf sort R.ι) (FrameBank.cmp (R := R) B₁))
    (l₂ : LeftLin (F.compMulOf sort R.ι) (FrameBank.cmp (R := R) B₂))
    (hf : f₁ * Codes.BundleCodeReads.colA (F.Tup (lastTwo sort)) =
      f₂ * Codes.BundleCodeReads.colA (F.Tup (lastTwo sort))) :
    FrameBank.cmp (R := R) B₁ = FrameBank.cmp (R := R) B₂ := by
  have laws := R.specialDaggerFrobenius
  rw [eq_sum_frobRight laws l₁, eq_sum_frobRight laws l₂]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have hu : fcol R.unitCol (FrameBank.cmp (R := R) B₁) z y = fcol R.unitCol (FrameBank.cmp (R := R) B₂) z y := by
    obtain ⟨⟩ := y
    ext x u
    obtain ⟨⟩ := u
    rw [fcol_apply_unit, fcol_apply_unit, cmp_mul_unitCol R h₁ r₁, cmp_mul_unitCol R h₂ r₂, hf]
  rw [hu]

end UnitExt

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

without_info_trees
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The pair of the values of two columns at the unit. -/
def colPairVec (ry rx : Y → X → ℂ) : Matrix ((X × Y) × (X × Y)) Unit ℂ :=
  Matrix.of fun q _ => diagColVec ry q.1 () * diagColVec rx q.2 ()

/-- **The opened tensor product of two columns at the unit is the multiplication map of their values.** -/
theorem ltensor_diagCol_colA (c : Matrix (Y × X) (X × Y) ℂ) (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1)
    (rx ry : Y → X → ℂ) :
    ltensorMat c (diagCol rx) * diagCol' ry * BundleCodeReads.colA X =
      jt (copyReg X) (unitaryPass c hc hc') Y * colPairVec ry rx := by
  ext ⟨t, y₁, y₂⟩ u
  rw [ltensor_diagCol_unit c hc hc' rx ry t y₁ y₂, Matrix.mul_apply]
  rfl

/-- **A column of placed states on the COPY pair algebra is the column map** of the states. -/
theorem placedPairColumn_eq_diagCol {σ : Type} [Fintype σ] [DecidableEq σ] {F : Frames.CodeFamily σ} {n : ℕ}
    (sort : Fin (n + 2) → σ)
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    {W : Type} [Fintype W] [DecidableEq W] (r : W → Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    placedPairColumn sort r = diagCol (fun z t => r z t ()) := by
  unfold placedPairColumn
  simp only [Record.frobeniusRightAction_frameMul_two (lastTwo sort) hlit]
  ext ⟨t, w⟩ ⟨t', u⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply,
    diagCol, Fintype.sum_prod_type, Matrix.one_apply]
  split_ifs with h <;> simp [h]

/-- The column map at the unit is the value of the column. -/
theorem diagCol_mul_colA (r : Y → X → ℂ) : diagCol r * BundleCodeReads.colA X = diagColVec r := by
  ext ⟨t, y⟩ u
  simp [diagCol, diagColVec, BundleCodeReads.colA, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The column map beside the empty word. -/
theorem one_kron_prodUnique_diagCol (r : Y → X → ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique Y Unit).symm) * diagCol r = diagCol' r := by
  ext ⟨t, y, ⟨⟩⟩ ⟨t', ⟨⟩⟩
  simp [diagCol, diagCol', Matrix.mul_apply, Matrix.kroneckerMap_apply, ofEquiv, Fintype.sum_prod_type,
    Matrix.one_apply]
  split_ifs with h <;> simp [h]

/-- A matrix followed by a bijection of coordinates is the bijection followed by the reindexed matrix. -/
theorem mul_one_kron_ofEquiv_symm {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)
    (N : Matrix (X × A) (X × A) ℂ) :
    N * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e.symm) =
      ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e.symm) * N.submatrix (Prod.map id e.symm) (Prod.map id e.symm) := by
  ext ⟨x, a⟩ ⟨x', b⟩
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, ofEquiv, Fintype.sum_prod_type, Matrix.one_apply,
    Equiv.eq_symm_apply]
  rw [Fintype.sum_eq_single x' (fun z hz => by simp [hz]), Fintype.sum_eq_single (e.symm b) (fun z hz => by
    have h : e z ≠ b := fun h => hz (by rw [← h, Equiv.symm_apply_apply])
    simp [h])]
  simp

/-- The pair of the values of two columns of an isometry is the tensor square of the isometry at the pair. -/
theorem colPairVec_eq {Kt : Type} [Fintype Kt] [DecidableEq Kt] (rI : Matrix (X × Y) Kt ℂ) (y x : Kt) :
    colPairVec (fun z t => rI (t, z) y) (fun z t => rI (t, z) x) =
      (rI ⊗ₖ rI) * Matrix.of fun (p : Kt × Kt) (_ : Unit) => if p = (y, x) then (1 : ℂ) else 0 := by
  ext q u
  simp [colPairVec, diagColVec, Matrix.mul_apply, Matrix.kroneckerMap_apply]

/-- The image of a product at a pair, read on the columns of the isometry. -/
theorem smul_mul_sel_eq {Kt : Type} [Fintype Kt] [DecidableEq Kt] (rI : Matrix (X × Y) Kt ℂ)
    (m : Matrix Kt (Kt × Kt) ℂ) (y x : Kt) (c₀ : ℂ) :
    c₀ • (rI * m * Matrix.of fun (p : Kt × Kt) (_ : Unit) => if p = (y, x) then (1 : ℂ) else 0) =
      ∑ c, (c₀ * m c (y, x)) • diagColVec (fun z t => rI (t, z) c) := by
  ext ⟨t, z⟩ u
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, diagColVec, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The product of two range columns through a cut product** (Lemma 15.17): if the reads `M' J` of the
cut product are `M J (E ⊗ E)`, the scaled reads `a' M' J` compress by the isometry `v` of the range of `E` to `m'`, then
`a M J` on the pair of the columns `y`, `x` of `v` is the combination of the columns with the coefficients
`(a / a') m'(c; y, x)`. -/
theorem mul_colPairVec_of_cut {Kt : Type} [Fintype Kt] [DecidableEq Kt] {M M' : Matrix (X × Y) (X × (Y × Y)) ℂ}
    {J : Matrix (X × (Y × Y)) ((X × Y) × (X × Y)) ℂ} {E : Matrix (X × Y) (X × Y) ℂ} {v : Matrix (X × Y) Kt ℂ}
    {m' : Matrix Kt (Kt × Kt) ℂ} {a a' : ℂ} (ha' : a' ≠ 0) (hcut : M' * J = M * J * (E ⊗ₖ E))
    (range : v * vᴴ = E) (iso : vᴴ * v = 1) (hE : E * (a' • (M' * J)) = a' • (M' * J))
    (hm' : m' = vᴴ * (a' • (M' * J)) * (v ⊗ₖ v)) (y x : Kt) :
    a • (M * (J * colPairVec (fun z t => v (t, z) y) (fun z t => v (t, z) x))) =
      ∑ c, (a / a' * m' c (y, x)) • diagColVec (fun z t => v (t, z) c) := by
  have hEv : E * v = v := by rw [← range, Matrix.mul_assoc, iso, Matrix.mul_one]
  have hv : v * m' = a' • (M' * J) * (v ⊗ₖ v) := by
    rw [hm', ← Matrix.mul_assoc, ← Matrix.mul_assoc, range, hE]
  have hvv : (E ⊗ₖ E) * (v ⊗ₖ v) = v ⊗ₖ v := by rw [← Matrix.mul_kronecker_mul, hEv]
  rw [colPairVec_eq, ← smul_mul_sel_eq, hv, hcut, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    div_mul_cancel₀ a ha', Matrix.mul_assoc (M * J), hvv]
  simp only [Matrix.mul_assoc]

/-- Regrouping a scaled product of five factors applied to a column. -/
theorem smul_mul_five_col {A B C D E F G : Type} [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    (c : ℂ) (M₁ : Matrix A B ℂ) (M₂ : Matrix B C ℂ) (M₃ : Matrix C D ℂ) (M₄ : Matrix D E ℂ) (M₅ : Matrix E F ℂ)
    (M₆ : Matrix F G ℂ) {M₅' : Matrix D F ℂ} (h : M₄ * M₅ = M₅') :
    c • (M₁ * M₂ * M₃ * M₄ * M₅) * M₆ = c • (M₁ * M₂ * (M₃ * M₅' * M₆)) := by
  rw [← h]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- A combination of column maps at the unit. -/
theorem sum_smul_diagCol_mul_colA {Kt : Type} [Fintype Kt] (κ : Kt → ℂ) (r : Kt → Y → X → ℂ) :
    (∑ c, κ c • diagCol (r c)) * BundleCodeReads.colA X = ∑ c, κ c • diagColVec (r c) := by
  rw [Matrix.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by rw [Matrix.smul_mul, diagCol_mul_colA]

namespace BundleCodeReads

/-- Reads with the same passage have the same multiplication map. -/
theorem J_eq_of_T (R R' : BundleCodeReads X Y) (hT : R'.T = R.T) : R'.J = R.J := by
  have hP : R'.PT = R.PT := by simp only [PT, unitaryPass, hT]
  simp only [J, hP]

/-- The multiplication map of reads with a given passage. -/
theorem J_eq_jt (R : BundleCodeReads X Y) {c : Matrix (Y × X) (X × Y) ℂ} (hT : R.T = c) (hc : c * cᴴ = 1)
    (hc' : cᴴ * c = 1) : R.J = jt (copyReg X) (unitaryPass c hc hc') Y := by
  subst hT
  rfl

/-- **A product of reads cut by the projection of a second reads on both inputs**: if `M' = M Q` with `Q` the left
tensor rule of `E'` after its right tensor rule, then `M' J = M J (E' ⊗ E')`. -/
theorem M_J_of_cut (R R' : BundleCodeReads X Y) (hT : R'.T = R.T)
    (hM : R'.M = R.M * (ltensorMat R'.T R'.E * rtensorMat R'.E Y)) :
    R'.M * R'.J = R.M * R.J * (R'.E ⊗ₖ R'.E) := by
  have hJ := J_eq_of_T R R' hT
  rw [hM]
  simp only [Matrix.mul_assoc]
  rw [R'.rt_E_J, ← Matrix.mul_assoc (ltensorMat _ _), R'.lt_E_J, hJ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end BundleCodeReads

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

without_info_trees
variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

omit [Fintype Y] [Fintype Z] in
/-- The realization on the opened words is linear in the transported matrix. -/
theorem recordWordRealizeMatAt_sum_smul [Fintype Y] [Fintype Z] (eu : WordIdx Rr.letterDim u ≃ Y)
    (ev : WordIdx Rr.letterDim v ≃ Z) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (f : ι → Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    recordWordRealizeMatAt C eu ev (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • recordWordRealizeMatAt C eu ev (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := indMat_smul_left m' R.unitCol C.K 0 (0 : Matrix (Fin k × Z) (Fin k × Y) ℂ)
    simp only [zero_smul] at h0
    simp only [Finset.sum_empty, recordWordRealizeMatAt, RefChain.realizeMat, h0, Matrix.mul_zero, Matrix.zero_mul]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    unfold recordWordRealizeMatAt RefChain.realizeMat
    rw [indMat_add_left, indMat_smul_left, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The realization over `L` of a combination with coefficients in `L`** is the combination of the realizations. -/
theorem recordWordRealizeAtL_sum_smul {ι : Type} [Fintype ι] (eu : WordIdx Rr.letterDim u ≃ Y)
    (ev : WordIdx Rr.letterDim v ≃ Z) (κ : ι → L.K) {f : ι → Matrix (Fin k × Z) (Fin k × Y) ℂ}
    (hf : ∀ i, MatOverL L (f i)) (hs : MatOverL L (∑ i, L.complexEmbedding (κ i) • f i)) :
    recordWordRealizeAtL laws C hm eu ev hK hu hs = ∑ i, κ i • recordWordRealizeAtL laws C hm eu ev hK hu (hf i) := by
  have hX : (∑ i, κ i • atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eu ev hK hu (hf i))).map
      L.complexEmbedding = recordWordRealizeMatAt C eu ev (∑ i, L.complexEmbedding (κ i) • f i) := by
    rw [recordWordRealizeMatAt_sum_smul]
    simp only [← atUnit_recordWordRealizeAtL laws C hm eu ev hK hu (hf _)]
    ext p q
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  rw [recordWordRealizeAtL_eq laws C hm eu ev hK hu hs _ hX]
  refine (map_sum (leftExtendL (R := Rr) laws) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [(leftExtendL (R := Rr) laws).map_smul]
  exact congrArg (κ i • ·) (Rr.eq_leftExtend_atUnit laws (Rr.leftLinear_leftExtend laws _)).symm

/-- A matrix over `L` scaled by the value of an element of `L` is over `L`. -/
theorem matOverL_smul_emb {A B : Type} (c : L.K) {M : Matrix A B ℂ} (hM : MatOverL L M) :
    MatOverL L (L.complexEmbedding c • M) := fun i j => by
  obtain ⟨t, ht⟩ := hM i j
  exact ⟨c * t, by rw [map_mul, ht]; rfl⟩

/-- The matrix of a bijection is over `L`. -/
theorem matOverL_ofEquiv {A : Type} (e : A ≃ Y) : MatOverL L (SymPlGH.OrderedCoordinateMatrix.ofEquiv e) :=
  MatOverL.of_zero_one fun i j => by
    unfold SymPlGH.OrderedCoordinateMatrix.ofEquiv
    simp only [Matrix.of_apply]
    split_ifs <;> simp

end SymPlGH.Evaluation.Odd.Record.RecordDatum

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.CentresOneY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

section Whole

without_info_trees
variable {U : Detectors.Alpha.AWords (LObjY)}

/-- The passage of the reads of a code on a word is the passage of the frame of the last two slots past the base
word. -/
theorem reads_T_eq {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) :
    K.reads.T = S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) (Fine.lastTwo Y.O.sort) :=
  rfl

/-- The projection of the realized code of a cell word is the read idempotent `E`. -/
theorem code_P_eq {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) : K.code.P = K.reads.E :=
  rfl

/-- The multiplication of the realized code of a cell word is `a • (M J)` from the reads. -/
theorem code_m_eq {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) : K.code.m = K.a • (K.reads.M * K.reads.J) :=
  rfl

/-- The multiplication of the range code of a cell word is the multiplication of the code
    conjugated by the range isometry. -/
theorem codeR_m_eq {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) : K.codeR.m = K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso) :=
  rfl

/-- The isometry onto the range of the projection of a code, on the pairs of a tuple and a coordinate. -/
def rangeIsoT {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) :
    Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U)) K.codeR.H ℂ :=
  K.rangeIso

/-- The range vectors of a code at the labels of the last two slots, a column of states indexed by the base word. -/
abbrev rangeStates {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) (a : K.codeR.H) :
    Fine.wordTy (YB) ((CBaseY) U) → Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) Unit ℂ :=
  fun z => Matrix.of fun t _ => rangeIsoT Y K (t, z) a

/-- **The bundle column is the compression of the column of the placed range vectors.** -/
theorem centreCol_eq_cmp {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) (a : K.codeR.H) :
    centreCol Y K a = FrameBank.cmp (R := Y.O.res) (Fine.placedColumn Y.O.sort (rangeStates Y K a)) := by
  have hv : ∀ z, centreColVec Y K a z = Y.O.res.ιᴴ * Fine.placeLast Y.O.sort (rangeStates Y K a z) := fun z => by
    unfold centreColVec
    congr 1
    ext τ v
    simp [Fine.placeLast, Fine.cellTup_eq_lastPart, rangeIsoT]
  rw [Fine.cmp_placedColumn Y.O.sort Y.O.res]
  unfold centreCol
  simp_rw [hv]
  show (∑ y : Unit, _) = _
  rw [Fintype.sum_unique]
  rfl

without_info_trees
variable {eH : U ⟶ U} {m₀ : U ⊗ U ⟶ U} {uH : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  (KH : CellWordCode Y U eH m₀ uH) {eZ : U ⟶ U} {muZ : U ⊗ U ⟶ U}
  {uZ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (KZ : CellWordCode Y U eZ muZ uZ)

include KH in
/-- **The product of the reads of a code whose product is a product cut on both inputs** by its projection: for
`μ_Z = (e_Z ⊗ e_Z) m₀`, the product of the reads of `μ_Z` is that of `m₀` after the tensor rules of the reading of
`e_Z`. -/
theorem reads_M_cut (hZm : muZ = (eZ ⊗ₘ eZ) ≫ m₀) :
    KZ.reads.M = KH.reads.M * (ltensorMat KZ.reads.T KZ.reads.E * rtensorMat KZ.reads.E _) := by
  have hc := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (actual_tensorHom_cell Y (CellWordCode.he KZ) (CellWordCode.he KZ)) (CellWordCode.hmu KH)
  have hm : (CRY) muZ = (CRY) m₀ * (CRY) (eZ ⊗ₘ eZ) := (congrArg (CRY) hZm).trans hc
  have ht := cellLastReadY_tensorHom Y (CellWordCode.he KZ) (CellWordCode.he KZ)
  refine (CellWordCode.reads_M KZ).trans ?_
  refine (congrArg (· * _) hm).trans ?_
  refine (Matrix.mul_assoc _ _ _).trans ?_
  refine (congrArg ((CRY) m₀ * ·) (mul_one_kron_ofEquiv_symm _ _)).trans ?_
  refine (Matrix.mul_assoc _ _ _).symm.trans ?_
  refine (congrArg (· * _) (CellWordCode.reads_M KH).symm).trans ?_
  exact congrArg (KH.reads.M * ·) ht

/-- The comparison of a scalar multiple is the scalar multiple of the comparison. -/
theorem cmp_smul_cell {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] (c : ℂ)
    (M : Matrix (S.outer.Tup Y.O.sort × Yb) (S.outer.Tup Y.O.sort × Ya) ℂ) :
    FrameBank.cmp (R := Y.O.res) (c • M) = c • FrameBank.cmp (R := Y.O.res) M := by
  simp only [FrameBank.cmp, Matrix.mul_smul, Matrix.smul_mul]

/-- Regular maps are closed under scalar multiplication. -/
theorem regular_smul_cell {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] (c : ℂ)
    {M : Matrix (S.outer.Tup Y.O.sort × Yb) (S.outer.Tup Y.O.sort × Ya) ℂ} (hM : FrameBank.Regular (R := Y.O.res) M) :
    FrameBank.Regular (R := Y.O.res) (c • M) := by
  unfold FrameBank.Regular at *
  rw [Matrix.smul_mul, hM, Matrix.mul_smul]

/-- Regular maps are closed under finite sums. -/
theorem regular_sum_cell {Ya Yb ι : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype ι]
    {M : ι → Matrix (S.outer.Tup Y.O.sort × Yb) (S.outer.Tup Y.O.sort × Ya) ℂ}
    (hM : ∀ i, FrameBank.Regular (R := Y.O.res) (M i)) : FrameBank.Regular (R := Y.O.res) (∑ i, M i) := by
  unfold FrameBank.Regular at *
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hM i

/-- Left linear maps are closed under scalar multiplication. -/
theorem leftLin_smul_cell {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] (c : ℂ)
    {f : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Ya) ℂ} (hf : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) f) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (c • f) := by
  intro a
  rw [Matrix.smul_mul, Matrix.mul_smul, hf a]

/-- **The bundle column on the unit coordinates**: the compression of the column of the placed range vectors. -/
def colU {e : U ⟶ U} {mu : U ⊗ U ⟶ U} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (K : CellWordCode Y U e mu u) (a : K.codeR.H) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) (Fin Y.O.k × Unit) ℂ :=
  FrameBank.cmp (R := Y.O.res) (Fine.placedColumn Y.O.sort (rangeStates Y K a))

set_option maxHeartbeats 3000000 in
/-- **The transported product of two bundle columns** (Lemma 15.17): for a code `K_H` with product
`m₀` and a code `K_Z` whose product is `m₀` cut on both inputs by its projection, the transport of `m₀` after the
left tensor rule of the column of `x` and the column of `y`, scaled by `a_H`, is the combination of the columns of
`K_Z` with the coefficients `(a_H / a_Z) m_Z(c; y, x)` of the product of its range code. -/
theorem colU_mul_whole (hZm : muZ = (eZ ⊗ₘ eZ) ≫ m₀) (x y : KZ.codeR.H) :
    KH.a • ((CTY) m₀ * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (cellAppendEquiv Y U U).symm) *
      openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
        (colU Y KZ x) *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
      colU Y KZ y) =
    ∑ c, (KH.a / KZ.a * KZ.codeR.m c (y, x)) • colU Y KZ c := by
  obtain ⟨Mb, -, rMb, hpo, -, hCT⟩ := exists_cellTransport_whole Y (CellWordCode.hmu KH)
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block (cellLastTwo_ne Y) e i
  have rP : ∀ a, FrameBank.Regular (R := Y.O.res) (Fine.placedColumn Y.O.sort (rangeStates Y KZ a)) :=
    fun a => Fine.regular_placedColumn Y.O.sort Y.O.res _
  have pP : ∀ a, Fine.PairOpened Y.O.sort (Fine.placedColumn Y.O.sort (rangeStates Y KZ a))
      (diagCol (fun z t => rangeIsoT Y KZ (t, z) a)) := fun a =>
    (placedPairColumn_eq_diagCol Y.O.sort hlit (rangeStates Y KZ a)) ▸ Fine.pairOpened_placedColumn Y.O.sort _
  have hcomm := Y.O.res.comm (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have hlt : openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort
      Y.O.res.ι) (colU Y KZ x) =
      FrameBank.cmp (R := Y.O.res) (ltensorMat (S.outer.framePassage (Fine.wordCar (PcY)
        (wireBase Y ((AlphY).rword U))) Y.O.sort) (Fine.placedColumn Y.O.sort (rangeStates Y KZ x))) := by
    unfold colU
    rw [← ltensorMat_eq_openWhiskerLeft]
    exact FrameBank.cmp_ltensor (R := Y.O.res) _ hcomm (rP x)
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have lC : ∀ a, LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (colU Y KZ a) := fun a => by
    rw [colU, ← centreCol_eq_cmp]
    exact centreCol_leftLin Y KZ a
  have hL : KH.a • ((CTY) m₀ * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (cellAppendEquiv Y U U).symm) *
      openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
        (colU Y KZ x) *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
      colU Y KZ y) = FrameBank.cmp (R := Y.O.res) (KH.a • (Mb *
        ((1 : Matrix (S.outer.Tup Y.O.sort) (S.outer.Tup Y.O.sort) ℂ) ⊗ₖ ofEquiv (cellAppendEquiv Y U U).symm) *
        ltensorMat (S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort)
          (Fine.placedColumn Y.O.sort (rangeStates Y KZ x)) *
        ((1 : Matrix (S.outer.Tup Y.O.sort) (S.outer.Tup Y.O.sort) ℂ) ⊗ₖ
          ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
        Fine.placedColumn Y.O.sort (rangeStates Y KZ y))) := by
    have e1 := congrArg (fun A => KH.a • (A *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (cellAppendEquiv Y U U).symm) *
      openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
        (colU Y KZ x) *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
      colU Y KZ y)) hCT
    have e2 := congrArg (fun B => KH.a • (FrameBank.cmp (R := Y.O.res) Mb *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (cellAppendEquiv Y U U).symm) * B *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
      colU Y KZ y)) hlt
    exact (e1.trans e2).trans
      (Fine.cmp_mul_five Y.O.res KH.a Mb _ _ (FrameBank.regular_ltensor _ hcomm (rP x)) (rP y))
  have hR : ∑ c, (KH.a / KZ.a * KZ.codeR.m c (y, x)) • colU Y KZ c = FrameBank.cmp (R := Y.O.res)
      (∑ c, (KH.a / KZ.a * KZ.codeR.m c (y, x)) • Fine.placedColumn Y.O.sort (rangeStates Y KZ c)) := by
    simp only [colU, FrameBank.cmp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have lR : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι)
      (∑ c, (KH.a / KZ.a * KZ.codeR.m c (y, x)) • colU Y KZ c) :=
    leftLin_sum _ _ fun c _ => leftLin_smul_cell Y _ (lC c)
  rw [hL, hR]
  rw [hR] at lR
  have lL : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (FrameBank.cmp (R := Y.O.res) (KH.a • (Mb *
        ((1 : Matrix (S.outer.Tup Y.O.sort) (S.outer.Tup Y.O.sort) ℂ) ⊗ₖ ofEquiv (cellAppendEquiv Y U U).symm) *
        ltensorMat (S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort)
          (Fine.placedColumn Y.O.sort (rangeStates Y KZ x)) *
        ((1 : Matrix (S.outer.Tup Y.O.sort) (S.outer.Tup Y.O.sort) ℂ) ⊗ₖ
          ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
        Fine.placedColumn Y.O.sort (rangeStates Y KZ y)))) := by
    rw [← hL]
    exact leftLin_smul_cell Y KH.a (leftLin_mul (lC y) (leftLin_mul (leftLin_one_kron _ _)
      (leftLin_mul (leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2 (Y.O.res.compPass_mul' _)
        (lC x)) (leftLin_mul (leftLin_one_kron _ _) (realNat_leftLin Y (CellWordCode.hmu KH))))))
  refine Fine.cmp_eq_of_pairOpened_unit Y.O.res (f₁ := KH.a • ((CRY) m₀ *
      ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        ofEquiv (cellAppendEquiv Y U U).symm) *
      ltensorMat (S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) (Fine.lastTwo Y.O.sort))
        (diagCol (fun z t => rangeIsoT Y KZ (t, z) x)) *
      ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
          ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm) *
      diagCol (fun z t => rangeIsoT Y KZ (t, z) y)))
    (f₂ := ∑ c, (KH.a / KZ.a * KZ.codeR.m c (y, x)) • diagCol (fun z t => rangeIsoT Y KZ (t, z) c))
    ?_ ?_ ?_ ?_ lL lR ?_
  · exact ((pP y).mul ((Fine.pairOpened_one_kron _ Y.O.sort).mul
      ((Fine.PairOpened.ltensor _ (pP x)).mul ((Fine.pairOpened_one_kron _ Y.O.sort).mul hpo)))).smul KH.a
  · exact Fine.PairOpened.sum Finset.univ fun c _ => (pP c).smul _
  · exact regular_smul_cell Y KH.a (FrameBank.regular_mul (rP y) (FrameBank.regular_mul
      (FrameBank.regular_one_kron _) (FrameBank.regular_mul (FrameBank.regular_ltensor _ hcomm (rP x))
        (FrameBank.regular_mul (FrameBank.regular_one_kron _) rMb))))
  · exact regular_sum_cell Y fun c => regular_smul_cell Y _ (rP c)
  · have hD := one_kron_prodUnique_diagCol (X := S.outer.Tup (Fine.lastTwo Y.O.sort))
      (Y := Fine.wordTy (YB) ((CBaseY) U)) (fun z t => rangeIsoT Y KZ (t, z) y)
    have hc : S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) (Fine.lastTwo Y.O.sort) *
        (S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) (Fine.lastTwo Y.O.sort))ᴴ = 1 :=
      by rw [← reads_T_eq Y KH]; exact KH.reads.T_unitary
    have hc' : (S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) (Fine.lastTwo Y.O.sort))ᴴ *
        S.outer.framePassage (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) (Fine.lastTwo Y.O.sort) = 1 :=
      by rw [← reads_T_eq Y KH]; exact KH.reads.T_unitary'
    have hJ := ltensor_diagCol_colA (X := S.outer.Tup (Fine.lastTwo Y.O.sort))
      (Y := Fine.wordTy (YB) ((CBaseY) U)) _ hc hc'
      (fun z t => rangeIsoT Y KZ (t, z) x) (fun z t => rangeIsoT Y KZ (t, z) y)
    have hJeq := BundleCodeReads.J_eq_jt KH.reads (reads_T_eq Y KH) hc hc'
    have hT := (reads_T_eq Y KZ).trans (reads_T_eq Y KH).symm
    have hJZ := BundleCodeReads.J_eq_of_T KH.reads KZ.reads hT
    have hcut := BundleCodeReads.M_J_of_cut KH.reads KZ.reads hT (reads_M_cut Y KH KZ hZm)
    rw [hJZ] at hcut
    have hE : KZ.reads.E * (KZ.a • (KZ.reads.M * KH.reads.J)) = KZ.a • (KZ.reads.M * KH.reads.J) := by
      have h := KZ.code.supp.output
      rwa [code_P_eq, code_m_eq, hJZ] at h
    have hm : KZ.codeR.m = (rangeIsoT Y KZ)ᴴ * (KZ.a • (KZ.reads.M * KH.reads.J)) *
        (rangeIsoT Y KZ ⊗ₖ rangeIsoT Y KZ) := by
      rw [codeR_m_eq, code_m_eq, hJZ]
      rfl
    have hr : rangeIsoT Y KZ * (rangeIsoT Y KZ)ᴴ = KZ.reads.E := KZ.rangeIso_range.trans (code_P_eq Y KZ)
    have hi : (rangeIsoT Y KZ)ᴴ * rangeIsoT Y KZ = 1 := KZ.rangeIso_iso
    have hfin := mul_colPairVec_of_cut (X := S.outer.Tup (Fine.lastTwo Y.O.sort))
      (Y := Fine.wordTy (YB) ((CBaseY) U)) (Kt := KZ.codeR.H) (a := KH.a)
      (left_ne_zero_of_mul_eq_one KZ.hab) hcut hr hi hE hm y x
    refine (smul_mul_five_col KH.a _ _ _ _ _ _ hD).trans ?_
    rw [hJ, ← hJeq, ← CellWordCode.reads_M KH]
    exact hfin.trans (sum_smul_diagCol_mul_colA _ _).symm

end Whole

section Realized


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.cw

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {U : Detectors.Alpha.AWords (LObjY)}
  {eH : U ⟶ U} {m₀ : U ⊗ U ⟶ U} {uH : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  (KH : CellWordCode Y U eH m₀ uH) {eZ : U ⟶ U} {muZ : U ⊗ U ⟶ U}
  {uZ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (KZ : CellWordCode Y U eZ muZ uZ)

/-- **The product of the host carries two realized bundle columns to a combination of the columns**
(Lemma 15.17; `hbundle` of `centreCopy_idem`): for a code `K_H` with product `m₀`, the columns of a code `K_Z` whose
product is `m₀` cut on both inputs, `mul ∘ (1_w ⊗ F(col x)) ∘ F(col y) = Σ_c (a_H / a_Z) m_Z(c; y, x) F(col c)`. -/
theorem cellHostMul_centreCol (hZm : muZ = (eZ ⊗ₘ eZ) ≫ m₀)
    (hcol : ∀ a, MatOverL X.L (centreCol Y KZ a)) (mL : KZ.codeR.H → KZ.codeR.H → KZ.codeR.H → X.L.K)
    (hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = KZ.codeR.m j (h, h₂)) (x y : KZ.codeR.H) :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO KH)
      (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E U))
          (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y KZ x) (hcol x)))
        (RecordDatum.ocast (Rn) (List.append_nil []).symm (List.append_nil (cellWord Y N R' X E U)).symm
          (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y KZ y) (hcol y)))) =
      ∑ c, (X.ι KH.a_field.choose * (X.ι KZ.a_field.choose)⁻¹ * mL c y x) •
        realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y KZ c) (hcol c) := by
  have hcc : ∀ a, centreCol Y KZ a = colU Y KZ a := fun a => centreCol_eq_cmp Y KZ a
  have hcU : ∀ a, MatOverL X.L (colU Y KZ a) := fun a => hcc a ▸ hcol a
  have lC : ∀ a, LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (colU Y KZ a) := fun a => by
    rw [← hcc]
    exact centreCol_leftLin Y KZ a
  have hF : ∀ a, realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y KZ a) (hcol a) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (wireEquiv Y N R' X E [])
        (cellWordEquiv Y N R' X E U) hK (oldUnitCol_overL Y N R' X hO) (hcU a) := fun a =>
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
      rfl rfl (hcc a) (hcol a) (hcU a)
  simp only [hF]
  have hcT := compPass_wireBase_overL Y N R' X E hK ((AlphY).rword U)
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have hcu' := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R'
    ((X.adjoinWireWordCarrier R' E false (((AlphY).rword U).map (cw))).ofEquiv
      (wireEquiv Y N R' X E ((AlphY).rword U)).symm)
  have hG := leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2 (Y.O.res.compPass_mul' _) (lC x)
  have hN := leftLin_openWhiskerLeft (Cfc).laws hcu'.1 hcu'.2
    (fun y' v x₀ y'' y₀ => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R' _ y' v x₀ y₀ y'')
    ((Cfc).leftLin_realizeMat (colU Y KZ x))
  have hG' := RecordDatum.openWhiskerLeft_overL X.conj X.hconj hcT (hcU x)
  have hT := RecordDatum.oid_otensor_recordWordRealizeAtL (RLaws) (Cfc) (wireEquiv Y N R' X E [])
    (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (wordPassAt_wireWord Y N R' X E (RLaws) ((AlphY).rword U))
    (chainK_pass_wireWord Y N R' X E ((AlphY).rword U)) hcu.2 hcu'.1 (lC x) hG hN (hcU x) hG'
  have hco : RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (wireEquiv Y N R' X E []) =
      ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) (List.append_nil (cellWord Y N R' X E U)))).trans
        (cellWordEquiv Y N R' X E U)).trans (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm := by
    refine Equiv.ext fun z => Prod.ext ?_ (Subsingleton.elim (α := Unit) _ _)
    have h := appendEquiv_append_nil (Rn).letterDim (cellWord Y N R' X E U)
      (cast (congrArg (WordIdx (Rn).letterDim) (List.append_nil (cellWord Y N R' X E U))) z)
    rw [cast_cast, cast_eq] at h
    exact congrArg (cellWordEquiv Y N R' X E U) h
  have hO2 : MatOverL X.L (openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
      Y.O.sort Y.O.res.ι) (colU Y KZ x) * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodUnique (Fine.wordTy (YB) ((CBaseY) U)) Unit).symm)) :=
    hG'.mul (MatOverL.one.kron (RecordDatum.matOverL_ofEquiv _))
  have hT2 := (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO)
    (ev := RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)) hco rfl rfl hG' hG').trans
    (RecordDatum.recordWordRealizeAtL_mul_ofEquiv (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) _ _ _ hG' hO2).symm
  have hC := RecordDatum.ocast_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (List.append_nil []).symm (List.append_nil (cellWord Y N R' X E U)).symm
    (wireEquiv Y N R' X E []) (cellWordEquiv Y N R' X E U) (hcU y)
  refine (congrArg (fun A => RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO KH)
    (RecordDatum.ocomp (RLaws) A _)) (hT.trans hT2)).trans ?_
  refine (congrArg (fun B => RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO KH)
    (RecordDatum.ocomp (RLaws) _ B)) hC).trans ?_
  refine (congrArg (RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO KH))
    (RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) _ _ _ hK
      (oldUnitCol_overL Y N R' X hO) (lC y) (leftLin_mul (leftLin_one_kron _ _) hG) (hcU y) hO2
      (hO2.mul (hcU y)))).trans ?_
  have hM1 : MatOverL X.L ((CTY) m₀ * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      ofEquiv (cellAppendEquiv Y U U).symm)) :=
    (realNat_overL Y N R' X hO (CellWordCode.hmu KH)).mul (MatOverL.one.kron (RecordDatum.matOverL_ofEquiv _))
  have hM : cellHostMul Y N R' X E hK hO KH = X.ι KH.a_field.choose • RecordDatum.recordWordRealizeAtL (RLaws) (Cfc)
      (realize_hm N R' X E) (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U))
      (cellWordEquiv Y N R' X E U) hK (oldUnitCol_overL Y N R' X hO) hM1 :=
    congrArg (X.ι KH.a_field.choose • ·) (RecordDatum.recordWordRealizeAtL_mul_ofEquiv (RLaws) (Cfc)
      (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO) _ _ (cellAppendEquiv Y U U).symm
      (realNat_overL Y N R' X hO (CellWordCode.hmu KH)) hM1).symm
  have h3 := hM1.mul (hO2.mul (hcU y))
  refine (congrArg (fun T => RecordDatum.ocomp (RLaws) T _) hM).trans ?_
  refine (ocomp_smul_left (laws := RLaws) _ _ _).trans ?_
  refine (congrArg (X.ι KH.a_field.choose • ·) (RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc)
    (realize_hm N R' X E) _ _ _ hK (oldUnitCol_overL Y N R' X hO)
    (leftLin_mul (lC y) (leftLin_mul (leftLin_one_kron _ _) hG))
    (leftLin_mul (leftLin_one_kron _ _) (realNat_leftLin Y (CellWordCode.hmu KH))) (hO2.mul (hcU y)) hM1 h3)).trans ?_
  refine (RecordDatum.recordWordRealizeAtL_smul (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) _ _ (X.ι KH.a_field.choose) h3 (RecordDatum.matOverL_smul_emb _ h3)).symm.trans ?_
  have hS : MatOverL X.L (∑ c, X.L.complexEmbedding (X.ι KH.a_field.choose * (X.ι KZ.a_field.choose)⁻¹ * mL c y x) •
      colU Y KZ c) := MatOverL.sum _ fun c _ => RecordDatum.matOverL_smul_emb _ (hcU c)
  refine Eq.trans ?_ (RecordDatum.recordWordRealizeAtL_sum_smul (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) _ _ _ hcU hS)
  refine RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (Equiv.ext fun _ => rfl) rfl ?_ _ _
  have ea : X.L.complexEmbedding (X.ι KH.a_field.choose) = KH.a := (X.hι _).trans KH.a_field.choose_spec.2
  have ez : X.L.complexEmbedding (X.ι KZ.a_field.choose) = KZ.a := (X.hι _).trans KZ.a_field.choose_spec.2
  have hw := colU_mul_whole Y KH KZ hZm x y
  simp only [map_mul, map_inv₀, ea, ez, hmL]
  refine Eq.trans ?_ (hw.trans ?_)
  · simp only [Matrix.mul_assoc]
  · simp only [div_eq_mul_inv]

set_option maxHeartbeats 5000000 in
/-- **The product of the host of the cell carries two realized bundle columns of the centre to the columns with the
coefficients of the product of the centre divided by `√d_B`** (`hbundle` of `centreCopy_idem`,
Lemma 15.17): the uncut host (`wholeHostCode`) and the code of its centre (`zWordCode`), whose product is the unscaled
host product between the centre projections, closed by `VacuumPassage.centreMul₀_eq`; the scale of the centre code is
`√d_B` times the scale of the host. -/
theorem centreCopy_hbundle {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (root : X.L.K)
    (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ))
    (mL : (zWordCode Y).codeR.H → (zWordCode Y).codeR.H → (zWordCode Y).codeR.H → X.L.K)
    (hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = (zWordCode Y).codeR.m j (h, h₂)) (x y : (zWordCode Y).codeR.H) :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO (wholeHostCode Y))
      (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E _))
          (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword _) (centreCol Y (zWordCode Y) x) (hF.col x)))
        (RecordDatum.ocast (Rn) (List.append_nil []).symm (List.append_nil (cellWord Y N R' X E _)).symm
          (realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword _) (centreCol Y (zWordCode Y) y) (hF.col y)))) =
      ∑ c, (root⁻¹ * mL c y x) •
        realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword _) (centreCol Y (zWordCode Y) c) (hF.col c) := by
  have hk := left_ne_zero_of_mul_eq_one (hostScale_ab Y)
  have h := cellHostMul_centreCol Y N R' X E hK hO (wholeHostCode Y) (zWordCode Y) ?_ hF.col mL hmL x y
  · refine h.trans (Finset.sum_congr rfl fun c _ => ?_)
    congr 1
    apply X.L.complexEmbedding.injective
    have ea : X.L.complexEmbedding (X.ι (wholeHostCode Y).a_field.choose) = hostScaleA Y :=
      (X.hι _).trans (wholeHostCode Y).a_field.choose_spec.2
    have ez : X.L.complexEmbedding (X.ι (zWordCode Y).a_field.choose) =
        ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ) * hostScaleA Y :=
      (X.hι _).trans (zWordCode Y).a_field.choose_spec.2
    have hd : ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < (hostDB Y : ℝ) := Nat.cast_pos.mpr (CentresOneY).dB_pos
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    simp only [map_mul, map_inv₀, ea, ez, hroot]
    field_simp
    exact mul_div_cancel_left₀ _ hk
  · have he := cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    have hc := VacuumPassage.centreMul₀_eq _ hk (cellHost_mul_eq Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    dsimp only [zCodeProj, zCodeMul, CellWordCode.projOf, CellWordCode.mulOf]
    rw [he]
    exact hc

end Realized


end SymPlGH.Evaluation.Odd.Record.RNatCell
