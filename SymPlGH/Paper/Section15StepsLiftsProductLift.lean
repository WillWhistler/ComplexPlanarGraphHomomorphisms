module

public import SymPlGH.Paper.Section15StepsLiftsProduct

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2): the identification of the lift of a juxtaposition

For a juxtaposition `X'' = X ⊗ X'` of objects of grade zero (by the unitary `j`) and lifts `Y`, `Y'`, `Y''` of the
three objects at a place, the lift of `j` into the product of the lifts over `𝒩` is the unitary
`U : X''^♮ → X^♮ ⊗_𝒩 X'^♮` of (L2).

* `passageBlock_conjC`, `successiveCablePassage_conjC`: passages read through a coisometry `C`.
* `liftHost_juxt`: the passage of the juxtaposition through the host, `D_Π (j ⊗ 1) = (1 ⊗ j) D_{X''}`.
* `prodLift`: the map `U`, the lift of `j`, with `prodLift_phi`, `prodLift_psi`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Conj

variable {Tp Sp W W' : Type} [Fintype Tp] [DecidableEq Tp] [Fintype Sp] [DecidableEq Sp] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W']

theorem passageBlock_conjC (A : Matrix Sp Tp ℂ) (c : Matrix (Tp × W) (W × Tp) ℂ) (B : Matrix Tp Sp ℂ) (y x : W) :
    passageBlock ((A ⊗ₖ (1 : Matrix W W ℂ)) * c * ((1 : Matrix W W ℂ) ⊗ₖ B)) y x = A * passageBlock c y x * B := by
  ext s s'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]

/-- **Passages read through a coisometry compose**: `C C^* = 1` gives
`(C^* ⊗ 1) c (1 ⊗ C)` after `(C^* ⊗ 1) c' (1 ⊗ C)` equal to `(C^* ⊗ 1)` (`c` after `c'`) `(1 ⊗ C)`. -/
theorem successiveCablePassage_conjC (C : Matrix Tp Sp ℂ) (hC : C * Cᴴ = 1) (c : Matrix (Tp × W) (W × Tp) ℂ)
    (c' : Matrix (Tp × W') (W' × Tp) ℂ) :
    successiveCablePassage ((Cᴴ ⊗ₖ (1 : Matrix W W ℂ)) * c * ((1 : Matrix W W ℂ) ⊗ₖ C))
        ((Cᴴ ⊗ₖ (1 : Matrix W' W' ℂ)) * c' * ((1 : Matrix W' W' ℂ) ⊗ₖ C)) =
      (Cᴴ ⊗ₖ (1 : Matrix (W × W') (W × W') ℂ)) * successiveCablePassage c c' *
        ((1 : Matrix (W × W') (W × W') ℂ) ⊗ₖ C) := by
  refine passageBlock_ext_obj fun ⟨y, y'⟩ ⟨x, x'⟩ => ?_
  rw [passageBlock_conjC, passageBlock_successiveCablePassage, passageBlock_successiveCablePassage,
    passageBlock_conjC, passageBlock_conjC]
  calc Cᴴ * passageBlock c y x * C * (Cᴴ * passageBlock c' y' x' * C)
      = Cᴴ * passageBlock c y x * (C * Cᴴ) * passageBlock c' y' x' * C := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Conj

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The passages of `X''` are those of the juxtaposition of `X` and `X'`, by `j`**: `j` is unitary and
`c_{X'', T⁺} = (1 ⊗ j^*) (c_X ⊗ 1)(1 ⊗ c_{X'}) (j ⊗ 1)` for every string `T`. -/
def JuxtPass {Xo Xo' Xo'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo'']
  (cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
  (cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
  (cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ)
  
    (j : Matrix (Xo × Xo') Xo'' ℂ) : Prop :=
  jᴴ * j = 1 ∧ j * jᴴ = 1 ∧ ∀ T : List Bool,
    cX'' T = (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))
      (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ) ⊗ₖ jᴴ *
      successiveCablePassage (cX T) (cX' T) * (j ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort ×
        strType q (padded T)) (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) ℂ))

theorem IsJuxt.juxtPass {X X' X'' : GradeZeroRange M d sort pc FP} {j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ}
    (hj : IsJuxt X X' X'' j) : JuxtPass X.pass X'.pass X''.pass j :=
  ⟨hj.1, hj.2.1, fun T => GradeZeroRange.pass_juxt hj T⟩

/-- **The passage of a juxtaposition through the host**: `D_Π (j ⊗ 1) = (1 ⊗ j) D_{X''}`, with `D_Π` the passage
of `X` after that of `X'`, read on `M ⊗ H`. -/
theorem liftHost_juxt {Xo Xo' Xo'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo'']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {j : Matrix (Xo × Xo') Xo'' ℂ}
    (hj : JuxtPass cX cX' cX'' j) :
    successiveCablePassage (liftHostPass (M := M) (sort := sort) cX) (liftHostPass (M := M) (sort := sort) cX') *
        (j ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ j) * liftHostPass (M := M) (sort := sort) cX'' := by
  have hjj : j * jᴴ = 1 := hj.2.1
  unfold liftHostPass
  rw [successiveCablePassage_conjC _ (strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl),
    hj.2.2 []]
  have e1 : (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ j *
      ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ ⊗ₖ (1 : Matrix Xo'' Xo'' ℂ)) =
      ((strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl)ᴴ ⊗ₖ (1 : Matrix (Xo × Xo') _ ℂ)) *
        ((1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) ⊗ₖ j) :=
    (kron_one_comm _ _).symm
  have e2 : (1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) ⊗ₖ j *
      ((1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) ⊗ₖ jᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hjj, Matrix.one_kronecker_one]
  have e3 : j ⊗ₖ (1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) *
      ((1 : Matrix Xo'' Xo'' ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl) =
      ((1 : Matrix (Xo × Xo') _ ℂ) ⊗ₖ strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl) *
        (j ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) :=
    kron_one_comm _ _
  symm
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ j), e1, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) ⊗ₖ j), e2,
    Matrix.one_mul, e3]

section Pair

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem sum_perm_four {A B C' D' R : Type} [Fintype A] [Fintype B] [Fintype C'] [Fintype D'] [AddCommMonoid R]
    (t : A → B → C' → D' → R) :
    ∑ a, ∑ b, ∑ c, ∑ e, t a b c e = ∑ c, ∑ e, ∑ b, ∑ a, t a b c e := by
  let E : (A × B × C' × D') ≃ (C' × D' × B × A) :=
    { toFun := fun v => (v.2.2.1, v.2.2.2, v.2.1, v.1)
      invFun := fun w => (w.2.2.2, w.2.2.1, w.1, w.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, t a b c e = ∑ v : A × B × C' × D', t v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ e, ∑ b, ∑ a, t a b c e = ∑ w : C' × D' × B × A, t w.2.2.2 w.2.2.1 w.1 w.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

/-- The passage of the product of two lifts through the host, read on `M ⊗ H`: `(1 ⊗ ψ_Π)(φ_Π ⊗ 1)`. -/
def prodHostPass (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') :
    Matrix ((Gm × Gh) × (Xo × Xo')) ((Xo × Xo') × (Gm × Gh)) ℂ :=
  Matrix.of fun p r => ∑ L, prodPsi Y Y' (p.1.2, p.2) (L, r.2.2) * prodPhi Y Y' (p.1.1, L) (r.1, r.2.1)

/-- **The passage of the product through the host is that of `X` after that of `X'`.** -/
theorem prodHostPass_eq (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') :
    prodHostPass Y Y' = successiveCablePassage (liftHostPass (M := M) (sort := sort) cX)
      (liftHostPass (M := M) (sort := sort) cX') := by
  ext ⟨⟨a, h⟩, x, x'⟩ ⟨⟨y, y'⟩, a₀, h₀⟩
  show ∑ L, prodPsi Y Y' (h, (x, x')) (L, h₀) * prodPhi Y Y' (a, L) ((y, y'), a₀) =
    (passageBlock (liftHostPass (M := M) (sort := sort) cX) x y *
      passageBlock (liftHostPass (M := M) (sort := sort) cX') x' y') (a, h) (a₀, h₀)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [passageBlock, liftHostPass_apply hP Y, liftHostPass_apply hP Y', prodPsi, prodPhi, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_perm_four]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Pair

section Lifts

variable {Xo Xo' Xo'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo'']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {j : Matrix (Xo × Xo') Xo'' ℂ}

/-- **The naturality of the product through the host, entrywise** (the input of `liftOfMap_spec_gen` for `j`). -/
theorem prodLift_nat (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hj : JuxtPass cX cX' cX'' j) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX'') (a : Gm) (h : Gh)
    (z : Xo × Xo') (x₀ : Xo'') (a₀ : Gm) (h₀ : Gh) :
    ∑ L, prodPsi Y Y' (h, z) (L, h₀) * (prodPhi Y Y' * (j ⊗ₖ (1 : Matrix Gm Gm ℂ))) (a, L) (x₀, a₀) =
      ∑ l, (((1 : Matrix Gh Gh ℂ) ⊗ₖ j) * Y''.Λ.ψ) (h, z) (l, h₀) * Y''.Λ.φ (a, l) (x₀, a₀) := by
  have e := congrFun (congrFun (liftHost_juxt hj) ((a, h), z)) (x₀, (a₀, h₀))
  rw [← prodHostPass_eq hP Y Y'] at e
  have hL : ∑ L, prodPsi Y Y' (h, z) (L, h₀) * (prodPhi Y Y' * (j ⊗ₖ (1 : Matrix Gm Gm ℂ))) (a, L) (x₀, a₀) =
      ∑ w : Xo × Xo', (∑ L, prodPsi Y Y' (h, z) (L, h₀) * prodPhi Y Y' (a, L) (w, a₀)) * j w x₀ := by
    have inner : ∀ L, (prodPhi Y Y' * (j ⊗ₖ (1 : Matrix Gm Gm ℂ))) (a, L) (x₀, a₀) =
        ∑ w : Xo × Xo', prodPhi Y Y' (a, L) (w, a₀) * j w x₀ := by
      intro L
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    simp only [inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ l, (((1 : Matrix Gh Gh ℂ) ⊗ₖ j) * Y''.Λ.ψ) (h, z) (l, h₀) * Y''.Λ.φ (a, l) (x₀, a₀) =
      ∑ w : Xo'', j z w * liftHostPass (M := M) (sort := sort) cX'' ((a, h), w) (x₀, (a₀, h₀)) := by
    simp only [liftHostPass_apply hP Y'', Finset.mul_sum, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  rw [← e, Fintype.sum_prod_type]
  rfl

variable (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX'') (j) in
/-- **The lift `U : X''^♮ → X^♮ ⊗_𝒩 X'^♮` of the juxtaposition `j`.** -/
def prodLift : Matrix (Y.Λ.L × Y'.Λ.L) Y''.Λ.L ℂ :=
  liftOfMap Y''.Λ.φ (prodPhi Y Y' * (j ⊗ₖ (1 : Matrix Gm Gm ℂ))) (legSize M)

theorem prodLift_spec (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX')
    (Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX'') :
    prodPhi Y Y' * (j ⊗ₖ (1 : Matrix Gm Gm ℂ)) = (1 : Matrix Gm Gm ℂ) ⊗ₖ prodLift j Y Y' Y'' * Y''.Λ.φ ∧
      prodPsi Y Y' * (prodLift j Y Y' Y'' ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ j * Y''.Λ.ψ := by
  obtain ⟨hP, -, -, -, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  refine liftOfMap_spec_gen Y''.Λ.φ (prodPsi Y Y') _ _ (legSize M) (legSize M) hm hm (lift_ptrL_phi hpc Y'')
    (prodBal Y Y') (prodPsi_ptrR hpc) ?_ (lift_phi_partial hpc Y'') (prodPsi_partial hpc) ?_ ?_
    (prodLift_nat hP hj Y Y' Y'')
  · rw [← Matrix.mul_assoc, prodPhi_bal hpc]
  · rw [Y''.Λ.φ_source, Matrix.mul_assoc, kron_one_comm, ← Matrix.mul_assoc, prodPhi_P hpc]
  · rw [prodPsi_mul_adj hpc, ← Matrix.mul_assoc, kron_one_comm, Matrix.mul_assoc, lift_Q_psi hpc Y'']

theorem prodLift_bal (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') (Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX'') (hpc : IsPlace M sort pc) :
    prodBal Y Y' * prodLift j Y Y' Y'' = prodLift j Y Y' Y'' := by
  unfold prodLift liftOfMap
  rw [Matrix.mul_smul, ← ptrL_one_kron_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, prodPhi_bal hpc]

theorem isLeftActionOf_kron_one {Lo Lo' : Type} [Fintype Lo] [DecidableEq Lo] [Fintype Lo'] [DecidableEq Lo']
    {lX : (G → ℂ) → Matrix Lo Lo ℂ} (hl : IsLeftActionOf sort lX) :
    IsLeftActionOf sort (fun η => lX η ⊗ₖ (1 : Matrix Lo' Lo' ℂ)) where
  expand η := by
    rw [hl.expand η]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hl.expand (Pi.single c 1)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  mul η η' := by rw [hl.mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unit := by rw [hl.unit, Matrix.one_kronecker_one]

variable {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX''}

theorem prodLift_iso (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) :
    (prodLift j Y Y' Y'')ᴴ * prodLift j Y Y' Y'' = 1 := by
  set U := prodLift j Y Y' Y'' with hU
  have hψ := (prodLift_spec hpc hj Y Y' Y'').2
  rw [← hU] at hψ
  have e : (Uᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((prodPsi Y Y')ᴴ * prodPsi Y Y') * (U ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      Y''.Λ.ψᴴ * Y''.Λ.ψ := by
    have k : (prodPsi Y Y' * (U ⊗ₖ (1 : Matrix Gh Gh ℂ)))ᴴ * (prodPsi Y Y' * (U ⊗ₖ (1 : Matrix Gh Gh ℂ))) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ j * Y''.Λ.ψ)ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ j * Y''.Λ.ψ) := by rw [hψ]
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at k
    calc _ = (Uᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (prodPsi Y Y')ᴴ * (prodPsi Y Y' * (U ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = Y''.Λ.ψᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ jᴴ) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ j * Y''.Λ.ψ) := k
      _ = _ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ jᴴ), ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, hj.1, Matrix.one_kronecker_one, Matrix.one_mul]
  have hp := congrArg ptrR e
  rw [Matrix.mul_assoc, ptrR_kron_one_mul, ptrR_mul_kron_one, prodPsi_ptrR hpc, lift_ptrR_psi hpc Y'',
    Matrix.smul_mul, Matrix.mul_smul, prodLift_bal Y Y' Y'' hpc] at hp
  exact smul_right_injective _ (shore_size_ne_zero M) hp

theorem prodLift_left (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) (η : G → ℂ) :
    prodLift j Y Y' Y'' * Y''.Λ.bim.l η = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * prodLift j Y Y' Y'' := by
  set U := prodLift j Y Y' Y'' with hU
  have hψ := (prodLift_spec hpc hj Y Y' Y'').2
  rw [← hU] at hψ
  have hl'' : Y''.Λ.ψ * (Y''.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo'' Xo'' ℂ)) * Y''.Λ.ψ :=
    Y''.Λ.ψ_left η
  have key : prodPsi Y Y' * ((U * Y''.Λ.bim.l η) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      prodPsi Y Y' * (((Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * U) ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [← Matrix.mul_one (1 : Matrix Gh Gh ℂ), Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    conv_lhs => rw [← Matrix.mul_assoc, hψ, Matrix.mul_assoc, hl'', ← Matrix.mul_assoc, ← kron_one_comm,
      Matrix.mul_assoc, ← hψ]
    conv_rhs => rw [← Matrix.mul_assoc, prodPsi_left, Matrix.mul_assoc]
  have hp := congrArg (fun A => ptrR ((prodPsi Y Y')ᴴ * A)) key
  simp only [← Matrix.mul_assoc, ptrR_mul_kron_one, prodPsi_ptrR hpc, Matrix.smul_mul] at hp
  have hp' := smul_right_injective _ (shore_size_ne_zero M) hp
  simp only [Matrix.mul_assoc] at hp'
  have hc : prodBal Y Y' * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) =
      (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * prodBal Y Y' :=
    (balanceWith_commute_left (fun η' => Y.Λ.bim.comm η η')).symm
  rw [← Matrix.mul_assoc, prodLift_bal Y Y' Y'' hpc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
    prodLift_bal Y Y' Y'' hpc] at hp'
  exact hp'

theorem prodLift_right (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) (η : G → ℂ) :
    prodLift j Y Y' Y'' * Y''.Λ.bim.r η = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) * prodLift j Y Y' Y'' := by
  set U := prodLift j Y Y' Y'' with hU
  have hφ := (prodLift_spec hpc hj Y Y' Y'').1
  rw [← hU] at hφ
  have hr'' : Y''.Λ.φ * ((1 : Matrix Xo'' Xo'' ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
      (1 : Matrix Gm Gm ℂ) ⊗ₖ Y''.Λ.bim.r η * Y''.Λ.φ := Y''.Λ.φ_right η
  refine cancel_phi Y''.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y'') ?_
  rw [← Matrix.mul_one (1 : Matrix Gm Gm ℂ), Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  conv_lhs => rw [Matrix.mul_assoc, ← hr'', ← Matrix.mul_assoc, ← hφ, Matrix.mul_assoc, kron_one_comm,
    ← Matrix.mul_assoc, prodPhi_right, Matrix.mul_assoc, hφ]
  conv_rhs => rw [Matrix.mul_assoc]

theorem prodLift_range (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) :
    prodLift j Y Y' Y'' * (prodLift j Y Y' Y'')ᴴ = balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l := by
  obtain ⟨-, -, hM, -, -⟩ := isPlace_legs hpc
  set U := prodLift j Y Y' Y'' with hU
  have hφ := (prodLift_spec hpc hj Y Y' Y'').1
  rw [← hU] at hφ
  have e : (1 : Matrix Gm Gm ℂ) ⊗ₖ U * (Y''.Λ.φ * Y''.Λ.φᴴ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Uᴴ) =
      prodPhi Y Y' * (prodPhi Y Y')ᴴ := by
    have k := congrArg (fun A => A * Aᴴ) hφ
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at k
    calc _ = (1 : Matrix Gm Gm ℂ) ⊗ₖ U * Y''.Λ.φ * (Y''.Λ.φᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Uᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = prodPhi Y Y' * (j ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (prodPhi Y Y')ᴴ) := k.symm
      _ = _ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (j ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hj.2.1,
            Matrix.one_kronecker_one, Matrix.one_mul]
  have hg : ∀ η, U * Y''.Λ.bim.l η = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * U :=
    fun η => prodLift_left hpc hj η
  have hbal := balanceWith_hetero_right sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
    Y''.Λ.bim.l (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) U hg
  rw [Y''.Λ.φ_range] at e
  simp only [Matrix.mul_assoc] at e
  rw [← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ U) (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y''.Λ.L Y''.Λ.L ℂ)),
    ← kron_one_comm, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ U), ← hbal, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc] at e
  have hp := congrArg ptrL e
  rw [ptrL_mul_one_kron, prodPhi_ptrL hpc,
    ptrL_balance sort _ _ (isLeftActionOf_kron_one Y.Λ.bim.isLeftActionOf) _ hM, Matrix.smul_mul,
    Matrix.one_mul] at hp
  exact smul_right_injective _ (shore_size_ne_zero M) hp

theorem prodPhi_eq_kron (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') :
    prodPhi Y Y' = (Y.Λ.φ ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ Y'.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  ext ⟨a, l, l'⟩ ⟨⟨x, x'⟩, a₀⟩
  simp only [prodPhi, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]

theorem prodPsi_eq_kron (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX') :
    prodPsi Y Y' = (Y.Λ.ψ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.ψ).submatrix id (Equiv.prodAssoc _ _ _) := by
  ext ⟨h, x, x'⟩ ⟨⟨l, l'⟩, h₀⟩
  simp only [prodPsi, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]

theorem prodLift_phi_pad (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ prodLift j Y Y' Y'' * Y''.Λ.φ * (jᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (Y.Λ.φ ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Y'.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  rw [← (prodLift_spec hpc hj Y Y' Y'').1, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hj.2.1,
    Matrix.one_kronecker_one, Matrix.mul_one, prodPhi_eq_kron]

theorem prodLift_psi_pad (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) :
    (1 : Matrix Gh Gh ℂ) ⊗ₖ j * Y''.Λ.ψ =
      (Y.Λ.ψ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.ψ).submatrix id (Equiv.prodAssoc _ _ _) *
        (prodLift j Y Y' Y'' ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
  rw [← (prodLift_spec hpc hj Y Y' Y'').2, prodPsi_eq_kron]

end Lifts

end SymPlGH.Paper.Section15Steps
