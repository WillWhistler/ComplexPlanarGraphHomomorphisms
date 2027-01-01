module

public import SymPlGH.Paper.Section15StepsLiftsStringLiftBlocks
public import SymPlGH.Paper.Section15StepsLiftsStringLiftHost

/-!
# Section 15.11, Lemma 15.43(iv): the two Gram matrices of `R̃_{X,T}`

For the passage `s` of `X` through the host and its passage `c_T` through `T⁺`, unitary on `T⁺` and passing the
two actions `λ_T`, `ρ_T` of the host on `T⁺`:

* `passes_coproduct`: passing a map `f` gives the coproduct form `f^* B₃(y, x) = (∑_z B₁(z, x) ⊗ B₂(y, z)) f^*`;
* `StrPassHyps`: the hypotheses on `c_T`;
* `strBlk_gram`: **`∑_a R̃(a, y)^* R̃(a, x) = (Π(y, x) ⊗ U)(H ⊗ B_{MU})`**;
* `strBlk_gram_right`: **`∑_x R̃(a, x) R̃(b, x)^* = (U ⊗ Π(a, b))(B_{UH} ⊗ M)`**;
* `strPassT_gram_left`, `strPassT_gram_right`: `R̃^* R̃ = (Π ⊗ U) B_{YU}` and `R̃ R̃^* = (U ⊗ Π) B_{UY}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coproduct

variable {Xo T₁ T₂ T₃ : Type} [Fintype Xo] [DecidableEq Xo] [Fintype T₁] [DecidableEq T₁]
  [Fintype T₂] [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃]

/-- **The coproduct form of passing a map**: if `B₃(y, x) f = f ∑_z B₁(z, x) ⊗ B₂(y, z)` and the passages are
unitary on `P₁`, `P₂`, `P₃`, then `f^* B₃(y, x) = (∑_z B₁(z, x) ⊗ B₂(y, z)) f^*`. -/
theorem passes_coproduct (c₁ : Matrix (T₁ × Xo) (Xo × T₁) ℂ) (c₂ : Matrix (T₂ × Xo) (Xo × T₂) ℂ)
    (c₃ : Matrix (T₃ × Xo) (Xo × T₃) ℂ) (f : Matrix T₃ (T₁ × T₂) ℂ) (P₁ : Matrix T₁ T₁ ℂ) (P₂ : Matrix T₂ T₂ ℂ)
    (P₃ : Matrix T₃ T₃ ℂ)
    (hprod : ∀ y x, passageBlock c₃ y x * f = f * ∑ z, passageBlock c₁ z x ⊗ₖ passageBlock c₂ y z)
    (h₃ : ∀ a b, ∑ d, (passageBlock c₃ d a)ᴴ * passageBlock c₃ d b = if a = b then P₃ else 0)
    (h₁ : ∀ a b, ∑ d, passageBlock c₁ a d * (passageBlock c₁ b d)ᴴ = if a = b then P₁ else 0)
    (h₂ : ∀ a b, ∑ d, passageBlock c₂ a d * (passageBlock c₂ b d)ᴴ = if a = b then P₂ else 0)
    (hf₃ : fᴴ * P₃ = fᴴ) (hf₁₂ : (P₁ ⊗ₖ P₂) * fᴴ = fᴴ) (y x : Xo) :
    fᴴ * passageBlock c₃ y x = (∑ z, passageBlock c₁ z x ⊗ₖ passageBlock c₂ y z) * fᴴ := by
  set pr : Xo → Xo → Matrix (T₁ × T₂) (T₁ × T₂) ℂ := fun y x => ∑ z, passageBlock c₁ z x ⊗ₖ passageBlock c₂ y z
    with hpr
  have hadj : ∀ y' x', fᴴ * (passageBlock c₃ y' x')ᴴ = (pr y' x')ᴴ * fᴴ := fun y' x' => by
    have := congrArg conjTranspose (hprod y' x')
    rwa [conjTranspose_mul, conjTranspose_mul] at this
  have hunit : ∀ y y' : Xo, ∑ x, pr y x * (pr y' x)ᴴ = if y = y' then P₁ ⊗ₖ P₂ else 0 := by
    intro y y'
    simp only [hpr, conjTranspose_sum, conjTranspose_kronecker, Matrix.sum_mul, Matrix.mul_sum,
      ← Matrix.mul_kronecker_mul]
    rw [Finset.sum_comm]
    have e : ∀ z' : Xo, ∑ x : Xo, ∑ z : Xo, (passageBlock c₁ z x * (passageBlock c₁ z' x)ᴴ) ⊗ₖ
        (passageBlock c₂ y z * (passageBlock c₂ y' z')ᴴ) =
        P₁ ⊗ₖ (passageBlock c₂ y z' * (passageBlock c₂ y' z')ᴴ) := by
      intro z'
      rw [Finset.sum_comm]
      simp only [← kron_sum_factor_left, h₁]
      rw [Finset.sum_eq_single z' (fun b _ hb => by rw [if_neg hb, Matrix.zero_kronecker]) (by simp), if_pos rfl]
    rw [Finset.sum_congr rfl fun z' _ => e z', ← kron_sum_factor_right, h₂]
    split_ifs <;> simp
  symm
  calc pr y x * fᴴ
      = ∑ x', pr y x' * fᴴ * (if x' = x then P₃ else 0) := by
        rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb, Matrix.mul_zero]) (by simp), if_pos rfl,
          Matrix.mul_assoc, hf₃]
    _ = ∑ y', (∑ x', pr y x' * (fᴴ * (passageBlock c₃ y' x')ᴴ)) * passageBlock c₃ y' x := by
        simp only [← h₃]
        simp only [Matrix.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun x' _ => by simp only [Matrix.mul_assoc]
    _ = ∑ y', (if y = y' then P₁ ⊗ₖ P₂ else 0) * fᴴ * passageBlock c₃ y' x := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [hadj, ← Matrix.mul_assoc]
        rw [← Matrix.sum_mul Finset.univ (fun x => pr y x * (pr y' x)ᴴ) fᴴ, hunit]
    _ = fᴴ * passageBlock c₃ y x := by
        rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.zero_mul, Matrix.zero_mul])
          (by simp), if_pos rfl, hf₁₂]

/-- A coisometry onto a Hermitian projection, on the left: `P S = S` when `S S^* = P`. -/
theorem mul_eq_of_mul_adj {R C' : Type} [Fintype R] [DecidableEq R] [Fintype C'] (S : Matrix R C' ℂ)
    (P : Matrix R R ℂ) (hP : Pᴴ = P) (hPi : P * P = P) (h : S * Sᴴ = P) : P * S = S := by
  have h1 := mul_eq_of_adj_mul Sᴴ P hP hPi (by rw [conjTranspose_conjTranspose, h])
  have h2 := congrArg conjTranspose h1
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, hP] at h2

end Coproduct

section GramReassoc

variable {H E F M₀ M' G V X₀ : Type} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F] [Fintype M₀] [DecidableEq M₀] [Fintype M'] [DecidableEq M'] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] [Fintype X₀] [DecidableEq X₀]

local macro "gram_simp" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.submatrix_apply, id,
  Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
  Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
  Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
  Finset.mul_sum, Finset.sum_mul, Prod.mk.injEq, ite_and])

/-- The Frobenius law moved past a map of the last two factors. -/
theorem kron_one_sub_mul_frob_gen (Uu : Matrix (H × E) (H × F) ℂ) (m' : Matrix F E ℂ) (w : Matrix (E × M₀) M' ℂ) :
    ((Uu * ((1 : Matrix H H ℂ) ⊗ₖ m')) ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix (Equiv.prodAssoc H E M₀).symm
        (Equiv.prodAssoc H E M₀).symm * ((1 : Matrix H H ℂ) ⊗ₖ w) =
      (Uu ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix (Equiv.prodAssoc H E M₀).symm (Equiv.prodAssoc H F M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((m' ⊗ₖ (1 : Matrix M₀ M₀ ℂ)) * w)) := by
  ext ⟨h, e, m⟩ ⟨h', m''⟩
  gram_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]

/-- A contraction of `H ⊗ E` beside `F`, interchanged with a map of `F ⊗ M₀`. -/
theorem frob_interchange_gen (β : Matrix H (H × E) ℂ) (W : Matrix (F × M₀) M' ℂ) :
    (((β ⊗ₖ (1 : Matrix F F ℂ)).submatrix id (Equiv.prodAssoc H E F).symm) ⊗ₖ (1 : Matrix M₀ M₀ ℂ)).submatrix
        (Equiv.prodAssoc H F M₀).symm (Equiv.prodAssoc H (E × F) M₀).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix E E ℂ) ⊗ₖ W).submatrix (Equiv.prodAssoc E F M₀) id) =
      ((1 : Matrix H H ℂ) ⊗ₖ W) * (β ⊗ₖ (1 : Matrix M' M' ℂ)).submatrix id (Equiv.prodAssoc H E M').symm := by
  ext ⟨h, f, m⟩ ⟨h', e', m'⟩
  gram_simp
  ring

/-- A map of `E ⊗ F ⊗ M₀`, then an insertion into `E ⊗ G`, interchanged. -/
theorem ins_interchange_gen (X : Matrix E E ℂ) (Wt : Matrix (F × M₀) (G × V) ℂ) (ι : Matrix (E × G) G ℂ) :
    (X ⊗ₖ Wt).submatrix (Equiv.prodAssoc E F M₀) id * (ι ⊗ₖ (1 : Matrix V V ℂ)).submatrix
        (Equiv.prodAssoc E G V).symm id =
      ((1 : Matrix E E ℂ) ⊗ₖ Wt).submatrix (Equiv.prodAssoc E F M₀) id *
        (((X ⊗ₖ (1 : Matrix G G ℂ)) * ι) ⊗ₖ (1 : Matrix V V ℂ)).submatrix (Equiv.prodAssoc E G V).symm id := by
  ext ⟨⟨e, f⟩, m⟩ ⟨g, v⟩
  gram_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]

/-- A map of `G ⊗ V` before an insertion beside `V`. -/
theorem one_kron_kron_mul_ins (W : Matrix (E × G) G ℂ) (A : Matrix G G ℂ) (B : Matrix V V ℂ) :
    ((1 : Matrix E E ℂ) ⊗ₖ (A ⊗ₖ B)) * (W ⊗ₖ (1 : Matrix V V ℂ)).submatrix (Equiv.prodAssoc E G V).symm id =
      ((((1 : Matrix E E ℂ) ⊗ₖ A) * W) ⊗ₖ B).submatrix (Equiv.prodAssoc E G V).symm id := by
  ext ⟨e, g, v⟩ ⟨g', v'⟩
  gram_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- A map of `G ⊗ V` after an insertion beside `V`. -/
theorem ins_mul_kron (W : Matrix (E × G) G ℂ) (B' : Matrix V V ℂ) (A : Matrix G G ℂ) (B : Matrix V V ℂ) :
    (W ⊗ₖ B').submatrix (Equiv.prodAssoc E G V).symm id * (A ⊗ₖ B) =
      ((W * A) ⊗ₖ (B' * B)).submatrix (Equiv.prodAssoc E G V).symm id := by
  ext ⟨e, g, v⟩ ⟨g', v'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The reordering `H ⊗ (T ⊗ (E ⊗ G)) ≃ (H ⊗ (T ⊗ E)) ⊗ G`. -/
def assoc4 (H T E G : Type) : H × (T × (E × G)) ≃ (H × (T × E)) × G where
  toFun p := ((p.1, (p.2.1, p.2.2.1)), p.2.2.2)
  invFun q := (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem con_kron_one_mul_gen (Bt : Matrix X₀ (H × F) ℂ) (Y : Matrix F (F × E) ℂ) :
    (Bt ⊗ₖ (1 : Matrix G G ℂ)).submatrix id (Equiv.prodAssoc H F G).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ (Y ⊗ₖ (1 : Matrix G G ℂ)).submatrix id (Equiv.prodAssoc F E G).symm) =
      ((Bt * ((1 : Matrix H H ℂ) ⊗ₖ Y)) ⊗ₖ (1 : Matrix G G ℂ)).submatrix id (assoc4 H F E G) := by
  ext ⟨x, g⟩ ⟨h', t, e, g'⟩
  simp only [assoc4, Equiv.coe_fn_mk]
  gram_simp

theorem con_move_gen (B : Matrix X₀ (H × F) ℂ) (ι : Matrix (E × G) G ℂ) :
    ((B ⊗ₖ (1 : Matrix E E ℂ)).submatrix id (Equiv.prodAssoc H F E).symm ⊗ₖ (1 : Matrix G G ℂ)).submatrix id
        (assoc4 H F E G) * ((1 : Matrix H H ℂ) ⊗ₖ ((1 : Matrix F F ℂ) ⊗ₖ ι)) =
      ((1 : Matrix X₀ X₀ ℂ) ⊗ₖ ι).submatrix (Equiv.prodAssoc X₀ E G) id *
        (B ⊗ₖ (1 : Matrix G G ℂ)).submatrix id (Equiv.prodAssoc H F G).symm := by
  ext ⟨⟨x, e⟩, g⟩ ⟨h', t, g'⟩
  simp only [assoc4, Equiv.coe_fn_mk]
  gram_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem cap_ins_assemble (Uo : Type) [Fintype Uo] [DecidableEq Uo] (βh : Matrix H (H × E) ℂ) (Sx : Matrix E E ℂ)
    (ι : Matrix (E × G) G ℂ) :
    ((((1 : Matrix Uo Uo ℂ) ⊗ₖ βh).submatrix id (Equiv.prodAssoc Uo H E) *
        ((1 : Matrix (Uo × H) (Uo × H) ℂ) ⊗ₖ Sx)) ⊗ₖ (1 : Matrix G G ℂ)) *
        ((1 : Matrix (Uo × H) (Uo × H) ℂ) ⊗ₖ ι).submatrix (Equiv.prodAssoc (Uo × H) E G) id =
      ((1 : Matrix Uo Uo ℂ) ⊗ₖ ((βh ⊗ₖ (1 : Matrix G G ℂ)).submatrix id (Equiv.prodAssoc H E G).symm *
        ((1 : Matrix H H ℂ) ⊗ₖ ((Sx ⊗ₖ (1 : Matrix G G ℂ)) * ι)))).submatrix (Equiv.prodAssoc Uo H G)
        (Equiv.prodAssoc Uo H G) := by
  ext ⟨⟨u, h⟩, g⟩ ⟨⟨u', h'⟩, g'⟩
  gram_simp
  simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]

theorem sub_id_mul_adj {R' C' C'' : Type} [Fintype C'] [Fintype C''] (A : Matrix R' C' ℂ) (e : C'' ≃ C') :
    A.submatrix id e * (A.submatrix id e)ᴴ = A * Aᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem kron_one_mul_sub_id {R' C' C'' C₃ : Type} [Fintype C'] (A : Matrix R' C' ℂ) (B : Matrix C' C'' ℂ)
    (e : C₃ → C'' × G) :
    (A ⊗ₖ (1 : Matrix G G ℂ)) * (B ⊗ₖ (1 : Matrix G G ℂ)).submatrix id e =
      ((A * B) ⊗ₖ (1 : Matrix G G ℂ)).submatrix id e := by
  rw [← sub_id_mul_left, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end GramReassoc

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}
  {T : List Bool}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Up" => CodeFamily.Tup (shoreFamily M) sort × strType q T
local notation "Tp" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)
local notation "ET" => returning (shoreKindCharts M) sort pc (padded T)
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "ιN" => cupIns M sort pc c
local notation "βN" => capCon M sort pc c
local notation "βT" => strCon M sort pc c T
local notation "ιT" => strIns M sort pc c T
local notation "lamT" => strLam M sort pc c T
local notation "rhoT" => strRho M sort pc c T
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "lU" => adjLeft (Y := strType q T) (shoreFamily M) sort
local notation "rU" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) T)
local notation "rtci" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))

variable (M sort pc) in
/-- **The hypotheses on the passage `c_T` of `X` through `T⁺`**: it is unitary on `T⁺` and passes the two actions
`λ_T`, `ρ_T` of the host on `T⁺`, with the passage `s` through the host; `E_T` is Hermitian. -/
structure StrPassHyps (s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ)
    (cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ) : Prop where
  adj_mul : cTᴴ * cT = (1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)
  mul_adj : cT * cTᴴ = returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix Xo Xo ℂ)
  left : PassesHostMap s cT cT (hostLeft M sort pc T)
  right : PassesHostMap cT s cT (hostRight M sort pc T)
  herm : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T)

section Cuts

variable {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
  (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem StrPassHyps.adj_sum (hX : StrPassHyps M sort pc s cT) (a b : Xo) :
    ∑ d, (passageBlock cT d a)ᴴ * passageBlock cT d b = if a = b then ET else 0 :=
  (hostSupply_adj_mul_iff cT ET).1 hX.adj_mul a b

theorem StrPassHyps.sum_adj (hX : StrPassHyps M sort pc s cT) (a b : Xo) :
    ∑ d, passageBlock cT a d * (passageBlock cT b d)ᴴ = if a = b then ET else 0 :=
  (hostSupply_mul_adj_iff cT ET).1 hX.mul_adj a b

theorem StrPassHyps.cut_right (hX : StrPassHyps M sort pc s cT) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (y x : Xo) : passageBlock cT y x * ET = passageBlock cT y x := by
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have h := mul_eq_of_adj_mul cT ((1 : Matrix Xo Xo ℂ) ⊗ₖ ET)
    (by rw [conjTranspose_kronecker, conjTranspose_one, hX.herm])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]) hX.adj_mul
  rw [← passageBlock_mul_one_kron, h]

theorem StrPassHyps.cut_left (hX : StrPassHyps M sort pc s cT) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (y x : Xo) : ET * passageBlock cT y x = passageBlock cT y x := by
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have h := mul_eq_of_mul_adj cT (ET ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (by rw [conjTranspose_kronecker, conjTranspose_one, hX.herm])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]) hX.mul_adj
  rw [← passageBlock_kron_one_mul_cut, h]

theorem strLam_cuts (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    ET * lamT = lamT ∧ lamT * (E ⊗ₖ ET) = lamT := by
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hE0 : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  constructor
  · rw [strLam, Matrix.mul_smul, hostLeft]
    simp only [← Matrix.mul_assoc, hEE]
  · rw [strLam, Matrix.smul_mul, hostLeft, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, hE0]

theorem strRho_cuts (hp : (shoreFamily M).frameProd sort pc pc = pc) :
    ET * rhoT = rhoT ∧ rhoT * (ET ⊗ₖ E) = rhoT := by
  have hEE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) hp
  have hE0 : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  constructor
  · rw [strRho, Matrix.mul_smul, hostRight]
    simp only [← Matrix.mul_assoc, hEE]
  · rw [strRho, Matrix.smul_mul, hostRight, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, hE0]

/-- **`λ_T` passes, on the entries**: `c_T(y, x) λ_T = λ_T ∑_z s(z, x) ⊗ c_T(y, z)`. -/
theorem StrPassHyps.lam_block (hX : StrPassHyps M sort pc s cT) (y x : Xo) :
    passageBlock cT y x * lamT = lamT * ∑ z, passageBlock s z x ⊗ₖ passageBlock cT y z := by
  have h := (passesHostMap_iff_blocks s cT cT (hostLeft M sort pc T)).1 hX.left y x
  rw [strLam, Matrix.mul_smul, h, Matrix.smul_mul]

/-- **`ρ_T` passes, on the entries**: `c_T(a, x) ρ_T = ρ_T ∑_z c_T(z, x) ⊗ s(a, z)`. -/
theorem StrPassHyps.rho_block (hX : StrPassHyps M sort pc s cT) (a x : Xo) :
    passageBlock cT a x * rhoT = rhoT * ∑ z, passageBlock cT z x ⊗ₖ passageBlock s a z := by
  have h := (passesHostMap_iff_blocks cT s cT (hostRight M sort pc T)).1 hX.right a x
  rw [strRho, Matrix.mul_smul, h, Matrix.smul_mul]

/-- **The coproduct form for `λ_T`**: `λ_T^* c_T(y, x) = (∑_z s(z, x) ⊗ c_T(y, z)) λ_T^*`. -/
theorem StrPassHyps.lam_coproduct (H : HostHyps pc c s) (hX : StrPassHyps M sort pc s cT) (y x : Xo) :
    lamTᴴ * passageBlock cT y x = (∑ z, passageBlock s z x ⊗ₖ passageBlock cT y z) * lamTᴴ := by
  obtain ⟨hl1, hl2⟩ := strLam_cuts (M := M) (c := c) (T := T) H.hp
  refine passes_coproduct s cT cT lamT E ET ET (fun y x => hX.lam_block y x) hX.adj_sum
    (hostBlock_sum_adj H.hU) hX.sum_adj ?_ ?_ y x
  · have := congrArg conjTranspose hl1
    rwa [conjTranspose_mul, hX.herm] at this
  · have := congrArg conjTranspose hl2
    rwa [conjTranspose_mul, conjTranspose_kronecker, H.hEh, hX.herm] at this

end Cuts

theorem hostInsW_right (y x : Xo) (η : Gs → ℂ) :
    hostInsW pc c s y x * rM η = ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM η) * hostInsW pc c s y x := by
  rw [hostInsW, Matrix.mul_assoc, cupIns_right M sort pc c η, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- The insertion beside `U` carries the balance `B_{MU}` with the cut `P`. -/
theorem hostInsW_bal (H : HostHyps pc c s) (y x : Xo) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ ((Pm ⊗ₖ (1 : Matrix Up Up ℂ)) * balanceWith sort rM lU)) *
        (hostInsW pc c s y x ⊗ₖ (1 : Matrix Up Up ℂ)).submatrix (Equiv.prodAssoc Eh Gm Up).symm id *
        (Pm ⊗ₖ (1 : Matrix Up Up ℂ)) =
      (hostInsW pc c s y x ⊗ₖ (1 : Matrix Up Up ℂ)).submatrix (Equiv.prodAssoc Eh Gm Up).symm id *
        balanceWith sort rM lU := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  rw [balanceWith, Matrix.mul_sum, kron_sum_factor_right, Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have hW : ((1 : Matrix Eh Eh ℂ) ⊗ₖ (Pm * rM (Pi.single p.1 1))) * hostInsW pc c s y x * Pm =
      hostInsW pc c s y x * rM (Pi.single p.1 1) := by
    rw [show (1 : Matrix Eh Eh ℂ) ⊗ₖ (Pm * rM (Pi.single p.1 1)) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM (Pi.single p.1 1)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm), ← hostInsW_right, ← Matrix.mul_assoc,
      hostW_Mcut H.hQi H.hPi H.hQh H.hPh, Matrix.mul_assoc, ← adjLeft_adjRight_comm, ← Matrix.mul_assoc,
      hostW_cutP H.hU H.hQi H.hPi H.hQh H.hPh H.hEh hEE]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, one_kron_kron_mul_ins, ins_mul_kron, ins_mul_kron, hW,
    Matrix.mul_one, Matrix.one_mul]

/-- **The first Gram matrix of `R̃`, on the entries**: `∑_a R̃(a, y)^* R̃(a, x) = (Π(y, x) ⊗ U)(H ⊗ B_{MU})`. -/
theorem strBlk_gram (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T)
    {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hX : StrPassHyps M sort pc s cT) (y x : Xo) :
    ∑ a, (strBlk M sort pc c cT a y)ᴴ * strBlk M sort pc c cT a x =
      (hostPi pc c s y x ⊗ₖ (1 : Matrix Up Up ℂ)).submatrix (Equiv.prodAssoc Gh Gm Up).symm
          (Equiv.prodAssoc Gh Gm Up).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ balanceWith sort rM lU) := by
  set wT : Xo → Xo → Matrix (Tp × Gm) (Gm × Up) ℂ := fun a x =>
    (passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιT with hwT
  set Iz : Xo → Matrix (Eh × (Gm × Up)) (Gm × Up) ℂ := fun z =>
    (hostInsW pc c s z x ⊗ₖ (1 : Matrix Up Up ℂ)).submatrix (Equiv.prodAssoc Eh Gm Up).symm id with hIz
  set Bc := (βN ⊗ₖ (1 : Matrix (Gm × Up) (Gm × Up) ℂ)).submatrix id (Equiv.prodAssoc Gh Eh (Gm × Up)).symm
    with hBc
  -- the coassociativity of `ι_T` through the entries
  have hco : ∀ a, (lamTᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * wT a x =
      ∑ z, ((1 : Matrix Eh Eh ℂ) ⊗ₖ wT a z).submatrix (Equiv.prodAssoc Eh Tp Gm) id * Iz z *
        (Pm ⊗ₖ (1 : Matrix Up Up ℂ)) := by
    intro a
    rw [hwT]
    simp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hX.lam_coproduct H a x,
      show ((∑ z, passageBlock s z x ⊗ₖ passageBlock cT a z) * lamTᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        ((∑ z, passageBlock s z x ⊗ₖ passageBlock cT a z) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          (lamTᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, hL.ins_coassoc, kron_sum_factor_left, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_kron_one_mul_sub, ins_interchange_gen]
    rfl
  -- one entry of the sum
  have hstep : ∀ a, (strBlk M sort pc c cT a y)ᴴ * strBlk M sort pc c cT a x =
      ∑ z, ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((wT a y)ᴴ * wT a z)) * Bc *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Iz z * (Pm ⊗ₖ (1 : Matrix Up Up ℂ)))) := by
    intro a
    have hcut : wT a x = (ET ⊗ₖ (1 : Matrix Gm Gm ℂ)) * wT a x := by
      rw [hwT]
      simp only
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hX.cut_left H.hp]
    have h1 : (strBlk M sort pc c cT a y)ᴴ * strBlk M sort pc c cT a x =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (wT a y)ᴴ) * (((βTᴴ * βT) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix
          (Equiv.prodAssoc Gh Tp Gm).symm (Equiv.prodAssoc Gh Tp Gm).symm *
          ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((ET ⊗ₖ (1 : Matrix Gm Gm ℂ)) * wT a x))) := by
      rw [← hcut, strBlk, strBlk, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((strCon M sort pc c T ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id _)ᴴ, sub_adj_mul_sub,
        conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h1, kron_one_sub_mul_one_kron_cut, hL.con_frob, kron_one_sub_mul_frob_gen, hco,
      kron_sum_factor_right, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ wT a z).submatrix (Equiv.prodAssoc Eh Tp Gm) id *
        Iz z * (Pm ⊗ₖ (1 : Matrix Up Up ℂ)))) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ wT a z).submatrix (Equiv.prodAssoc Eh Tp Gm) id) *
          ((1 : Matrix Gh Gh ℂ) ⊗ₖ (Iz z * (Pm ⊗ₖ (1 : Matrix Up Up ℂ)))) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc],
      ← Matrix.mul_assoc _ ((1 : Matrix Gh Gh ℂ) ⊗ₖ _) _, frob_interchange_gen, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  -- the sum over `a`
  have hw : ∀ z, ∑ a, (wT a y)ᴴ * wT a z = if y = z then (Pm ⊗ₖ (1 : Matrix Up Up ℂ)) * balanceWith sort rM lU
      else 0 := by
    intro z
    have e : ∀ a, (wT a y)ᴴ * wT a z =
        ιTᴴ * (((passageBlock cT a y)ᴴ * passageBlock cT a z) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιT := by
      intro a
      rw [hwT]
      simp only
      rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
        ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    simp only [e, ← Matrix.sum_mul, ← Matrix.mul_sum, ← kron_sum_factor_left, hX.adj_sum]
    split_ifs
    · rw [Matrix.mul_assoc, hL.ins_cut, strIns_gram H.hc H.hp H.hQi H.hPi H.h T hX.herm]
    · rw [Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  simp only [hstep]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul, ← kron_sum_factor_right, hw]
  rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.kronecker_zero, Matrix.zero_mul,
    Matrix.zero_mul]) (by simp), if_pos rfl, hBc, one_kron_cut_interchange, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ _), hIz]
  simp only
  rw [hostInsW_bal H y x, hostPi, ← v_ins_interchange, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The second Gram matrix of `R̃`, on the entries**: `∑_x R̃(a, x) R̃(b, x)^* = (U ⊗ Π(a, b))(β_T β_T^* ⊗ M)`. -/
theorem strBlk_gram_right (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T)
    {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hX : StrPassHyps M sort pc s cT) (a b : Xo) :
    ∑ x, strBlk M sort pc c cT a x * (strBlk M sort pc c cT b x)ᴴ =
      ((1 : Matrix Up Up ℂ) ⊗ₖ hostPi pc c s a b).submatrix (Equiv.prodAssoc Up Gh Gm) (Equiv.prodAssoc Up Gh Gm) *
        ((βT * βTᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  have hETE : ET * ET = ET := returning_idem (shoreKindCharts M) sort pc (padded T) H.hp
  obtain ⟨-, hr2⟩ := strRho_cuts (M := M) (c := c) (T := T) H.hp
  set wT : Xo → Xo → Matrix (Tp × Gm) (Gm × Up) ℂ := fun a x =>
    (passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιT with hwT
  set Bt := (βT ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Tp Gm).symm with hBt
  -- the sum of the inner products
  have hsum : ∑ x, passageBlock cT a x * rhoT * ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Eh Eh ℂ)) =
      rhoT * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b) := by
    have e : ∀ x, passageBlock cT a x * rhoT * ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Eh Eh ℂ)) =
        rhoT * ∑ z, (passageBlock cT z x * (passageBlock cT b x)ᴴ) ⊗ₖ passageBlock s a z := by
      intro x
      rw [hX.rho_block, Matrix.mul_assoc, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl fun x _ => e x, ← Matrix.mul_sum, Finset.sum_comm]
    simp only [← kron_sum_factor_left, hX.sum_adj]
    rw [Finset.sum_eq_single b (fun z _ hz => by rw [if_neg hz, Matrix.zero_kronecker]) (by simp), if_pos rfl,
      show ET ⊗ₖ passageBlock s a b = (ET ⊗ₖ E) * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_cut_left H.hU H.hEh hEE],
      ← Matrix.mul_assoc, hr2]
  have hinner : ∑ x, wT a x * (wT b x)ᴴ =
      ((rhoT * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id
        (Equiv.prodAssoc Tp Eh Gm).symm * ((1 : Matrix Tp Tp ℂ) ⊗ₖ ιN) := by
    have e : ∀ x, wT a x * (wT b x)ᴴ =
        ((passageBlock cT a x * rhoT * ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Eh Eh ℂ))) ⊗ₖ
          (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp Eh Gm).symm * ((1 : Matrix Tp Tp ℂ) ⊗ₖ ιN) := by
      intro x
      have hc : (passageBlock cT b x)ᴴ = ET * (passageBlock cT b x)ᴴ := by
        have := congrArg conjTranspose (hX.cut_right H.hp b x)
        rw [conjTranspose_mul, hX.herm] at this
        exact this.symm
      have hc' : (passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ) =
          (ET ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hc]
      rw [hwT]
      simp only
      rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      conv_lhs => rw [hc']
      rw [show (passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιT * (ιTᴴ * ((ET ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
            ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))) =
          (passageBlock cT a x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (ιT * ιTᴴ * (ET ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
            ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by simp only [Matrix.mul_assoc],
        hL.ins_frob, Matrix.mul_assoc _ _ ((passageBlock cT b x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)), Matrix.mul_assoc _ ((1 : Matrix Tp Tp ℂ) ⊗ₖ ιN),
        one_kron_mul_kron_one_comm,
        ← Matrix.mul_assoc ((rhoT ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp Eh Gm).symm),
        kron_one_sub_left_gen, ← Matrix.mul_assoc, kron_one_mul_sub_id]
      simp only [Matrix.mul_assoc]
    simp only [e, ← Matrix.sum_mul]
    rw [sum_submatrix, ← kron_sum_factor_left, hsum]
  have h1 : ∑ x, strBlk M sort pc c cT a x * (strBlk M sort pc c cT b x)ᴴ =
      Bt * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ∑ x, wT a x * (wT b x)ᴴ) * Btᴴ := by
    simp only [strBlk, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, kron_sum_factor_right,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hBt, hwT]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  -- the associativity of `β_T` against `ρ_T`
  have hassoc : βT * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rhoT * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b))) =
      ((1 : Matrix Up Up ℂ) ⊗ₖ βN).submatrix id (Equiv.prodAssoc Up Gh Eh) *
        ((1 : Matrix (Up × Gh) (Up × Gh) ℂ) ⊗ₖ passageBlock s a b) *
        (βT ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Tp Eh).symm := by
    rw [show (1 : Matrix Gh Gh ℂ) ⊗ₖ (rhoT * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b)) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ rhoT) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, ← hL.con_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_left H.hU H.hEh hEE a b, Matrix.mul_assoc,
      one_kron_sub_right_gen, ← Matrix.mul_assoc]
  rw [h1, hinner, show (1 : Matrix Gh Gh ℂ) ⊗ₖ (((rhoT * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b)) ⊗ₖ
      (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp Eh Gm).symm * ((1 : Matrix Tp Tp ℂ) ⊗ₖ ιN)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((rhoT * ((1 : Matrix Tp Tp ℂ) ⊗ₖ passageBlock s a b)) ⊗ₖ
        (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Tp Eh Gm).symm) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Tp Tp ℂ) ⊗ₖ ιN)) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, hBt, con_kron_one_mul_gen, hassoc,
    show ((((1 : Matrix Up Up ℂ) ⊗ₖ βN).submatrix id (Equiv.prodAssoc Up Gh Eh) *
        ((1 : Matrix (Up × Gh) (Up × Gh) ℂ) ⊗ₖ passageBlock s a b) *
        (βT ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Tp Eh).symm) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix
          id (assoc4 Gh Tp Eh Gm) =
        ((((1 : Matrix Up Up ℂ) ⊗ₖ βN).submatrix id (Equiv.prodAssoc Up Gh Eh) *
          ((1 : Matrix (Up × Gh) (Up × Gh) ℂ) ⊗ₖ passageBlock s a b)) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          ((βT ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Tp Eh).symm ⊗ₖ
            (1 : Matrix Gm Gm ℂ)).submatrix id (assoc4 Gh Tp Eh Gm) by
      rw [kron_one_mul_sub_id],
    Matrix.mul_assoc _ _ ((1 : Matrix Gh Gh ℂ) ⊗ₖ _), con_move_gen, ← Matrix.mul_assoc, cap_ins_assemble,
    Matrix.mul_assoc, sub_id_mul_adj, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hostPi, hostInsW]

/-- `Π` absorbs the cut `Q` of `H` on the right, on its entries. -/
theorem hostPi_Qcut_right (H : HostHyps pc c s) (a b : Xo) :
    hostPi pc c s a b * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = hostPi pc c s a b := by
  have hfull : hostPiFull pc c s * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ))) = hostPiFull pc c s := by
    have := congrArg conjTranspose (hostPiFull_Qcut H)
    rwa [conjTranspose_mul, hostPiFull_herm H, conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker,
      conjTranspose_one, H.hQh] at this
  rw [hostPiFull, blkMat_kron_one] at hfull
  ext p r
  exact congrFun (congrFun hfull (a, p)) (b, r)

/-- **The first Gram matrix of `R̃`**: `R̃^* R̃ = (Π ⊗ U) B_{YU}`. -/
theorem strPassT_gram_left (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T)
    {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hX : StrPassHyps M sort pc s cT) :
    (strPassT M sort pc c cT)ᴴ * strPassT M sort pc c cT =
      (hostPiFull pc c s ⊗ₖ (1 : Matrix Up Up ℂ)) * balanceWith sort (ractY (M := M) (Xo := Xo)) lU := by
  have hB : balanceWith sort (ractY (M := M) (Xo := Xo)) lU =
      passBlkL fun y x => if y = x then balanceWith sort (fun η => (1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) lU else 0 :=
    balanceWith_one_kron_blkL (D := Xo) (fun η => (1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) lU
  rw [strPassT_adj_mul, hostPiFull, blkMat_kron_one_blkL, hB, passBlkL_mul]
  congr 1
  funext y x
  conv_rhs => rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb, Matrix.mul_zero]) (by simp), if_pos rfl]
  rw [strBlk_gram H hL hX y x, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Gh Gm Up), Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id, one_kron_balanceWith_assoc]

/-- **The second Gram matrix of `R̃`**: `R̃ R̃^* = (U ⊗ Π) B_{UY}`. -/
theorem strPassT_gram_right (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T)
    {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hX : StrPassHyps M sort pc s cT) :
    strPassT M sort pc c cT * (strPassT M sort pc c cT)ᴴ =
      ((1 : Matrix Up Up ℂ) ⊗ₖ hostPiFull pc c s) * balanceWith sort rU (lactY (M := M) (Xo := Xo)) := by
  have hB : balanceWith sort rU (lactY (M := M) (Xo := Xo)) =
      passBlkR fun y x => if y = x then balanceWith sort rU (fun η => lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) else 0 :=
    balanceWith_one_kron_blkR (D := Xo) rU (fun η => lH η ⊗ₖ (1 : Matrix Gm Gm ℂ))
  have hQc : ∀ η, (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) := fun η => by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, adjLeft_adjRight_comm]
  rw [strPassT_mul_adj, hostPiFull, one_kron_blkMat_blkR, hB, passBlkR_mul]
  congr 1
  funext a b
  conv_rhs => rw [Finset.sum_eq_single b (fun z _ hz => by rw [if_neg hz, Matrix.mul_zero]) (by simp), if_pos rfl]
  rw [strBlk_gram_right H hL hX a b, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Up Gh Gm).symm,
    Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    strCon_gram H.hc H.hp H.hQi H.hPi H.h T hX.herm,
    show (balanceWith sort rU lH * ((1 : Matrix Up Up ℂ) ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (balanceWith sort rU lH ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (((1 : Matrix Up Up ℂ) ⊗ₖ Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Up Gh Gm).symm, balanceWith_kron_one_assoc', kron_assoc_sub,
    ← balanceWith_commute_right hQc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hostPi_Qcut_right H]

section Pass

variable {cT : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
  (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **`R̃` is cut to `Π` on its input**: `R̃ (Π ⊗ U) = R̃`. -/
theorem strPassT_cut_right (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT) :
    strPassT M sort pc c cT * (hostPiFull pc c s ⊗ₖ (1 : Matrix Up Up ℂ)) = strPassT M sort pc c cT := by
  set P1 := hostPiFull pc c s ⊗ₖ (1 : Matrix Up Up ℂ) with hP1
  set B := balanceWith sort (ractY (M := M) (Xo := Xo)) lU with hBd
  have hcomm : P1 * B = B * P1 :=
    balanceWith_commute_left (fun η => hostPiFull_ract η)
  have hPP : P1 * P1 = P1 := by rw [hP1, ← Matrix.mul_kronecker_mul, hostPiFull_idem H, Matrix.one_mul]
  have hBB : B * B = B := balanceWith_idem ractY_isRight isLeftActionOf_adjLeft
  have hP : (P1 * B) * (P1 * B) = P1 * B := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, ← hcomm, Matrix.mul_assoc, hBB, ← Matrix.mul_assoc, hPP]
  have h1 : strPassT M sort pc c cT * (P1 * B) = strPassT M sort pc c cT :=
    by classical exact mul_balance_of_gram _ _ (strPassT_gram_left H hL hX) hP
  calc strPassT M sort pc c cT * P1 = strPassT M sort pc c cT * (P1 * B) * P1 := by rw [h1]
    _ = strPassT M sort pc c cT * (P1 * B) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc P1, hPP]
    _ = _ := h1

/-- **`R̃` is cut to `Π` on its output**: `(U ⊗ Π) R̃ = R̃`. -/
theorem strPassT_cut_left (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT) :
    ((1 : Matrix Up Up ℂ) ⊗ₖ hostPiFull pc c s) * strPassT M sort pc c cT = strPassT M sort pc c cT := by
  set P1 := (1 : Matrix Up Up ℂ) ⊗ₖ hostPiFull pc c s with hP1
  set B := balanceWith sort rU (lactY (M := M) (Xo := Xo)) with hBd
  have hcomm : P1 * B = B * P1 :=
    balanceWith_commute_right (fun η => hostPiFull_lact η)
  have hPP : P1 * P1 = P1 := by rw [hP1, ← Matrix.mul_kronecker_mul, hostPiFull_idem H, Matrix.one_mul]
  have hBB : B * B = B := balanceWith_idem (isRightActionOf_adjRight _) lactY_isLeft
  have hP : (P1 * B) * (P1 * B) = P1 * B := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, ← hcomm, Matrix.mul_assoc, hBB, ← Matrix.mul_assoc, hPP]
  have hg := strPassT_gram_right H hL hX
  have hh : (P1 * B)ᴴ = P1 * B := by rw [← hg, conjTranspose_mul, conjTranspose_conjTranspose]
  have h1 : (P1 * B) * strPassT M sort pc c cT = strPassT M sort pc c cT :=
    by classical exact mul_eq_of_mul_adj _ _ hh hP hg
  calc P1 * strPassT M sort pc c cT = P1 * ((P1 * B) * strPassT M sort pc c cT) := by rw [h1]
    _ = (P1 * B) * strPassT M sort pc c cT := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    _ = _ := h1

theorem balanceWith_sandwich_left {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (rr : (Gs → ℂ) → Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ)
    (ll : (Gs → ℂ) → Matrix Z Z ℂ) :
    (iᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * balanceWith sort rr ll * (i ⊗ₖ (1 : Matrix Z Z ℂ)) =
      balanceWith sort (fun η => iᴴ * rr η * i) ll := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem balanceWith_sandwich_right {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]
    (i : Matrix (Xo × (Gh × Gm)) L ℂ) (rr : (Gs → ℂ) → Matrix Z Z ℂ)
    (ll : (Gs → ℂ) → Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ iᴴ) * balanceWith sort rr ll * ((1 : Matrix Z Z ℂ) ⊗ₖ i) =
      balanceWith sort rr (fun η => iᴴ * ll η * i) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem one_kron_mul_one_kron_mul {A₁ A₂ A₃ Z R' : Type} [Fintype A₂] [Fintype A₃] [Fintype Z] [DecidableEq Z]
    (a : Matrix A₁ A₂ ℂ) (b : Matrix A₂ A₃ ℂ) (X : Matrix (Z × A₃) R' ℂ) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ a) * (((1 : Matrix Z Z ℂ) ⊗ₖ b) * X) = ((1 : Matrix Z Z ℂ) ⊗ₖ (a * b)) * X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem kron_one_mul_kron_one_mul {A₁ A₂ A₃ Z R' : Type} [Fintype A₂] [Fintype A₃] [Fintype Z] [DecidableEq Z]
    (a : Matrix A₁ A₂ ℂ) (b : Matrix A₂ A₃ ℂ) (X : Matrix (A₃ × Z) R' ℂ) :
    (a ⊗ₖ (1 : Matrix Z Z ℂ)) * ((b ⊗ₖ (1 : Matrix Z Z ℂ)) * X) = ((a * b) ⊗ₖ (1 : Matrix Z Z ℂ)) * X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem strLiftPass_adj_mul {L : Type} [Fintype L] [DecidableEq L] (i : Matrix (Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T)
    (hX : StrPassHyps M sort pc s cT) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) :
    (strLiftPass M sort pc c cT i)ᴴ * strLiftPass M sort pc c cT i =
      balanceWith sort (fun η => iᴴ * ractY (M := M) (Xo := Xo) η * i) lU := by
  have hiPi : iᴴ * hostPiFull pc c s = iᴴ := by rw [← hii, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  simp only [strLiftPass, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc, one_kron_mul_one_kron_mul, hii]
  rw [← Matrix.mul_assoc ((1 : Matrix Up Up ℂ) ⊗ₖ hostPiFull pc c s), strPassT_cut_left H hL hX,
    ← Matrix.mul_assoc (strPassT M sort pc c cT)ᴴ, strPassT_gram_left H hL hX, Matrix.mul_assoc,
    kron_one_mul_kron_one_mul, hiPi, ← Matrix.mul_assoc, balanceWith_sandwich_left]
  simp only [Matrix.mul_assoc]

theorem strLiftPass_mul_adj {L : Type} [Fintype L] [DecidableEq L] (i : Matrix (Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T)
    (hX : StrPassHyps M sort pc s cT) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) :
    strLiftPass M sort pc c cT i * (strLiftPass M sort pc c cT i)ᴴ =
      balanceWith sort rU (fun η => iᴴ * lactY (M := M) (Xo := Xo) η * i) := by
  have hiPi : iᴴ * hostPiFull pc c s = iᴴ := by rw [← hii, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  simp only [strLiftPass, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc, kron_one_mul_kron_one_mul, hii]
  rw [← Matrix.mul_assoc (strPassT M sort pc c cT), strPassT_cut_right H hL hX,
    ← Matrix.mul_assoc (strPassT M sort pc c cT), strPassT_gram_right H hL hX, Matrix.mul_assoc,
    one_kron_mul_one_kron_mul, hiPi, ← Matrix.mul_assoc, balanceWith_sandwich_right]
  simp only [Matrix.mul_assoc]

theorem strLiftPass_left {L : Type} [Fintype L] [DecidableEq L] (i : Matrix (Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (H : HostHyps pc c s) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) (η : Gs → ℂ) :
    strLiftPass M sort pc c cT i * ((iᴴ * lactY (M := M) (Xo := Xo) η * i) ⊗ₖ (1 : Matrix Up Up ℂ)) =
      (lU η ⊗ₖ (1 : Matrix L L ℂ)) * strLiftPass M sort pc c cT i := by
  have hsl : i * (iᴴ * lactY (M := M) (Xo := Xo) η * i) = lactY η * i := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, range_slide hi (by rw [hii]; exact hostPiFull_lact η)]
  have k3 : (i ⊗ₖ (1 : Matrix Up Up ℂ)) * ((iᴴ * (lactY (M := M) (Xo := Xo) η * i)) ⊗ₖ (1 : Matrix Up Up ℂ)) =
      (lactY η ⊗ₖ (1 : Matrix Up Up ℂ)) * (i ⊗ₖ (1 : Matrix Up Up ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc iᴴ, hsl, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k4 : ((1 : Matrix Up Up ℂ) ⊗ₖ iᴴ) * (lU η ⊗ₖ (1 : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ)) =
      (lU η ⊗ₖ (1 : Matrix L L ℂ)) * ((1 : Matrix Up Up ℂ) ⊗ₖ iᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  simp only [strLiftPass, Matrix.mul_assoc]
  rw [k3, ← Matrix.mul_assoc (strPassT M sort pc c cT), strPassT_left, ← Matrix.mul_assoc ((1 : Matrix Up Up ℂ) ⊗ₖ iᴴ),
    ← Matrix.mul_assoc ((1 : Matrix Up Up ℂ) ⊗ₖ iᴴ), k4]
  simp only [Matrix.mul_assoc]

theorem strLiftPass_right {L : Type} [Fintype L] [DecidableEq L] (i : Matrix (Xo × ((CodeFamily.Tup (shoreFamily M) sort × strType q [false]) ×
      (CodeFamily.Tup (shoreFamily M) sort × strType q [true]))) L ℂ)
    (H : HostHyps pc c s) (hL : StrLiftLaws M sort pc c T) (hX : StrPassHyps M sort pc s cT)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c s) (η : Gs → ℂ) :
    strLiftPass M sort pc c cT i * ((1 : Matrix L L ℂ) ⊗ₖ rU η) =
      ((1 : Matrix Up Up ℂ) ⊗ₖ (iᴴ * ractY (M := M) (Xo := Xo) η * i)) * strLiftPass M sort pc c cT i := by
  have k5 : (i ⊗ₖ (1 : Matrix Up Up ℂ)) * ((1 : Matrix L L ℂ) ⊗ₖ rU η) =
      ((1 : Matrix (Xo × (Gh × Gm)) (Xo × (Gh × Gm)) ℂ) ⊗ₖ rU η) * (i ⊗ₖ (1 : Matrix Up Up ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  calc strLiftPass M sort pc c cT i * ((1 : Matrix L L ℂ) ⊗ₖ rU η)
      = ((1 : Matrix Up Up ℂ) ⊗ₖ (iᴴ * ractY (M := M) (Xo := Xo) η)) *
          (strPassT M sort pc c cT * (i ⊗ₖ (1 : Matrix Up Up ℂ))) := by
        simp only [strLiftPass, Matrix.mul_assoc]
        rw [k5, ← Matrix.mul_assoc (strPassT M sort pc c cT), strPassT_right]
        simp only [Matrix.mul_assoc, one_kron_mul_one_kron_mul]
    _ = ((1 : Matrix Up Up ℂ) ⊗ₖ (iᴴ * ractY (M := M) (Xo := Xo) η)) *
          (((1 : Matrix Up Up ℂ) ⊗ₖ (i * iᴴ)) * strPassT M sort pc c cT * (i ⊗ₖ (1 : Matrix Up Up ℂ))) := by
        rw [hii, strPassT_cut_left H hL hX]
    _ = _ := by
        simp only [strLiftPass, Matrix.mul_assoc, one_kron_mul_one_kron_mul]

end Pass

end Shores

end SymPlGH.Paper.Section15Steps
