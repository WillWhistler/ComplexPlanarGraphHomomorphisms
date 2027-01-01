module

public import SymPlGH.Paper.Section15StepsLiftsHostCoords
public import SymPlGH.Paper.Section15StepsLiftsPadBalanced
public import SymPlGH.Paper.Section15StepsListStar
public import SymPlGH.Paper.Section15StepsLiftsEmpty

/-!
# Section 15.11, Lemma 15.43(iv): the maps of the Morita equivalence at a place

With `M = l(p_c)(𝒩 ⊗ V)`, `H = r(p_c)(𝒩 ⊗ Vᵛ)` and the normalised cap `a = m^{-1/2} ev : H ⊗_𝒩 M → 𝒩`,
`a a^* = 1` (§17.1 of the construction of the lift):

* `normCapN`: `a`, on `𝒩 ⊗ ∅`, with `normCapN_coiso`, `normCapN_cut`, `normCapN_left`, `normCapN_right`,
  `normCapN_balance` and the adjoint forms.
* `adj_comm_left`, `adj_comm_right`: a map that commutes with every action commutes, by its adjoint,
  with every action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Adjoints

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {A B Y : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]

/-- **A map that carries a left action to a left action carries them back by its adjoint**, for actions
that respect adjoints. -/
theorem adj_comm_left {lA : (F.Tup sort → ℂ) → Matrix A A ℂ} {lB : (F.Tup sort → ℂ) → Matrix B B ℂ}
    (hA : ∀ η η', (listLeft F sort η)ᴴ = listLeft F sort η' → (lA η)ᴴ = lA η')
    (hB : ∀ η η', (listLeft F sort η)ᴴ = listLeft F sort η' → (lB η)ᴴ = lB η')
    (f : Matrix B A ℂ) (hf : ∀ η, f * lA η = lB η * f) (η : F.Tup sort → ℂ) :
    fᴴ * lB η = lA η * fᴴ := by
  obtain ⟨η', h⟩ := listLeft_star F sort η
  have h' : (listLeft F sort η')ᴴ = listLeft F sort η := by rw [← h, conjTranspose_conjTranspose]
  have e := congrArg conjTranspose (hf η')
  rw [conjTranspose_mul, conjTranspose_mul, hA η' η h', hB η' η h'] at e
  exact e.symm

/-- **The same for right actions.** -/
theorem adj_comm_right {rA : (F.Tup sort → ℂ) → Matrix A A ℂ} {rB : (F.Tup sort → ℂ) → Matrix B B ℂ}
    (hA : ∀ η η', (listRight F sort η)ᴴ = listRight F sort η' → (rA η)ᴴ = rA η')
    (hB : ∀ η η', (listRight F sort η)ᴴ = listRight F sort η' → (rB η)ᴴ = rB η')
    (f : Matrix B A ℂ) (hf : ∀ η, f * rA η = rB η * f) (η : F.Tup sort → ℂ) :
    fᴴ * rB η = rA η * fᴴ := by
  obtain ⟨η', h⟩ := listRight_star F sort η
  have h' : (listRight F sort η')ᴴ = listRight F sort η := by rw [← h, conjTranspose_conjTranspose]
  have e := congrArg conjTranspose (hf η')
  rw [conjTranspose_mul, conjTranspose_mul, hA η' η h', hB η' η h'] at e
  exact e.symm

theorem adjLeft_respects (η η' : F.Tup sort → ℂ) (h : (listLeft F sort η)ᴴ = listLeft F sort η') :
    (adjLeft (Y := Y) F sort η)ᴴ = adjLeft F sort η' := by
  rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]

theorem adjRight_respects (P : F.Carrier Y) (η η' : F.Tup sort → ℂ) (h : (listRight F sort η)ᴴ = listRight F sort η') :
    (adjRight F sort P η)ᴴ = adjRight F sort P η' := by
  rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

theorem kron_one_respects {X : Type} [Fintype X] [DecidableEq X] {f : Matrix A A ℂ} {g : Matrix A A ℂ}
    (h : fᴴ = g) : (f ⊗ₖ (1 : Matrix X X ℂ))ᴴ = g ⊗ₖ (1 : Matrix X X ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, h]

theorem one_kron_respects {X : Type} [Fintype X] [DecidableEq X] {f : Matrix A A ℂ} {g : Matrix A A ℂ}
    (h : fᴴ = g) : ((1 : Matrix X X ℂ) ⊗ₖ f)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ g := by
  rw [conjTranspose_kronecker, conjTranspose_one, h]

end Adjoints

section Ext

variable {R A₁ A₂ A₃ A₄ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
  [Fintype A₃] [DecidableEq A₃] [Fintype A₄] [DecidableEq A₄]

/-- Two maps on `(A₁ ⊗ A₂) ⊗ (A₃ ⊗ A₄)` that agree on the product vectors agree. -/
theorem matrix_ext_prod4 {X Y : Matrix R ((A₁ × A₂) × (A₃ × A₄)) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ) (x₄ : A₄ → ℂ),
      X *ᵥ (fun p => (x₁ p.1.1 * x₂ p.1.2) * (x₃ p.2.1 * x₄ p.2.2)) =
        Y *ᵥ (fun p => (x₁ p.1.1 * x₂ p.1.2) * (x₃ p.2.1 * x₄ p.2.2))) : X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1 1) (Pi.single j.1.2 1) (Pi.single j.2.1 1) (Pi.single j.2.2 1)) r
  have hs : (fun p : (A₁ × A₂) × (A₃ × A₄) =>
      ((Pi.single j.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1 * (Pi.single j.1.2 (1 : ℂ) : A₂ → ℂ) p.1.2) *
      ((Pi.single j.2.1 (1 : ℂ) : A₃ → ℂ) p.2.1 * (Pi.single j.2.2 (1 : ℂ) : A₄ → ℂ) p.2.2)) = Pi.single j 1 := by
    funext p
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

variable {A₅ : Type} [Fintype A₅] [DecidableEq A₅]

/-- Two maps on `((A₁ ⊗ A₂) ⊗ (A₃ ⊗ A₄)) ⊗ A₅` that agree on the product vectors agree. -/
theorem matrix_ext_prod5 {X Y : Matrix R (((A₁ × A₂) × (A₃ × A₄)) × A₅) ℂ}
    (h : ∀ (x₁ : A₁ → ℂ) (x₂ : A₂ → ℂ) (x₃ : A₃ → ℂ) (x₄ : A₄ → ℂ) (x₅ : A₅ → ℂ),
      X *ᵥ (fun p => ((x₁ p.1.1.1 * x₂ p.1.1.2) * (x₃ p.1.2.1 * x₄ p.1.2.2)) * x₅ p.2) =
        Y *ᵥ (fun p => ((x₁ p.1.1.1 * x₂ p.1.1.2) * (x₃ p.1.2.1 * x₄ p.1.2.2)) * x₅ p.2)) : X = Y := by
  ext r j
  have e := congrFun (h (Pi.single j.1.1.1 1) (Pi.single j.1.1.2 1) (Pi.single j.1.2.1 1) (Pi.single j.1.2.2 1)
    (Pi.single j.2 1)) r
  have hs : (fun p : ((A₁ × A₂) × (A₃ × A₄)) × A₅ =>
      (((Pi.single j.1.1.1 (1 : ℂ) : A₁ → ℂ) p.1.1.1 * (Pi.single j.1.1.2 (1 : ℂ) : A₂ → ℂ) p.1.1.2) *
      ((Pi.single j.1.2.1 (1 : ℂ) : A₃ → ℂ) p.1.2.1 * (Pi.single j.1.2.2 (1 : ℂ) : A₄ → ℂ) p.1.2.2)) *
        (Pi.single j.2 (1 : ℂ) : A₅ → ℂ) p.2) = Pi.single j 1 := by
    funext p
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, f⟩ := p
    obtain ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, f'⟩ := j
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at e
  exact e

end Ext

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc

/-- **The normalised cap** `a = c^{-1/2} ev : H ⊗_𝒩 M → 𝒩`, on `𝒩 ⊗ ∅`. -/
def normCapN : Matrix G0 (Gh × Gm) ℂ :=
  ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • legCap (shoreKindCharts M) sort pc).submatrix Prod.fst id

theorem normCapN_coiso (hc : 0 < c)
    (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1) :
    normCapN M sort pc c * (normCapN M sort pc c)ᴴ = 1 := by
  have e := SymPlGH.Paper.Section15Steps.normCap_coiso M sort pc c hc h
  ext p p'
  have e' := congrFun (congrFun e p.1) p'.1
  simp only [normCapN, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id] at e' ⊢
  rw [e']
  have hp : p.2 = p'.2 := Subsingleton.elim (α := Unit) _ _
  simp only [Matrix.one_apply, Prod.ext_iff, hp, and_true]

theorem nil_one_entry (u u' : strType q []) : (1 : Matrix (strType q []) (strType q []) ℂ) u u' = 1 := by
  obtain rfl : u = u' := Subsingleton.elim (α := Unit) u u'
  exact Matrix.one_apply_eq u

theorem submatrix_fst_mul_right {A A' : Type} [Fintype A] (L : Matrix Gs A ℂ) (B : Matrix A A' ℂ) :
    L.submatrix (Prod.fst : G0 → Gs) id * B = (L * B).submatrix (Prod.fst : G0 → Gs) id := by
  rw [Matrix.submatrix_mul L B Prod.fst id id Function.bijective_id, Matrix.submatrix_id_id]

/-- A map of `𝒩` before a map onto `𝒩`, read on `𝒩 ⊗ ∅`. -/
theorem submatrix_fst_mul {A : Type} [Fintype A] (Λ : Matrix Gs Gs ℂ) (L : Matrix Gs A ℂ) :
    (Λ * L).submatrix (Prod.fst : G0 → Gs) id =
      (Λ ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) * L.submatrix (Prod.fst : G0 → Gs) id := by
  ext p r
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    sum_strNil]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [nil_one_entry, mul_one]

theorem normCapN_cut (hQ : Qh * Qh = Qh) (hP : Pm * Pm = Pm) :
    normCapN M sort pc c * (Qh ⊗ₖ Pm) = normCapN M sort pc c := by
  unfold normCapN
  rw [submatrix_fst_mul_right, Matrix.smul_mul, legCap_cut M sort pc hQ hP]

theorem normCapN_left (η : Gs → ℂ) :
    normCapN M sort pc c * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      adjLeft (Y := strType q []) (shoreFamily M) sort η * normCapN M sort pc c := by
  unfold normCapN
  rw [submatrix_fst_mul_right, Matrix.smul_mul, legCap_left M sort pc η, ← Matrix.mul_smul,
    submatrix_fst_mul]

theorem normCapN_right (η : Gs → ℂ) :
    normCapN M sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η * normCapN M sort pc c := by
  unfold normCapN
  rw [submatrix_fst_mul_right, Matrix.smul_mul, legCap_right M sort pc η, ← Matrix.mul_smul,
    submatrix_fst_mul]
  rw [adjRight_nil (shoreKindCharts M)]

theorem normCapN_balance (hy : ∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc)
    (η : Gs → ℂ) :
    normCapN M sort pc c * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [false]) η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      normCapN M sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjLeft (Y := strType q [true]) (shoreFamily M) sort η) := by
  unfold normCapN
  rw [submatrix_fst_mul_right, submatrix_fst_mul_right, Matrix.smul_mul, Matrix.smul_mul,
    legCap_balance M sort pc hy η]

/-- The concatenation onto the empty second string is the right action. -/
theorem strConcat_nilRight_mulVec (A : Gm → ℂ) (lam : Gs → ℂ) :
    strConcatTo (shoreKindCharts M) sort [true] [] [true] rfl *ᵥ (fun r => A r.1 * lam r.2.1) =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) lam *ᵥ A := by
  have hr := isRightActionOf_adjRight (Y := strType q [true]) (sort := sort) ((shoreKindCharts M).strCarrier [true])
  funext p
  obtain ⟨g, t⟩ := p
  have h := strConcat_mulVec_apply (shoreKindCharts M) sort [true] [] (fun r => A r.1 * lam r.2.1) g t
  refine h.trans ?_
  have ht : (strAppendEquiv [true] [] t).1 = t := rfl
  rw [ht, hr.expand lam, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : (fun r : Gm => A r * lam a) = lam a • A := by
    funext r; rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The reassociation `(M ⊗ H) ⊗ (M ⊗ H) ≅ (M ⊗ (H ⊗ M)) ⊗ H`. -/
def mhAssoc : (Gm × Gh) × (Gm × Gh) ≃ (Gm × (Gh × Gm)) × Gh :=
  ((Equiv.prodAssoc Gm Gh (Gm × Gh)).trans (Equiv.prodCongr (Equiv.refl Gm) (Equiv.prodAssoc Gh Gm Gh).symm)).trans
    (Equiv.prodAssoc Gm (Gh × Gm) Gh).symm

/-- **The product of the host in the coordinates `M ⊗ H`**, as a map: `μ_{MH} = (ρ_M ⊗ 1)(P ⊗ ev ⊗ Q)`. -/
def hostMulMH : Matrix (Gm × Gh) ((Gm × Gh) × (Gm × Gh)) ℂ :=
  (strConcatTo (shoreKindCharts M) sort [true] [] [true] rfl ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
    (((Pm ⊗ₖ (legCap (shoreKindCharts M) sort pc).submatrix (Prod.fst : G0 → Gs) id) ⊗ₖ Qh).submatrix id
      (mhAssoc M sort))

theorem hostMulMH_mulVec (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) :
    hostMulMH M sort pc *ᵥ (fun p => (x₁ p.1.1 * y₁ p.1.2) * (x₂ p.2.1 * y₂ p.2.2)) =
      fun r => (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])
          (legCap (shoreKindCharts M) sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) *ᵥ (Pm *ᵥ x₁)) r.1 * (Qh *ᵥ y₂) r.2 := by
  have hv : (fun p : (Gm × Gh) × (Gm × Gh) => (x₁ p.1.1 * y₁ p.1.2) * (x₂ p.2.1 * y₂ p.2.2)) ∘ (mhAssoc M sort).symm =
      fun r => (fun u : Gm × (Gh × Gm) => x₁ u.1 * (fun w : Gh × Gm => y₁ w.1 * x₂ w.2) u.2) r.1 * y₂ r.2 := by
    funext r
    obtain ⟨⟨m, ⟨h, m'⟩⟩, h'⟩ := r
    simp only [Function.comp, mhAssoc, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm,
      Equiv.refl_apply]
    ring
  have hl : (legCap (shoreKindCharts M) sort pc).submatrix (Prod.fst : G0 → Gs) id *ᵥ (fun w : Gh × Gm => y₁ w.1 * x₂ w.2) =
      fun g : G0 => (legCap (shoreKindCharts M) sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) g.1 := by
    funext g; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
  unfold hostMulMH
  rw [← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv, hv, Function.comp_id,
    kron_mulVec_prodVec (Pm ⊗ₖ (legCap (shoreKindCharts M) sort pc).submatrix (Prod.fst : G0 → Gs) id) Qh
      (fun u : Gm × (Gh × Gm) => x₁ u.1 * (fun w : Gh × Gm => y₁ w.1 * x₂ w.2) u.2) y₂,
    kron_mulVec_prodVec Pm ((legCap (shoreKindCharts M) sort pc).submatrix (Prod.fst : G0 → Gs) id) x₁
      (fun w : Gh × Gm => y₁ w.1 * x₂ w.2), hl, kron_mulVec_prodVec (strConcatTo (shoreKindCharts M) sort [true] [] [true] rfl)
    (1 : Matrix Gh Gh ℂ) (fun r : Gm × G0 => (Pm *ᵥ x₁) r.1 *
      (legCap (shoreKindCharts M) sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) r.2.1), Matrix.one_mulVec,
    strConcat_nilRight_mulVec]

local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

/-- **The product of the host in the coordinates `M ⊗ H`**, as an identity of maps:
`m_E (ε ⊗ ε) = E ε μ_{MH}`. -/
theorem hostMul_concat_mat : hostMul M sort pc * (εE ⊗ₖ εE) = E * εE * hostMulMH M sort pc := by
  refine matrix_ext_prod4 fun x₁ y₁ x₂ y₂ => ?_
  rw [← Matrix.mulVec_mulVec, kron_mulVec_prodVec εE εE (fun r => x₁ r.1 * y₁ r.2) (fun r => x₂ r.1 * y₂ r.2),
    hostMul_concat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hostMulMH_mulVec]

end Shores

end SymPlGH.Paper.Section15Steps
