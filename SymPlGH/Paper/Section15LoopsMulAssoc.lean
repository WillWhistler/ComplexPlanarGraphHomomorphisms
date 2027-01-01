module

public import SymPlGH.Paper.Section15LoopsDoubledProduct
public import SymPlGH.Paper.Section15StepsSymmetryStrings
public import SymPlGH.Paper.Section15FrobeniusOfSpecial

@[expose] public section

/-!
# Section 15.12, Lemma 15.67: the product of the doubled wire is associative, in both orders of its letters

The product `m = (μ ⊗ μ)(1 ⊗ τ ⊗ 1)` of the string `[(b, false), (!b, false)]` (`𝖢 = F_R F_L` for `b = true`, the
string `F_L F_R` of `J′` for `b = false`), `τ` the passage of `F_{!b}` through `F_b`, is associative. The passage is
natural for the products of both wires (Lemma 15.25), that is, its blocks multiply as projections in both ways:

  `Σ_w τ_{(y,c),(x,w)} τ_{(w,c),(z,y')} = [x = z] τ_{(y,c),(x,y')}`,
  `Σ_β τ_{(a,β),(β',a₁)} τ_{(a,β₀),(β,a₂)} = [a₁ = a₂] τ_{(a,β₀),(β',a₁)}`,

and both sides of the associativity reduce to the same threefold sum
`Σ_{β,w} τ_{(a,β),(β₁,a₂)} τ_{(a,β₀),(β,w)} τ_{(w,β₀),(β₂,a₃)}`.

* `finePass_block_row`, `finePass_block_col`: the two laws of the blocks of `τ`;
* `finePass_assoc_entry`: `τ_{(a,β₀),(β₂,a₃)} τ_{(a,β₂),(β₁,a₂)} = τ_{(a,β₀),(β₁,a₂)} τ_{(a₂,β₀),(β₂,a₃)}`;
* `loopMul_assoc`: **the product of the doubled wire is associative**, for both `b`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The blocks of `τ` with one output multiply as projections:
`Σ_w τ_{(y,c),(x,w)} τ_{(w,c),(z,y')} = [x = z] τ_{(y,c),(x,y')}`. -/
theorem finePass_block_row (b : Bool) (y y' : fineWire d b) (c x z : fineWire d (!b)) :
    ∑ w, finePass d (!b) b (y, c) (x, w) * finePass d (!b) b (w, c) (z, y') =
      if x = z then finePass d (!b) b (y, c) (x, y') else 0 := by
  have e := congrFun (congrFun ((finePass_checkerboard d (!b) b).rowProduct c x z) y) y'
  simp only [Matrix.mul_apply, passageBlock] at e
  rw [e]
  split_ifs <;> rfl

/-- The blocks of `τ` with one input multiply as projections:
`Σ_β τ_{(a,β),(β',a₁)} τ_{(a,β₀),(β,a₂)} = [a₁ = a₂] τ_{(a,β₀),(β',a₁)}`. -/
theorem finePass_block_col (b : Bool) (a a₁ a₂ : fineWire d b) (β₀ β' : fineWire d (!b)) :
    ∑ β, finePass d (!b) b (a, β) (β', a₁) * finePass d (!b) b (a, β₀) (β, a₂) =
      if a₁ = a₂ then finePass d (!b) b (a, β₀) (β', a₁) else 0 := by
  have e := congrFun (congrFun ((finePass_adjoint_blocks d (!b) b).rowProduct a a₂ a₁) β₀) β'
  simp only [Matrix.mul_apply, passageBlock, Matrix.conjTranspose_apply] at e
  have e' := congrArg star e
  simp only [star_sum, star_mul, star_star] at e'
  have hr : ∀ p r, finePass d (!b) b p r = finePass d (!b) b r.swap p.swap := finePass_reflect d (!b) b
  calc ∑ β, finePass d (!b) b (a, β) (β', a₁) * finePass d (!b) b (a, β₀) (β, a₂)
      = ∑ β, finePass d (!b) b (a₁, β') (β, a) * finePass d (!b) b (a₂, β) (β₀, a) :=
        Finset.sum_congr rfl fun β _ => by
          rw [hr (a, β) (β', a₁), hr (a, β₀) (β, a₂)]
          rfl
    _ = _ := by
        rw [e']
        by_cases h : a₁ = a₂
        · subst h
          simp only [ite_true, passageBlock, Matrix.conjTranspose_apply, star_star]
          rw [hr]
          rfl
        · simp [h, Ne.symm h]

/-- **The entrywise associativity of `τ`**:
`τ_{(a,β₀),(β₂,a₃)} τ_{(a,β₂),(β₁,a₂)} = τ_{(a,β₀),(β₁,a₂)} τ_{(a₂,β₀),(β₂,a₃)}`. -/
theorem finePass_assoc_entry (b : Bool) (a a₂ a₃ : fineWire d b) (β₀ β₁ β₂ : fineWire d (!b)) :
    finePass d (!b) b (a, β₀) (β₂, a₃) * finePass d (!b) b (a, β₂) (β₁, a₂) =
      finePass d (!b) b (a, β₀) (β₁, a₂) * finePass d (!b) b (a₂, β₀) (β₂, a₃) := by
  set τ := finePass d (!b) b
  have L : τ (a, β₀) (β₂, a₃) * τ (a, β₂) (β₁, a₂) =
      ∑ β, ∑ w, τ (a, β) (β₁, a₂) * τ (a, β₀) (β, w) * τ (w, β₀) (β₂, a₃) := by
    have h1 : τ (a, β₀) (β₂, a₃) * τ (a, β₂) (β₁, a₂) =
        ∑ β, τ (a, β) (β₁, a₂) * (if β = β₂ then τ (a, β₀) (β, a₃) else 0) := by
      rw [Finset.sum_eq_single β₂ (fun β _ hβ => by simp [hβ]) (by simp)]
      simp [mul_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← finePass_block_row d b a a₃ β₀ β β₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have R : τ (a, β₀) (β₁, a₂) * τ (a₂, β₀) (β₂, a₃) =
      ∑ β, ∑ w, τ (a, β) (β₁, a₂) * τ (a, β₀) (β, w) * τ (w, β₀) (β₂, a₃) := by
    have h1 : τ (a, β₀) (β₁, a₂) * τ (a₂, β₀) (β₂, a₃) =
        ∑ w, (if a₂ = w then τ (a, β₀) (β₁, a₂) else 0) * τ (w, β₀) (β₂, a₃) := by
      rw [Finset.sum_eq_single a₂ (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← finePass_block_col d b a a₂ w β₀ β₁, Finset.sum_mul]
  rw [L, R]

/-- **The product of the doubled wire is associative** (Lemma 15.67), for both orders `b` of its two letters:
`m (m ⊗ 1) = m (1 ⊗ m)`. -/
theorem loopMul_assoc (b : Bool) :
    loopMul d b * multiplyFirstPair (loopMul d b) =
      loopMul d b * ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ loopMul d b) := by
  ext z ⟨u, v, w⟩
  rw [frob_mul_firstPair_apply, frob_mul_oneKron_apply, loopWire_sum, loopWire_sum]
  simp only [loopMul_apply, Equiv.apply_symm_apply]
  generalize loopPair d b z = zp
  generalize loopPair d b u = up
  generalize loopPair d b v = vp
  generalize loopPair d b w = wp
  obtain ⟨z₁, z₂⟩ := zp
  obtain ⟨u₁, u₂⟩ := up
  obtain ⟨v₁, v₂⟩ := vp
  obtain ⟨w₁, w₂⟩ := wp
  simp only [ite_and, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h1 : z₁ = u₁
  · subst h1
    by_cases h2 : z₂ = w₂
    · subst h2
      simp only [ite_true]
      exact finePass_assoc_entry d b z₁ v₁ w₁ z₂ u₂ v₂
    · simp [h2]
  · simp [h1]

/-- **The product of `F_L F_R`, the string of `J′`, is associative** (Lemma 15.67, `b = false`). -/
theorem loopMul_assoc_false :
    loopMul d false * multiplyFirstPair (loopMul d false) =
      loopMul d false * ((1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) ⊗ₖ
        loopMul d false) :=
  loopMul_assoc d false

/-! ### The two orders of the letters are conjugate by the passage `c_{R,L}` -/

/-- Exchange of the two pairs of a fourfold sum over four types. -/
theorem loopSwap_sum4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (F : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ c, ∑ b, ∑ e, F a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, F a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The passage `c_{R,L}` read on the loop strings**: from `F_R F_L` (`b = true`) to `F_L F_R` (`b = false`),
`c((φ, ψ), (ψ', φ'))` the passage of `F_R` through `F_L`. -/
def loopSwap : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord true)) ℂ :=
  Matrix.of fun z t => finePass d true false (loopPair d false z) (loopPair d true t)

theorem loopSwap_apply (z : stringWire d (loopWord false)) (t : stringWire d (loopWord true)) :
    loopSwap d z t = finePass d true false (loopPair d false z) (loopPair d true t) := rfl

theorem loopSwap_row (y y' : fineWire d false) (c x z : fineWire d true) :
    ∑ w : fineWire d false, finePass d true false (y, c) (x, w) * finePass d true false (w, c) (z, y') =
      if x = z then finePass d true false (y, c) (x, y') else 0 :=
  finePass_block_row d false y y' c x z

theorem loopSwap_col (a a₁ a₂ : fineWire d false) (β₀ β' : fineWire d true) :
    ∑ β : fineWire d true, finePass d true false (a, β) (β', a₁) * finePass d true false (a, β₀) (β, a₂) =
      if a₁ = a₂ then finePass d true false (a, β₀) (β', a₁) else 0 :=
  finePass_block_col d false a a₁ a₂ β₀ β'

theorem loopSwap_inv (p : fineWire d false × fineWire d true) (r : fineWire d false × fineWire d true) :
    ∑ x : fineWire d true, ∑ y : fineWire d false,
      finePass d true false p (x, y) * finePass d false true (x, y) r = if p = r then 1 else 0 := by
  have h := congrFun (congrFun (fine_passages d).2.2.1 p) r
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
  exact h

/-- **The entrywise conjugacy**: `c_{(φ,ψ),(ψ₁,φ₂)} τ_{(ψ₁,φ₂),(φ₁,ψ₂)} = c_{(φ,ψ₂),(ψ₁,φ₁)} c_{(φ,ψ),(ψ₂,φ₂)}`. -/
theorem loopSwap_entry (φ φ₁ φ₂ : fineWire d false) (ψ ψ₁ ψ₂ : fineWire d true) :
    finePass d true false (φ, ψ) (ψ₁, φ₂) * finePass d false true (ψ₁, φ₂) (φ₁, ψ₂) =
      finePass d true false (φ, ψ₂) (ψ₁, φ₁) * finePass d true false (φ, ψ) (ψ₂, φ₂) := by
  have e1 : ∀ (p₁ : fineWire d true) (p₂ : fineWire d false),
      (if ψ₁ = p₁ then (if p₂ = φ₂ then finePass d true false (φ, ψ) (ψ₁, p₂) else 0) else 0) =
        ∑ ψa : fineWire d true, ∑ φb : fineWire d false, finePass d true false (φ, ψ) (ψa, φ₂) *
          (finePass d true false (φ, ψa) (ψ₁, φb) * finePass d true false (φb, ψa) (p₁, p₂)) := by
    intro p₁ p₂
    symm
    calc ∑ ψa : fineWire d true, ∑ φb : fineWire d false, finePass d true false (φ, ψ) (ψa, φ₂) *
          (finePass d true false (φ, ψa) (ψ₁, φb) * finePass d true false (φb, ψa) (p₁, p₂))
        = ∑ ψa : fineWire d true, finePass d true false (φ, ψ) (ψa, φ₂) *
            (if ψ₁ = p₁ then finePass d true false (φ, ψa) (ψ₁, p₂) else 0) :=
          Finset.sum_congr rfl fun ψa _ => by rw [← Finset.mul_sum, loopSwap_row]
      _ = ∑ ψa : fineWire d true,
            (if ψ₁ = p₁ then finePass d true false (φ, ψa) (ψ₁, p₂) * finePass d true false (φ, ψ) (ψa, φ₂)
              else 0) :=
          Finset.sum_congr rfl fun ψa _ => by split_ifs <;> ring
      _ = _ := by
          by_cases h1 : ψ₁ = p₁
          · subst h1
            simp only [ite_true]
            exact loopSwap_col d φ p₂ φ₂ ψ ψ₁
          · simp [h1]
  calc finePass d true false (φ, ψ) (ψ₁, φ₂) * finePass d false true (ψ₁, φ₂) (φ₁, ψ₂)
      = ∑ p₁ : fineWire d true, ∑ p₂ : fineWire d false, finePass d false true (p₁, p₂) (φ₁, ψ₂) *
          (if ψ₁ = p₁ then (if p₂ = φ₂ then finePass d true false (φ, ψ) (ψ₁, p₂) else 0) else 0) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
    _ = ∑ p₁ : fineWire d true, ∑ p₂ : fineWire d false, ∑ ψa : fineWire d true, ∑ φb : fineWire d false,
          finePass d false true (p₁, p₂) (φ₁, ψ₂) * (finePass d true false (φ, ψ) (ψa, φ₂) *
          (finePass d true false (φ, ψa) (ψ₁, φb) * finePass d true false (φb, ψa) (p₁, p₂))) := by
        simp only [e1, Finset.mul_sum]
    _ = ∑ ψa : fineWire d true, ∑ φb : fineWire d false, ∑ p₁ : fineWire d true, ∑ p₂ : fineWire d false,
          finePass d false true (p₁, p₂) (φ₁, ψ₂) * (finePass d true false (φ, ψ) (ψa, φ₂) *
          (finePass d true false (φ, ψa) (ψ₁, φb) * finePass d true false (φb, ψa) (p₁, p₂))) :=
        loopSwap_sum4 _
    _ = ∑ ψa : fineWire d true, ∑ φb : fineWire d false, finePass d true false (φ, ψ) (ψa, φ₂) *
          finePass d true false (φ, ψa) (ψ₁, φb) * (if ((φb, ψa) : fineWire d false × fineWire d true) = (φ₁, ψ₂)
            then 1 else 0) := by
        refine Finset.sum_congr rfl fun ψa _ => Finset.sum_congr rfl fun φb _ => ?_
        rw [← loopSwap_inv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p₂ _ => by ring
    _ = _ := by
        simp only [Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

/-- `Σ_{ψa,φb} c_{(φ,ψ),(ψa,φb)} c_{(φ,ψa),(ψ₁,φ₁)} c_{(φb,ψ),(ψ₂,φ₂)} = c_{(φ,ψ₂),(ψ₁,φ₁)} c_{(φ,ψ),(ψ₂,φ₂)}`. -/
theorem loopSwap_pair_entry (φ φ₁ φ₂ : fineWire d false) (ψ ψ₁ ψ₂ : fineWire d true) :
    ∑ ψa : fineWire d true, ∑ φb : fineWire d false, finePass d true false (φ, ψ) (ψa, φb) *
      (finePass d true false (φ, ψa) (ψ₁, φ₁) * finePass d true false (φb, ψ) (ψ₂, φ₂)) =
      finePass d true false (φ, ψ₂) (ψ₁, φ₁) * finePass d true false (φ, ψ) (ψ₂, φ₂) := by
  calc ∑ ψa : fineWire d true, ∑ φb : fineWire d false, finePass d true false (φ, ψ) (ψa, φb) *
        (finePass d true false (φ, ψa) (ψ₁, φ₁) * finePass d true false (φb, ψ) (ψ₂, φ₂))
      = ∑ ψa : fineWire d true, finePass d true false (φ, ψa) (ψ₁, φ₁) *
          ∑ φb : fineWire d false, finePass d true false (φ, ψ) (ψa, φb) * finePass d true false (φb, ψ) (ψ₂, φ₂) :=
        Finset.sum_congr rfl fun ψa _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ ψa : fineWire d true, finePass d true false (φ, ψa) (ψ₁, φ₁) *
          (if ψa = ψ₂ then finePass d true false (φ, ψ) (ψa, φ₂) else 0) :=
        Finset.sum_congr rfl fun ψa _ => by rw [loopSwap_row]
    _ = _ := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`c_{R,L}` on the loop strings is unitary**: `c* c = 1`. -/
theorem loopSwap_iso : (loopSwap d)ᴴ * loopSwap d = 1 := by
  ext t t'
  have h := congrFun (congrFun ((fine_passages d).1 true false).2.1 (loopPair d true t)) (loopPair d true t')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at h
  rw [Matrix.mul_apply, loopWire_sum]
  simp only [Matrix.conjTranspose_apply, loopSwap_apply, Equiv.apply_symm_apply]
  refine h.trans ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  simp only [(loopPair d true).apply_eq_iff_eq]

/-- **`c_{R,L}` on the loop strings is unitary**: `c c* = 1`. -/
theorem loopSwap_coiso : loopSwap d * (loopSwap d)ᴴ = 1 := by
  ext z z'
  have h := congrFun (congrFun ((fine_passages d).1 true false).2.2.1 (loopPair d false z)) (loopPair d false z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at h
  rw [Matrix.mul_apply, loopWire_sum]
  simp only [Matrix.conjTranspose_apply, loopSwap_apply, Equiv.apply_symm_apply]
  refine h.trans ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  simp only [(loopPair d false).apply_eq_iff_eq]

/-- **`c_{R,L}` carries `𝟙` to `𝟙`.** -/
theorem loopSwap_ones : loopSwap d *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext z
  have un := ((fine_passages d).1 true false).2.2.2.2.2
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [loopWire_sum, Finset.sum_comm]
  simp only [loopSwap_apply, Equiv.apply_symm_apply]
  refine (Finset.sum_congr rfl fun x _ => un.first (loopPair d false z).1 (loopPair d false z).2 x).trans ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **`c_{R,L}` on the loop strings is realisable.** -/
theorem bankMap_loopSwap :
    BankMap (BankWire.string d (loopWord true)) (BankWire.string d (loopWord false)) (loopSwap d) := by
  have s0 : BankMap ((BankWire.fine d true).tens ((BankWire.fine d false).tens (BankWire.unit d)))
      ((BankWire.fine d true).tens (BankWire.fine d false)) _ :=
    (BankMap.id (BankWire.fine d true)).tens ((BankMap.id (BankWire.fine d false)).unitInR (d := d))
  have o : BankMap ((BankWire.fine d false).tens (BankWire.fine d true))
      ((BankWire.fine d false).tens ((BankWire.fine d true).tens (BankWire.unit d))) _ :=
    (BankMap.id (BankWire.fine d false)).tens ((BankMap.id (BankWire.fine d true)).unitOutR (d := d))
  have h := (s0.comp (bankMap_finePass d true false)).comp o
  refine h.congr ?_
  ext z t
  simp [loopSwap_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply]
  rfl

/-- **The passage `c_{R,L}` carries the product of `F_R F_L` to the product of `F_L F_R`**:
`c m = m' (c ⊗ c)`, so `m' = c m (c ⊗ c)*`. -/
theorem loopSwap_mul : loopSwap d * loopMul d true = loopMul d false * (loopSwap d ⊗ₖ loopSwap d) := by
  ext z ⟨u, v⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, loopWire_sum]
  simp only [loopWire_sum d false, Matrix.kroneckerMap_apply, loopMul_apply, loopSwap_apply,
    Equiv.apply_symm_apply]
  generalize loopPair d false z = zp
  generalize loopPair d true u = up
  generalize loopPair d true v = vp
  obtain ⟨φ, ψ⟩ := zp
  obtain ⟨ψ₁, φ₁⟩ := up
  obtain ⟨ψ₂, φ₂⟩ := vp
  simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc _ = finePass d true false (φ, ψ₂) (ψ₁, φ₁) * finePass d true false (φ, ψ) (ψ₂, φ₂) :=
        loopSwap_entry d φ φ₁ φ₂ ψ ψ₁ ψ₂
    _ = _ := (loopSwap_pair_entry d φ φ₁ φ₂ ψ ψ₁ ψ₂).symm


/-- `m' = c m (c ⊗ c)*`: the product of `F_L F_R` is the product of `F_R F_L` carried by `c_{R,L}`. -/
theorem loopMul_false_eq :
    loopMul d false = loopSwap d * loopMul d true * (loopSwap d ⊗ₖ loopSwap d)ᴴ := by
  rw [loopSwap_mul, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    loopSwap_coiso, Matrix.one_kronecker_one, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
