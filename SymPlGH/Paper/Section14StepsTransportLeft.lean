module

public import SymPlGH.Paper.Section14StepsTransportWire

/-!
# The transport commutes with the passages of its colour (Section 14.6, "Carrying a base vector past a wire",
`The left colour')

For displacement wires `𝕄`, `𝕹` with `π(𝕏 ⊗ 𝕄) ⊆ 𝕹 ⊗ 𝕏` (`Maps`), the restriction `π` (`transR`) satisfies
`P_{zx}[𝕹𝕏] π = π P_{zx}[𝕏𝕄]` with `P_{zx}[𝕏𝕄] = ∑_{x'} L_{x'x} ⊗ P_{zx'}[𝕄]` and
`P_{zx}[𝕹𝕏] = ∑_{x'} P_{x'x}[𝕹] ⊗ L_{zx'}` (`transR_left`). The proof: (14.cprod) turns (14.chart) for `𝕄` into
`π_X(a, b) L_{x'a} = ∑_{z''} L_{z''b} π_{P_{z''x'}X}(a, b)` (`pastC_chart`); with (14.chart) for `𝕹` and the injectivity of
a column (`col_zero`) this is `∑_{x''} (P_{z'x''}[𝕹] ⊗ 1) π (L_{x'x''} ⊗ 1) = ∑_{z''} (1 ⊗ L_{z''z'}) π (1 ⊗ P_{z''x'}[𝕄])`
(`transR_key`), and the orthogonality in the rows and the columns gives the claim.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsBaseVector
  SymPlGH.Paper.StepsDisplacementRuns
open scoped Matrix Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
  {L : ι → ι → Matrix X X ℂ} {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem pastC_linear {κ : Type} [Fintype κ] (c : κ → ℂ) (Z : κ → Matrix ι ι ℂ) (a b : ι) :
    pastC L (∑ i, c i • Z i) a b = ∑ i, c i • pastC L (Z i) a b := by
  unfold pastC
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  calc ∑ x, ∑ x', ∑ i, (c i * Z i x x') • (L x' b * L x a)
      = ∑ x, ∑ i, ∑ x', (c i * Z i x x') • (L x' b * L x a) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pastC_add (Z Z' : Matrix ι ι ℂ) (a b : ι) : pastC L (Z + Z') a b = pastC L Z a b + pastC L Z' a b := by
  simp only [pastC, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem pastC_dlt_mul (hL : PassageBlocks L) (x' : ι) (Z : Matrix ι ι ℂ) (a b : ι) :
    pastC L (dlt x' * Z) a b = pastC L Z a b * L x' a := by
  rw [pastC_mul hL]
  simp only [pastC_delta hL, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem pastC_mul_dlt (hL : PassageBlocks L) (z : ι) (Z : Matrix ι ι ℂ) (a b : ι) :
    pastC L (Z * dlt z) a b = L z b * pastC L Z a b := by
  rw [pastC_mul hL]
  simp only [pastC_delta hL, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

theorem pastC_sumMat {κ : Type} [Fintype κ] (Z : κ → Matrix ι ι ℂ) (a b : ι) :
    pastC L (∑ i, Z i) a b = ∑ i, pastC L (Z i) a b := by
  have := pastC_linear (L := L) (fun _ => (1 : ℂ)) Z a b
  simpa using this

/-- **(14.chart) carried by the transport**: `π_X(a, b) L_{x'a} = ∑_{z''} L_{z''b} π_{P_{z''x'}X}(a, b)`. -/
theorem pastC_chart (hL : PassageBlocks L) (M : DisplacementWire A) (c : Fin r → ℂ) (x' a b : ι) :
    pastC L (elt M c) a b * L x' a = ∑ z, L z b * pastC L (elt M (StepsDisplacement.pass M z x' *ᵥ c)) a b := by
  rw [← pastC_dlt_mul hL, chart M x' c, pastC_sumMat]
  exact Finset.sum_congr rfl fun z _ => pastC_mul_dlt hL z _ a b

theorem elt_pass_single (M : DisplacementWire A) (z x' : ι) (g : Fin r) :
    elt M (StepsDisplacement.pass M z x' *ᵥ Pi.single g 1) = ∑ g', StepsDisplacement.pass M z x' g' g • basis M g' := by
  simp [elt, Matrix.mulVec, dotProduct, Pi.single_apply]

section Kron

variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] {T : Type} [Fintype T]

theorem tr_kron_one_mul_apply (B : Matrix P P ℂ) (Y : Matrix (P × Q) T ℂ) (p : P) (q : Q) (t : T) :
    ((B ⊗ₖ (1 : Matrix Q Q ℂ)) * Y) (p, q) t = ∑ p', B p p' * Y (p', q) t := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hq]) (by simp)]
  simp [kroneckerMap_apply]

theorem tr_one_kron_mul_apply (B : Matrix Q Q ℂ) (Y : Matrix (P × Q) T ℂ) (p : P) (q : Q) (t : T) :
    (((1 : Matrix P P ℂ) ⊗ₖ B) * Y) (p, q) t = ∑ q', B q q' * Y (p, q') t := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun q' _ => by
    simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm hp]) (by simp)]
  simp [kroneckerMap_apply]

theorem tr_mul_kron_one_apply (Y : Matrix T (P × Q) ℂ) (B : Matrix P P ℂ) (t : T) (p : P) (q : Q) :
    (Y * (B ⊗ₖ (1 : Matrix Q Q ℂ))) t (p, q) = ∑ p', Y t (p', q) * B p' p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_eq_single q (fun q' _ hq => by simp [kroneckerMap_apply, Matrix.one_apply, hq]) (by simp)]
  simp [kroneckerMap_apply]

theorem tr_mul_one_kron_apply (Y : Matrix T (P × Q) ℂ) (B : Matrix Q Q ℂ) (t : T) (p : P) (q : Q) :
    (Y * ((1 : Matrix P P ℂ) ⊗ₖ B)) t (p, q) = ∑ q', Y t (p, q') * B q' q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun q' _ => by
    simp [kroneckerMap_apply, Matrix.one_apply, hp]) (by simp)]
  simp [kroneckerMap_apply]

end Kron

theorem elt_transR [Nonempty ι] {M N : DisplacementWire A} (hmaps : Maps L M N) (g : Fin r) (ν μ : X) :
    elt N (fun h => transR L M N (h, μ) (ν, g)) = ymat L (basis M g) ν μ := by
  rw [transR_expand hmaps g ν μ]; rfl

theorem elt_apply_sum {κ : Type} [Fintype κ] (N : DisplacementWire A) (c : κ → ℂ) (v : κ → Fin r → ℂ) (a b : ι) :
    elt N (fun h => ∑ i, c i * v i h) a b = ∑ i, c i * elt N (v i) a b := by
  have := elt_sum_smul N c v
  have e : (fun h => ∑ i, c i * v i h) = ∑ i, c i • v i := by
    funext h; simp [Finset.sum_apply]
  rw [e, this, Matrix.sum_apply]
  simp

/-- **The key identity of the left colour**:
`∑_{x''} (P_{z'x''}[𝕹] ⊗ 1) π (L_{x'x''} ⊗ 1) = ∑_{z''} (1 ⊗ L_{z''z'}) π (1 ⊗ P_{z''x'}[𝕄])`. -/
theorem transR_key [Nonempty ι] (hL : PassageBlocks L) {M N : DisplacementWire A} (hmaps : Maps L M N)
    (x' z' : ι) :
    ∑ x'', (StepsDisplacement.pass N z' x'' ⊗ₖ (1 : Matrix X X ℂ)) * transR L M N *
        (L x' x'' ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
      ∑ z'', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z'' z') * transR L M N *
        ((1 : Matrix X X ℂ) ⊗ₖ StepsDisplacement.pass M z'' x') := by
  ext ⟨h, μ⟩ ⟨ν, g⟩
  set t : X → Fin r → ℂ := fun ν' h' => transR L M N (h', μ) (ν', g)
  have hu : ∀ h, (∑ x'', (StepsDisplacement.pass N z' x'' ⊗ₖ (1 : Matrix X X ℂ)) * transR L M N *
        (L x' x'' ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) (h, μ) (ν, g) =
      ∑ x'', ∑ ν', L x' x'' ν' ν * (StepsDisplacement.pass N z' x'' *ᵥ t ν') h := by
    intro h
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x'' _ => ?_
    rw [tr_mul_kron_one_apply]
    simp only [tr_kron_one_mul_apply, Matrix.mulVec, dotProduct, t, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hu' : ∀ h, (∑ z'', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z'' z') * transR L M N *
        ((1 : Matrix X X ℂ) ⊗ₖ StepsDisplacement.pass M z'' x')) (h, μ) (ν, g) =
      ∑ z'', ∑ μ', L z'' z' μ μ' * ∑ g', StepsDisplacement.pass M z'' x' g' g * transR L M N (h, μ') (ν, g') := by
    intro h
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun z'' _ => ?_
    rw [tr_mul_one_kron_apply]
    simp only [tr_one_kron_mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have elt_single : elt M (Pi.single g 1) = basis M g := by
    simp [elt, Pi.single_apply]
  set u : Fin r → ℂ := fun h => (∑ x'', (StepsDisplacement.pass N z' x'' ⊗ₖ (1 : Matrix X X ℂ)) * transR L M N *
        (L x' x'' ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) (h, μ) (ν, g) with hudef
  set u' : Fin r → ℂ := fun h => (∑ z'', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z'' z') * transR L M N *
        ((1 : Matrix X X ℂ) ⊗ₖ StepsDisplacement.pass M z'' x')) (h, μ) (ν, g) with hu'def
  have colU : ∀ a, elt N u a z' = (pastC L (basis M g) a z' * L x' a) μ ν := by
    intro a
    rw [elt_apply]
    simp only [hudef, hu, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e1 : ∀ x'', ∑ h, ∑ ν', L x' x'' ν' ν * (StepsDisplacement.pass N z' x'' *ᵥ t ν') h * basis N h a z' =
        ∑ ν', L x' x'' ν' ν * elt N (StepsDisplacement.pass N z' x'' *ᵥ t ν') a z' := fun x'' => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      rw [elt_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e1, pass_apply_col, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e2 : ∀ ν', elt N (t ν') a z' = pastC L (basis M g) a z' μ ν' := fun ν' => by
      have := congrFun (congrFun (elt_transR hmaps g ν' μ) a) z'
      rw [show t ν' = fun h => transR L M N (h, μ) (ν', g) from rfl, this]
      rfl
    simp only [e2, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have colU' : ∀ a, elt N u' a z' =
      (∑ z'', L z'' z' * pastC L (elt M (StepsDisplacement.pass M z'' x' *ᵥ Pi.single g 1)) a z') μ ν := by
    intro a
    rw [elt_apply]
    simp only [hu'def, hu', Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.sum_apply, elt_pass_single, pastC_linear, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun z'' _ => ?_
    have e3 : ∀ μ' g', ∑ h, transR L M N (h, μ') (ν, g') * basis N h a z' = pastC L (basis M g') a z' μ' ν :=
      fun μ' g' => by
        have := congrFun (congrFun (elt_transR hmaps g' ν μ') a) z'
        rw [elt_apply] at this
        rw [this]; rfl
    calc ∑ h, ∑ μ', L z'' z' μ μ' * (∑ g', StepsDisplacement.pass M z'' x' g' g * transR L M N (h, μ') (ν, g')) *
          basis N h a z'
        = ∑ μ', L z'' z' μ μ' * ∑ g', StepsDisplacement.pass M z'' x' g' g *
            ∑ h, transR L M N (h, μ') (ν, g') * basis N h a z' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ' _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [e3]
  have key : u = u' := by
    have hz := col_zero N (u - u') z' fun a => by
      rw [show elt N (u - u') a z' = elt N u a z' - elt N u' a z' by simp [elt_apply, Finset.sum_sub_distrib, sub_mul]]
      rw [colU, colU', ← pastC_chart hL M (Pi.single g 1) x' a z', elt_single, sub_self]
    exact sub_eq_zero.mp hz
  exact congrFun key h


theorem sum_kron_left' {κ P Q : Type} [Fintype κ] (A : κ → Matrix P P ℂ) (B : Matrix Q Q ℂ) :
    ∑ i, A i ⊗ₖ B = (∑ i, A i) ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem sum_kron_right' {κ P Q : Type} [Fintype κ] (A : Matrix P P ℂ) (B : κ → Matrix Q Q ℂ) :
    ∑ i, A ⊗ₖ B i = A ⊗ₖ ∑ i, B i := by
  ext ⟨a, b⟩ ⟨c, e⟩; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem sum_row_mul (hL : PassageBlocks L) (x'' x : ι) :
    ∑ x', L x' x'' * L x' x = if x'' = x then 1 else 0 := by
  simp only [row_mul hL]
  split_ifs with h
  · subst h; exact hL.col x''
  · simp

theorem collapse_right (hL : PassageBlocks L) {T : Type} [Fintype T] (x : ι)
    (F : ι → Matrix T (X × Fin r) ℂ) :
    ∑ x', (∑ x'', F x'' * (L x' x'' ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) * (L x' x ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
      F x := by
  simp only [Matrix.sum_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, sum_kron_left', sum_row_mul hL]
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb, zero_kronecker, Matrix.mul_zero]) (by simp)]
  rw [if_pos rfl, one_kronecker_one, Matrix.mul_one]

theorem collapse_left (hL : PassageBlocks L) {T : Type} [Fintype T] (z : ι)
    (G : ι → Matrix (Fin r × X) T ℂ) :
    ∑ z', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z z') * ∑ z'', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z'' z') * G z'' =
      G z := by
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul, sum_kron_right', sum_col_mul hL]
  rw [Finset.sum_eq_single z (fun b _ hb => by rw [if_neg (Ne.symm hb), kronecker_zero, Matrix.zero_mul]) (by simp)]
  rw [if_pos rfl, one_kronecker_one, Matrix.one_mul]

/-- **The transport commutes with the passages of the colour**: `P_{zx}[𝕹𝕏] π = π P_{zx}[𝕏𝕄]`. -/
theorem transR_left [Nonempty ι] (hL : PassageBlocks L) {M N : DisplacementWire A} (hmaps : Maps L M N)
    (z x : ι) :
    (∑ x', StepsDisplacement.pass N x' x ⊗ₖ L z x') * transR L M N =
      transR L M N * ∑ x', L x' x ⊗ₖ StepsDisplacement.pass M z x' := by
  set Q : ι → Matrix (X × Fin r) (X × Fin r) ℂ := fun z'' => ∑ x', L x' x ⊗ₖ StepsDisplacement.pass M z'' x'
  have S1 : ∀ z', (StepsDisplacement.pass N z' x ⊗ₖ (1 : Matrix X X ℂ)) * (transR L M N) =
      ∑ z'', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z'' z') * ((transR L M N) * Q z'') := by
    intro z'
    rw [← collapse_right hL x (fun x'' => (StepsDisplacement.pass N z' x'' ⊗ₖ (1 : Matrix X X ℂ)) * (transR L M N))]
    simp only [transR_key hL hmaps]
    simp only [Q, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
    rw [Finset.sum_comm]
  calc (∑ x', StepsDisplacement.pass N x' x ⊗ₖ L z x') * (transR L M N)
      = ∑ z', ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ L z z') * ((StepsDisplacement.pass N z' x ⊗ₖ (1 : Matrix X X ℂ)) * (transR L M N)) := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (transR L M N) * Q z := by
        simp only [S1]
        exact collapse_left hL z (fun z'' => (transR L M N) * Q z'')

end SymPlGH.Paper.StepsTransport
