module

public import SymPlGH.Evaluation.Odd.Record.LetterCopairTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure through the right leg of a central state

Lemma 15.17 (both traces of a morphism are endomorphisms of the unit, scalars on the component, so they agree; the
positive relative bends are standard), Lemma 13.19 (the passages).

Let `C : [] → w x` be the completion of a plain matrix `N : w → x` that is an isometry in its second leg,
`Σ_y conj N(y, t) N(y, t') = [t = t']`, and a bimodule state. Its value at the unit is `1_R ⊗ N`, and since it
commutes with the right action, `N` passes `R`: `c_{wx} (r ⊗ N) = N ⊗ r`
(`centralState_pass`). Write `ψ_r = (c_w ⊗ 1)(r ⊗ N)`; the passage law gives
`ψ_r = (1 ⊗ c_x^{-1})(N ⊗ r)`. With unitary passages, the cut closure of `1_w ⊗ A` through `C` has the trace of
`A` against the right action of the cut:

    tr (z · C^* (1 ⊗ A) C) = tr (A ∘ c_x^{-1} (1 ⊗ L_z) c_x)                (`trace_closure_right_of_isometry`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Reordering five nested finite sums. -/
theorem sum_reorder_five {M : Type} [AddCommMonoid M] {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ e, ∑ d, ∑ b, ∑ a, f a b c d e := by
  let σ : α × β × γ × δ × ε ≃ γ × ε × δ × β × α :=
    { toFun := fun p => (p.2.2.1, p.2.2.2.2, p.2.2.2.1, p.2.1, p.1)
      invFun := fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.2.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv σ (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun q => f q.2.2.2.2 q.2.2.2.1 q.1 q.2.2.1 q.2.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

/-- Moving the outermost of five nested finite sums inside. -/
theorem sum_rotate_five {M : Type} [AddCommMonoid M] {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, f a b c d e := by
  let σ : α × β × γ × δ × ε ≃ β × γ × δ × ε × α :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1)
      invFun := fun q => (q.2.2.2.2, q.1, q.2.1, q.2.2.1, q.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv σ (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun q => f q.2.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

/-- Reordering four nested finite sums. -/
theorem sum_reorder_four {M : Type} [AddCommMonoid M] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  let σ : α × β × γ × δ ≃ γ × δ × β × α :=
    { toFun := fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1)
      invFun := fun q => (q.2.2.2, q.2.2.1, q.1, q.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.sum_equiv σ (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun q => f q.2.2.2 q.2.2.1 q.1 q.2.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

/-- **A central completed state passes the reference**: `c_{wx}(r ⊗ N) = N ⊗ r`, in split coordinates. -/
theorem centralState_pass {w x : List (Fin R.letters)}
    (N : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim x) L.K)
    (hN : R.LeftComm laws (ocomplete laws (R.flatState N)))
    (y₁ : WordIdx R.letterDim w) (y₂ : WordIdx R.letterDim x) (v r : R.Reg) :
    ∑ z₁, ∑ z₂, ∑ t, (wordPassage (R.refPassage laws) w).c (y₁, t) (r, z₁) *
        (wordPassage (R.refPassage laws) x).c (y₂, v) (t, z₂) * N z₁ z₂ =
      if v = r then N y₁ y₂ else 0 := by
  set E := appendEquiv R.letterDim w x
  set Pv := wordPassage (R.refPassage laws) (w ++ x)
  have H0 : atUnit (R.regAlgebra laws) (ocomplete laws (R.flatState N)) =
      Pv.cinv * (R.flatState N ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (wordPassage (R.refPassage laws) []).c := by
    rw [ocomplete, completion_eq_leftExtend, atUnit_leftExtend]
    rfl
  have H1 := atUnit_ocomplete_state laws _ hN
  have H2 : Pv.c * atUnit (R.regAlgebra laws) (ocomplete laws (R.flatState N)) =
      (R.flatState N ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * (wordPassage (R.refPassage laws) []).c := by
    rw [H0, Matrix.mul_assoc, ← Matrix.mul_assoc Pv.c, Pv.c_cinv, Matrix.one_mul]
  rw [H1] at H2
  have h := congrFun (congrFun H2 (E.symm (y₁, y₂), v)) (r, ())
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at h
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)] at h
  simp only [ite_true] at h
  simp only [wordPassage, RefPassage.trivial, Matrix.of_apply, Fintype.sum_unique] at h
  have hPc : ∀ p q, Pv.c (E.symm p, v) (r, E.symm q) =
      ∑ t, (wordPassage (R.refPassage laws) w).c (p.1, t) (r, q.1) *
        (wordPassage (R.refPassage laws) x).c (p.2, v) (t, q.2) := by
    rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    rw [Expr.wordPassage_append_c]
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      Equiv.apply_symm_apply, E]
    exact RefPassage.cable_c_apply _ _ _ _ _ _ _ _
  rw [Fintype.sum_equiv E _ (fun p => Pv.c (E.symm (y₁, y₂), v) (r, E.symm p) * R.flatState N (E.symm p) ())
    (fun _ => by simp), Fintype.sum_prod_type] at h
  simp only [hPc, flatState, E, Equiv.apply_symm_apply] at h
  calc _ = ∑ z₁, ∑ z₂, (∑ t, (wordPassage (R.refPassage laws) w).c (y₁, t) (r, z₁) *
        (wordPassage (R.refPassage laws) x).c (y₂, v) (t, z₂)) * N z₁ z₂ := by simp only [Finset.sum_mul]
    _ = _ := by
      rw [h]
      split_ifs <;> simp


/-- **The first-leg passage of a central state**: `(c_w ⊗ 1)(r ⊗ N) = (1 ⊗ c_x^{-1})(N ⊗ r)`. -/
theorem centralState_psi {w x : List (Fin R.letters)}
    (N : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim x) L.K)
    (hN : R.LeftComm laws (ocomplete laws (R.flatState N)))
    (r : R.Reg) (y₁ : WordIdx R.letterDim w) (s : R.Reg) (y' : WordIdx R.letterDim x) :
    ∑ z₁, (wordPassage (R.refPassage laws) w).c (y₁, s) (r, z₁) * N z₁ y' =
      ∑ y₂, (wordPassage (R.refPassage laws) x).cinv (s, y') (y₂, r) * N y₁ y₂ := by
  set P := wordPassage (R.refPassage laws) w
  set P' := wordPassage (R.refPassage laws) x
  set ψ : R.Reg × WordIdx R.letterDim x → L.K := fun q => ∑ z₁, P.c (y₁, q.1) (r, z₁) * N z₁ q.2 with hψ
  have hc : P'.c *ᵥ ψ = fun p => if p.2 = r then N y₁ p.1 else 0 := by
    funext ⟨y₂, v⟩
    have h := centralState_pass laws N hN y₁ y₂ v r
    rw [← h]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, hψ, Finset.mul_sum]
    conv_lhs => enter [2, t]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, z₁]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have h1 : ψ = P'.cinv *ᵥ (P'.c *ᵥ ψ) := by rw [mulVec_mulVec, P'.cinv_c, one_mulVec]
  have h2 := congrFun h1 (s, y')
  rw [hc] at h2
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h2
  exact h2

/-- **The cut closure through the right leg of a central state isometric in its second leg.** -/
theorem trace_closure_right_of_isometry {w x : List (Fin R.letters)}
    (N : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim x) L.K)
    (hN : R.LeftComm laws (ocomplete laws (R.flatState N)))
    (hiso : ∀ t t', ∑ y, R.conj (N y t) * N y t' = if t = t' then 1 else 0)
    (z : R.Reg → L.K) (A : R.OMap x x) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws (ocomplete laws (R.flatState N)))
        (ocomp laws (otensor laws (oid laws w) A) (ocomplete laws (R.flatState N)))))) =
      Matrix.trace (atUnit (R.regAlgebra laws) A * ((wordPassage (R.refPassage laws) x).cinv *
        ((1 : Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim x) L.K) ⊗ₖ R.leftMul z) *
        (wordPassage (R.refPassage laws) x).c)) := by
  set P := wordPassage (R.refPassage laws) w with hP
  set P' := wordPassage (R.refPassage laws) x with hP'
  set E := appendEquiv R.letterDim w x
  set X0 := atUnit (R.regAlgebra laws) A
  set C0 := atUnit (R.regAlgebra laws) (ocomplete laws (R.flatState N))
  set Z := atUnit (R.regAlgebra laws) (otensor laws (oid laws w) A)
  set B := P'.cinv
  have hPu : P.cinv = R.adj P.c := wordPassage_cinv_eq_adj laws w
  have hB : P'.c = R.adj B := by
    rw [show B = R.adj P'.c from wordPassage_cinv_eq_adj laws x, R.adj_adj laws]
  have e1 : atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws (ocomplete laws (R.flatState N)))
        (ocomp laws (otensor laws (oid laws w) A) (ocomplete laws (R.flatState N))))) =
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) *
        (R.adj C0 * (Z * C0)) := by
    rw [atUnit_ocut]
    unfold ocomp
    rw [atUnit_compNode, atUnit_compNode, atUnit_oadj]
  have hC : ∀ q p, C0 q p = (if q.1 = p.1 then 1 else 0) * R.flatState N q.2 p.2 := fun q p => by
    show atUnit (R.regAlgebra laws) (ocomplete laws (R.flatState N)) q p = _
    rw [atUnit_ocomplete_state laws _ hN]
    rfl
  have hZ : ∀ r v r' v', Z (r, v) (r', v') = ∑ y₁, ∑ s, ∑ s₂, P.cinv (r, (E v).1) (y₁, s₂) *
      X0 (s₂, (E v).2) (s, (E v').2) * P.c (y₁, s) (r', (E v').1) := by
    intro r v r' v'
    show atUnit (R.regAlgebra laws) (otensor laws (oid laws w) A) (r, v) (r', v') = _
    rw [atUnit_otensor]
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, tensorConj,
      Matrix.of_apply, atUnit_oid_one laws, Matrix.one_mul]
    rfl
  set ψ : R.Reg → WordIdx R.letterDim w → R.Reg → WordIdx R.letterDim x → L.K :=
    fun r y₁ s y' => ∑ y, P.c (y₁, s) (r, y) * N y y' with hψ
  -- the closure entries
  have hT1 : ∀ r' r, (R.adj C0 * (Z * C0)) (r', ()) (r, ()) =
      ∑ v, R.conj (R.flatState N v ()) * ∑ v', Z (r', v) (r, v') * R.flatState N v' () := by
    intro r' r
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hC, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply, apply_ite R.conj, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single r' (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single r (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp
  have hT2 : ∀ r' r, (R.adj C0 * (Z * C0)) (r', ()) (r, ()) =
      ∑ y₁, ∑ s₂, ∑ x', R.conj (ψ r' y₁ s₂ x') * ∑ s, ∑ y', X0 (s₂, x') (s, y') * ψ r y₁ s y' := by
    intro r' r
    rw [hT1]
    rw [Fintype.sum_equiv E _ (fun p => R.conj (N p.1 p.2) * ∑ v', Z (r', E.symm p) (r, v') * R.flatState N v' ())
      (fun v => by simp [flatState, E])]
    simp only [Fintype.sum_prod_type]
    have hin : ∀ x₀ x', ∑ v', Z (r', E.symm (x₀, x')) (r, v') * R.flatState N v' () =
        ∑ y₁, ∑ s₂, P.cinv (r', x₀) (y₁, s₂) * ∑ s, ∑ y', X0 (s₂, x') (s, y') * ψ r y₁ s y' := by
      intro x₀ x'
      rw [Fintype.sum_equiv E _ (fun p => Z (r', E.symm (x₀, x')) (r, E.symm p) * N p.1 p.2)
        (fun v => by simp [flatState, E])]
      simp only [Fintype.sum_prod_type, hZ, Equiv.apply_symm_apply, hψ, Finset.sum_mul, Finset.mul_sum]
      rw [sum_reorder_five]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl
        fun s _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
      ring_nf
    simp only [hin]
    set W : WordIdx R.letterDim w → R.Reg → WordIdx R.letterDim x → L.K :=
      fun y₁ s₂ x' => ∑ s, ∑ y', X0 (s₂, x') (s, y') * ψ r y₁ s y' with hW
    have hψ' : ∀ y₁ s₂ x', R.conj (ψ r' y₁ s₂ x') = ∑ x₀, P.cinv (r', x₀) (y₁, s₂) * R.conj (N x₀ x') := by
      intro y₁ s₂ x'
      simp only [hψ, map_sum, map_mul, hPu, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply]
    simp only [hψ', Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_reorder_four]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl
      fun x' _ => Finset.sum_congr rfl fun x₀ _ => ?_
    ring_nf
  -- the second-leg isometry removes the inner letter
  have hcol : ∀ (a b : WordIdx R.letterDim x → L.K),
      ∑ y₁, R.conj (∑ y₂, a y₂ * N y₁ y₂) * ∑ y₃, b y₃ * N y₁ y₃ = ∑ y₂, R.conj (a y₂) * b y₂ := by
    intro a b
    calc ∑ y₁, R.conj (∑ y₂, a y₂ * N y₁ y₂) * ∑ y₃, b y₃ * N y₁ y₃
        = ∑ y₁, ∑ y₂, ∑ y₃, R.conj (a y₂) * b y₃ * (R.conj (N y₁ y₂) * N y₁ y₃) := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₃ _ => ?_
          rw [map_mul]
          ring_nf
      _ = ∑ y₂, ∑ y₃, ∑ y₁, R.conj (a y₂) * b y₃ * (R.conj (N y₁ y₂) * N y₁ y₃) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₂, ∑ y₃, R.conj (a y₂) * b y₃ * (if y₂ = y₃ then 1 else 0) := by
          refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₃ _ => ?_
          rw [← Finset.mul_sum, hiso]
      _ = ∑ y₂, R.conj (a y₂) * b y₂ := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hT3 : ∀ r' r, (R.adj C0 * (Z * C0)) (r', ()) (r, ()) =
      ∑ y₂, (R.adj B * (X0 * B)) (y₂, r') (y₂, r) := by
    intro r' r
    have hψB : ∀ r y₁ s y', ψ r y₁ s y' = ∑ y₂, B (s, y') (y₂, r) * N y₁ y₂ :=
      fun r y₁ s y' => centralState_psi laws N hN r y₁ s y'
    rw [hT2]
    simp only [Finset.mul_sum]
    rw [sum_rotate_five]
    have e : ∀ s₂ x' s y', ∑ y₁, R.conj (ψ r' y₁ s₂ x') * (X0 (s₂, x') (s, y') * ψ r y₁ s y') =
        X0 (s₂, x') (s, y') * ∑ y₂, R.conj (B (s₂, x') (y₂, r')) * B (s, y') (y₂, r) := by
      intro s₂ x' s y'
      rw [← hcol (fun y₂ => B (s₂, x') (y₂, r')) (fun y₂ => B (s, y') (y₂, r)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [hψB, hψB]
      ring_nf
    simp only [e]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply, Finset.mul_sum]
    conv_rhs => rw [sum_rotate_five]
    refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl
      fun s _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y₂ _ => ?_
    ring_nf
  -- the trace
  set K := (1 : Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim x) L.K) ⊗ₖ R.leftMul z
  have hr : Matrix.trace (X0 * (B * K * P'.c)) = Matrix.trace (R.adj B * (X0 * B) * K) := by
    rw [hB]
    calc Matrix.trace (X0 * (B * K * R.adj B)) = Matrix.trace (X0 * (B * K) * R.adj B) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (R.adj B * (X0 * (B * K))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (R.adj B * (X0 * B) * K) := by simp only [Matrix.mul_assoc]
  rw [e1, hr]
  set Mt := R.adj B * (X0 * B) with hMt
  set T := R.adj C0 * (Z * C0) with hT
  have hl : Matrix.trace ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) * T) =
      ∑ r, ∑ r', R.leftMul z r r' * ∑ y₂, Mt (y₂, r') (y₂, r) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_unique, mul_one, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    exact congrArg _ (hT3 r' r)
  have hrt : Matrix.trace (Mt * K) = ∑ y₂, ∑ r', ∑ r, Mt (y₂, r') (y₂, r) * R.leftMul z r r' := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, K, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp only [↓reduceIte]
  rw [hl, hrt]
  simp only [Finset.mul_sum]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => ?_
  ring_nf

variable {laws} in
include laws in
/-- **With standard bends the plain copairing is an isometry in its second leg.** -/
theorem copairMat_isometry_right (snake : R.Snake) (hb : R.StandardBends) {b : Fin R.letters}
    (t t' : WordIdx R.letterDim [b, R.dual b]) :
    ∑ y, R.conj (copairMat b y t) * copairMat b y t' = if t = t' then 1 else 0 := by
  obtain ⟨x₂, y₂, ⟨⟩⟩ := t
  obtain ⟨x₂', y₂', ⟨⟩⟩ := t'
  rw [sum_word2]
  have hiso : ∑ y, R.conj (R.cup b (x₂, (y, ())) ()) * R.cup b (x₂', (y, ())) () =
      if x₂ = x₂' then 1 else 0 := by
    have h2 := congrArg R.conj (R.cup_isometry snake hb b x₂ x₂')
    rw [map_sum] at h2
    simp only [map_mul, R.conj_conj laws] at h2
    rw [h2]
    split_ifs <;> simp
  calc ∑ x, ∑ y, R.conj (copairMat b (x, (y, ())) (x₂, (y₂, ()))) * copairMat b (x, (y, ())) (x₂', (y₂', ()))
      = ∑ x, ∑ y, (R.conj (R.cup b (x₂, (y, ())) ()) * R.cup b (x₂', (y, ())) ()) *
          (R.conj (R.cup b (x, (y₂, ())) ()) * R.cup b (x, (y₂', ())) ()) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [copairMat, Matrix.of_apply, map_mul]
        rw [hb, hb, R.conj_conj laws, R.conj_conj laws]
        ring
    _ = (∑ y, R.conj (R.cup b (x₂, (y, ())) ()) * R.cup b (x₂', (y, ())) ()) *
          ∑ x, R.conj (R.cup b (x, (y₂, ())) ()) * R.cup b (x, (y₂', ())) () := by
        rw [Finset.sum_comm, Finset.sum_mul_sum]
    _ = _ := by
        rw [hiso, R.cup_coisometry snake hb]
        by_cases h1 : x₂ = x₂' <;> by_cases h2 : y₂ = y₂' <;> simp [h1, h2]

variable (b : Fin R.letters)

/-- **The cut closure through the right leg of the copairing** (standard bends):
`tr (z · c^* (1 ⊗ A) c) = tr (A ∘ c_{bb^v}^{-1} (1 ⊗ L_z) c_{bb^v})`. -/
theorem trace_copairClosureRight (snake : R.Snake) (hb : R.StandardBends) (z : R.Reg → L.K)
    (A : R.OMap [b, R.dual b] [b, R.dual b]) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws (physCopair laws b))
        (ocomp laws (otensor laws (oid laws [b, R.dual b]) A) (physCopair laws b))))) =
      Matrix.trace (atUnit (R.regAlgebra laws) A * ((wordPassage (R.refPassage laws) [b, R.dual b]).cinv *
        ((1 : Matrix (WordIdx R.letterDim [b, R.dual b]) (WordIdx R.letterDim [b, R.dual b]) L.K) ⊗ₖ
          R.leftMul z) * (wordPassage (R.refPassage laws) [b, R.dual b]).c)) := by
  have hc : R.LeftComm laws (ocomplete laws (R.flatState (copairMat b))) := by
    rw [← physCopair_eq]
    exact (obimod_physCopair (laws := laws) (b := b)).2.1
  rw [physCopair_eq]
  exact trace_closure_right_of_isometry laws (copairMat b) hc (copairMat_isometry_right (laws := laws) snake hb) z A

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
