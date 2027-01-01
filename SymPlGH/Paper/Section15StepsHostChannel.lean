module

public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Problem.SupportedUnitaryHostExpectation
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut
public import SymPlGH.Problem.CurrentCodeMapBankShore
public import SymPlGH.Problem.CurrentCodeMapBankTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure of a wire beside a label wire (Lemma 15.27(i), (ii))

Let `D` be a one-site label wire with a real isometric chart `J`, and `U` a wire with an
isometric chart `K` on any word, whose identity is realisable. For a realisable map `W` of
`D ⊗ U`, the map `Z ↦ tr_U (W (Z ⊗ 1) W^*)` on the matrices of `D`, read on the pair `D ⊗ Dᵛ`,
is realisable: `W` beside its dual transpose `W̄`, with the cup of `U` inserted between the two
copies of `U` and its adjoint closing them (`hostChannel_mem`). It is `|U|` times the host channel
`unitaryHostChannel W`, which is therefore realisable (`unitaryHostChannel_mem`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

section Charts

theorem opc_apply {n m : ℕ} {X Y : Type} (A : Matrix (Fin n → Colour) X ℂ)
    (B : Matrix (Fin m → Colour) Y ℂ) (x : Fin (n + m) → Colour) (i : X) (j : Y) :
    orderedProductChart A B x (i, j) =
      A (fun t => x (Fin.castAdd m t)) i * B (fun t => x (Fin.natAdd n t)) j := rfl

theorem rdc_apply {n : ℕ} {X : Type} (A : Matrix (Fin n → Colour) X ℂ) (x : Fin n → Colour) (i : X) :
    reverseDualProbeChart A x i = star (A (x ∘ Fin.rev) i) := rfl

end Charts

section Currents

theorem neg_rev_zero {n : ℕ} : (fun i : Fin n => -(0 : Fin n → R.PortCurrent) i.rev) = 0 := by
  funext i
  simp

theorem append_zero_zero {a b : ℕ} :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem elim0_zero : (Fin.elim0 : Fin 0 → R.PortCurrent) = 0 := by
  funext i
  exact i.elim0

end Currents

section Words

variable {α : Type}

theorem word_mid {k : ℕ} (a : Fin 1 → α) (b : Fin k → α) (h : 1 + ((k + k) + 1) = (1 + k) + (1 + k)) :
    Fin.append (Fin.append a b) (Fin.append a b ∘ Fin.rev) ∘ Fin.cast h =
      Fin.append a (Fin.append (Fin.append b (b ∘ Fin.rev)) (a ∘ Fin.rev)) := by
  funext j
  refine Fin.addCases (fun t => ?_) (fun t' => ?_) j
  · rw [Function.comp_apply, Fin.append_left,
      show Fin.cast h (Fin.castAdd ((k + k) + 1) t) = Fin.castAdd (1 + k) (Fin.castAdd k t) from
        Fin.ext (by simp), Fin.append_left, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.addCases (fun u => ?_) (fun v => ?_) t'
    · rw [Fin.append_left]
      refine Fin.addCases (fun w => ?_) (fun w => ?_) u
      · rw [Function.comp_apply, Fin.append_left,
          show Fin.cast h (Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd k w))) =
            Fin.castAdd (1 + k) (Fin.natAdd 1 w) from Fin.ext (by simp), Fin.append_left,
          Fin.append_right]
      · rw [Function.comp_apply, Fin.append_right,
          show Fin.cast h (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd k w))) =
            Fin.natAdd (1 + k) ⟨w.val, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right, Function.comp_apply,
          show Fin.rev (⟨w.val, by omega⟩ : Fin (1 + k)) = Fin.natAdd 1 (Fin.rev w) from
            Fin.ext (by simp [Fin.rev]; omega), Fin.append_right]
        rfl
    · rw [Fin.append_right, Function.comp_apply,
        show Fin.cast h (Fin.natAdd 1 (Fin.natAdd (k + k) v)) = Fin.natAdd (1 + k) ⟨k, by omega⟩ from
          Fin.ext (by simp; omega), Fin.append_right, Function.comp_apply, Function.comp_apply,
        show Fin.rev (⟨k, by omega⟩ : Fin (1 + k)) = Fin.castAdd k (0 : Fin 1) from
          Fin.ext (by simp [Fin.rev]; omega),
        Fin.append_left, show Fin.rev v = 0 from Subsingleton.elim _ _]

theorem word_pair (x : α) (h : 2 = 1 + (0 + 1)) :
    Fin.append (fun _ : Fin 1 => x) (Fin.append (Fin.elim0 : Fin 0 → α) ((fun _ : Fin 1 => x) ∘ Fin.rev)) ∘
      Fin.cast h = Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => x) := by
  funext j
  have e : ∀ m : Fin (1 + 1), Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => x) m = x := by
    intro m
    refine Fin.addCases (fun t => ?_) (fun t => ?_) m
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  rw [e, Function.comp_apply]
  refine Fin.addCases (fun t => ?_) (fun t => ?_) (Fin.cast h j)
  · simp
  · rw [Fin.append_right]
    refine Fin.addCases (fun u => u.elim0) (fun u => ?_) t
    simp

end Words

section Host

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {k : ℕ}

/-- **The closure of `U` in `W ⊗ W̄`**: the map `Z ↦ tr_U (W (Z ⊗ 1) W^*)` on the matrices of `D`,
read on the pair `D ⊗ Dᵛ`. -/
def closedPair (W : Matrix (I × Z) (I × Z) ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun p q => ∑ z, ∑ z', W (p.1, z) (q.1, z') * star (W (p.2, z) (q.2, z'))

omit [Fintype I] [DecidableEq I] [Nonempty I] [DecidableEq Z] in
theorem closedPair_eq (W : Matrix (I × Z) (I × Z) ℂ) :
    closedPair W = (Fintype.card Z : ℂ) • unitaryHostChannel W := by
  have hZ : (Fintype.card Z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [closedPair, unitaryHostChannel, normalizedGramChannel, adjacentChoiOperator,
    unitaryHostKraus, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]

/-- The reassociation of `(D ⊗ U) ⊗ (D ⊗ U)ᵛ` into `D ⊗ ((U ⊗ Uᵛ) ⊗ Dᵛ)`. -/
def midEquiv : I × ((Z × Z) × I) ≃ (I × Z) × (I × Z) where
  toFun x := ((x.1, x.2.1.1), (x.2.2, x.2.1.2))
  invFun y := (y.1.1, ((y.1.2, y.2.2), y.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem midChart (J : Matrix (Fin 1 → Colour) I ℂ) (K : Matrix (Fin k → Colour) Z ℂ)
    (h : 1 + ((k + k) + 1) = (1 + k) + (1 + k)) :
    (orderedProductChart (orderedProductChart J K) (reverseDualProbeChart (orderedProductChart J K))).submatrix
        (fun pins => pins ∘ Fin.cast h.symm) midEquiv =
      orderedProductChart J (orderedProductChart (orderedProductChart K (reverseDualProbeChart K))
        (reverseDualProbeChart J)) := by
  ext x ⟨i, ⟨z, w⟩, i'⟩
  simp only [Matrix.submatrix_apply, opc_apply, rdc_apply, midEquiv, Equiv.coe_fn_mk,
    Function.comp_apply]
  have e1 : (fun t : Fin 1 => x (Fin.cast h.symm (Fin.castAdd (1 + k) (Fin.castAdd k t)))) =
      fun t => x (Fin.castAdd (k + k + 1) t) := by
    funext t; congr 1
  have e2 : (fun t : Fin k => x (Fin.cast h.symm (Fin.castAdd (1 + k) (Fin.natAdd 1 t)))) =
      fun t => x (Fin.natAdd 1 (Fin.castAdd 1 (Fin.castAdd k t))) := by
    funext t; congr 1
  have e3 : (fun t : Fin 1 => x (Fin.cast h.symm (Fin.natAdd (1 + k) (Fin.castAdd k t).rev))) =
      (fun t => x (Fin.natAdd 1 (Fin.natAdd (k + k) t))) ∘ Fin.rev := by
    funext t; simp only [Function.comp_apply]; congr 1; ext; simp [Fin.rev]; omega
  have e4 : (fun t : Fin k => x (Fin.cast h.symm (Fin.natAdd (1 + k) (Fin.natAdd 1 t).rev))) =
      (fun t => x (Fin.natAdd 1 (Fin.castAdd 1 (Fin.natAdd k t)))) ∘ Fin.rev := by
    funext t; simp only [Function.comp_apply]; congr 1; ext; simp [Fin.rev]; omega
  rw [e1, e2, e3, e4, star_mul]
  ring

/-- `D ⊗ D` as `D ⊗ (𝟙 ⊗ Dᵛ)`. -/
def pairEquiv : I × I ≃ I × (Unit × I) where
  toFun x := (x.1, ((), x.2))
  invFun y := (y.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem pairChart (J : Matrix (Fin 1 → Colour) I ℂ) (real : ∀ x i, star (J x i) = J x i)
    (h : 2 = 1 + (0 + 1)) :
    (orderedProductChart J (orderedProductChart emptyPacketChart (reverseDualProbeChart J))).submatrix
        (fun pins => pins ∘ Fin.cast h.symm) pairEquiv = orderedProductChart J J := by
  rw [reverseDualProbeChart_oneSite J real]
  ext x ⟨i, i'⟩
  simp only [Matrix.submatrix_apply, opc_apply, pairEquiv, Equiv.coe_fn_mk, Function.comp_apply,
    emptyPacketChart, Matrix.of_apply, one_mul]
  congr 2
  funext t; congr 1; ext; simp

/-- The cup of `U` inserted between `D` and `Dᵛ`. -/
def cupInsert : Matrix (I × ((Z × Z) × I)) (I × (Unit × I)) ℂ :=
  (1 : Matrix I I ℂ) ⊗ₖ ((coordinateCupColumn : Matrix (Z × Z) Unit ℂ) ⊗ₖ (1 : Matrix I I ℂ))

/-- `W` beside its dual transpose, reassociated. -/
def besideDual (W : Matrix (I × Z) (I × Z) ℂ) : Matrix (I × ((Z × Z) × I)) (I × ((Z × Z) × I)) ℂ :=
  (W ⊗ₖ (Wᴴ)ᵀ).submatrix midEquiv midEquiv

omit [Nonempty I] [Nonempty Z] in
theorem closedPair_sandwich (W : Matrix (I × Z) (I × Z) ℂ) :
    ((Matrix.conjTranspose (cupInsert (I := I) (Z := Z)) * besideDual W * cupInsert :
      Matrix (I × (Unit × I)) (I × (Unit × I)) ℂ)).submatrix pairEquiv pairEquiv = closedPair W := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  show ((Matrix.conjTranspose (cupInsert (I := I) (Z := Z)) * besideDual W * cupInsert :
      Matrix (I × (Unit × I)) (I × (Unit × I)) ℂ)) (pairEquiv (i, i')) (pairEquiv (j, j')) = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cupInsert, besideDual, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, coordinateCupColumn, Matrix.of_apply, pairEquiv,
    midEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Matrix.transpose_apply, closedPair]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_mul, Finset.mul_sum,
    apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_comm]

/-- **The closure of a wire beside a one-site label wire is realisable.** For a realisable map `W`
of `D ⊗ U`, `D` a one-site wire with a real isometric chart and `U` any wire with an isometric chart
and a realisable identity, the map `Z ↦ tr_U (W (Z ⊗ 1) W^*)`, read on `D ⊗ Dᵛ`, is realisable:
`W` beside its dual transpose, with the cup of `U` between the two copies of `U` and its adjoint
closing them. -/
theorem closedPair_mem (side : Bool) (wU : Fin k → Bool) (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (real : ∀ x i, star (J x i) = J x i) (isoJ : Jᴴ * J = 1) (isoK : Kᴴ * K = 1)
    (wireJ : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (wireK : (1 : Matrix Z Z ℂ) ∈ R.currentCodeMapBank wU wU 0 0 K K)
    {W : Matrix (I × Z) (I × Z) ℂ}
    (actual : W ∈ R.currentCodeMapBank (Fin.append (fun _ : Fin 1 => side) wU)
      (Fin.append (fun _ : Fin 1 => side) wU) 0 0 (orderedProductChart J K) (orderedProductChart J K)) :
    closedPair W ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := by
  have adj := R.currentCodeMapBank_adjoint M edge left right conj keep actual
  have bar := R.currentCodeMapBank_dualTranspose adj
  rw [neg_rev_zero] at bar
  have par := R.currentCodeMapBank_parallel actual bar
  rw [append_zero_zero] at par
  have cup := R.currentCodeMapBank_bendIdentity K wireK
  rw [neg_rev_zero, append_zero_zero, bentCupInclusion_eq_orderedProductChart] at cup
  have dJ := R.currentCodeMapBank_dualWire wireJ
  rw [neg_rev_zero] at dJ
  have L := R.currentCodeMapBank_parallel wireJ (R.currentCodeMapBank_parallel cup dJ)
  rw [elim0_zero, append_zero_zero, append_zero_zero, append_zero_zero, append_zero_zero] at L
  have h : 1 + ((k + k) + 1) = (1 + k) + (1 + k) := by omega
  have z1 : (0 : Fin ((1 + k) + (1 + k)) → R.PortCurrent) ∘ Fin.cast h = 0 := rfl
  have X := R.currentCodeMapBank_recastCuts par h h (word_mid _ wU h) (word_mid _ wU h)
    z1 z1 midEquiv midEquiv (midChart J K h) (midChart J K h)
  have iso := orderedProductChart_isometry J _ isoJ (orderedProductChart_isometry _ _
    (orderedProductChart_isometry K _ isoK (reverseDualProbeChart_isometry K isoK))
    (reverseDualProbeChart_isometry J isoJ))
  have XL := R.currentCodeMapBank_series (by convert iso) L X
  have Ladj := R.currentCodeMapBank_adjoint M edge left right conj keep L
  have Ψ := R.currentCodeMapBank_series (by convert iso) XL Ladj
  have h2 : 2 = 1 + (0 + 1) := by omega
  have z2 : (0 : Fin (1 + (0 + 1)) → R.PortCurrent) ∘ Fin.cast h2 = 0 := rfl
  have fin := R.currentCodeMapBank_recastCuts Ψ h2 h2 (word_pair side h2) (word_pair side h2)
    z2 z2 pairEquiv pairEquiv (pairChart J real h2) (pairChart J real h2)
  rw [← closedPair_sandwich]
  convert fin using 1
  rw [Matrix.mul_assoc]
  rfl

/-- **The host channel of a realisable map of `D ⊗ U` is realisable** on the pair `D ⊗ Dᵛ`. -/
theorem unitaryHostChannel_mem (side : Bool) (wU : Fin k → Bool) (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (real : ∀ x i, star (J x i) = J x i) (isoJ : Jᴴ * J = 1) (isoK : Kᴴ * K = 1)
    (wireJ : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (wireK : (1 : Matrix Z Z ℂ) ∈ R.currentCodeMapBank wU wU 0 0 K K)
    {W : Matrix (I × Z) (I × Z) ℂ}
    (actual : W ∈ R.currentCodeMapBank (Fin.append (fun _ : Fin 1 => side) wU)
      (Fin.append (fun _ : Fin 1 => side) wU) 0 0 (orderedProductChart J K) (orderedProductChart J K)) :
    unitaryHostChannel W ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J) := by
  have h := R.currentCodeMapBank_invNatSmul
    (closedPair_mem side wU J K M conj keep edge left right real isoJ isoK wireJ wireK actual)
    (Fintype.card_ne_zero : Fintype.card Z ≠ 0)
  rw [closedPair_eq, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul] at h
  exact h

end Host

section Dual

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]
  {k : ℕ}

theorem append_rev_cast' {S : Type} {n m : ℕ} (x : Fin n → S) (y : Fin m → S) :
    (Fin.append x y ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm m n) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext i
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

omit [DecidableEq I] [Nonempty I] [DecidableEq Z] [Nonempty Z] in
/-- **A map of `U ⊗ D` read as a map of `D ⊗ Uᵛ`**: the dual transpose, with the two factors
exchanged. -/
theorem dualSwap_mem (side : Bool) (wU : Fin k → Bool) (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (real : ∀ x i, star (J x i) = J x i)
    {Q : Matrix (Z × I) (Z × I) ℂ}
    (actual : Q ∈ R.currentCodeMapBank (Fin.append wU (fun _ : Fin 1 => side))
      (Fin.append wU (fun _ : Fin 1 => side)) 0 0 (orderedProductChart K J) (orderedProductChart K J)) :
    Qᵀ.submatrix (Equiv.prodComm I Z) (Equiv.prodComm I Z) ∈ R.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => side) (wU ∘ Fin.rev)) (Fin.append (fun _ : Fin 1 => side) (wU ∘ Fin.rev))
      0 0 (orderedProductChart J (reverseDualProbeChart K)) (orderedProductChart J (reverseDualProbeChart K)) := by
  have turned := R.currentCodeMapBank_dualTranspose actual
  rw [neg_rev_zero] at turned
  have site : ((fun _ : Fin 1 => side) ∘ Fin.rev) = fun _ : Fin 1 => side := rfl
  have chart := reverseDualProbeChart_orderedProductChart K J
  rw [reverseDualProbeChart_oneSite J real] at chart
  have w := append_rev_cast' wU (fun _ : Fin 1 => side)
  rw [site] at w
  have z : (0 : Fin (k + 1) → R.PortCurrent) ∘ Fin.cast (Nat.add_comm 1 k) = 0 := rfl
  exact R.currentCodeMapBank_recastCuts turned (Nat.add_comm 1 k) (Nat.add_comm 1 k) w w z z
    (Equiv.prodComm I Z) (Equiv.prodComm I Z) chart chart

omit [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
/-- The pair bank of a real one-site chart is closed under the exchange of the two factors. -/
theorem pairSwap_mem (side : Bool) (J : Matrix (Fin 1 → Colour) I ℂ) (real : ∀ x i, star (J x i) = J x i)
    {T : Matrix (I × I) (I × I) ℂ}
    (actual : T ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J)) :
    T.submatrix (Equiv.prodComm I I) (Equiv.prodComm I I) ∈ R.currentCodeMapBank (neutralChannelWord side)
      (neutralChannelWord side) 0 0 (orderedProductChart J J) (orderedProductChart J J) := by
  have turnRead : (adjacentChoiOperator (adjacentChoiOperator T))ᵀ =
      T.submatrix (Equiv.prodComm I I) (Equiv.prodComm I I) := by
    ext p q
    rfl
  rw [← turnRead]
  exact R.currentCodeMapBank_transposeNeutral J real
    (R.currentCodeMapBank_adjacentChoi J real (R.currentCodeMapBank_adjacentChoi J real actual))

/-- The Kraus family `B_{st} = (Q)_{(s, ·), (t, ·)}` of a map `Q` of `U ⊗ D`, as the columns of one
matrix: `Φ_Q(Z) = ∑_{s,t} B_{st} Z B_{st}^*`. -/
def blockKraus (Q : Matrix (Z × I) (Z × I) ℂ) : Matrix (I × I) (Z × Z) ℂ :=
  Matrix.of fun p z => Q (z.1, p.2) (z.2, p.1)

omit [Nonempty I] [DecidableEq Z] [Nonempty Z] in
theorem adjacentKraus_blockKraus (Q : Matrix (Z × I) (Z × I) ℂ) (s t : Z) :
    adjacentKraus (blockKraus Q) (s, t) = Matrix.of fun x y => Q (s, x) (t, y) := rfl

omit [Nonempty I] [Nonempty Z] in
theorem closedPair_dualSwap (Q : Matrix (Z × I) (Z × I) ℂ) (herm : Qᴴ = Q) (m : ℕ) (hm : m ≠ 0) :
    normalizedGramChannel (blockKraus Q) m = (m : ℂ)⁻¹ •
      (closedPair (Qᵀ.submatrix (Equiv.prodComm I Z) (Equiv.prodComm I Z))).submatrix
        (Equiv.prodComm I I) (Equiv.prodComm I I) := by
  have hQ : ∀ a b, Q a b = star (Q b a) := by
    intro a b
    have h := congrFun (congrFun herm a) b
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [normalizedGramChannel, adjacentChoiOperator, blockKraus, closedPair, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [hQ (t, e) (s, b), hQ (t, c) (s, a), star_star, mul_comm]

end Dual

section Anchored

variable {I Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z]

open SymPlGH.ChannelProjection (entries)

omit [Nonempty I] in
/-- A unitary that carries `1 ⊗ c` to `1 ⊗ υ c` for a unitary `υ`: its host channel fixes the
all-ones matrix. -/
theorem unitaryHostChannel_ones (T : Matrix (I × Z) (I × Z) ℂ) (υ : Matrix Z Z ℂ) (hυ : υᴴ * υ = 1)
    (carry : ∀ c : Z → ℂ, T *ᵥ (fun p => c p.2) = fun p => (υ *ᵥ c) p.2) :
    unitaryHostChannel T *ᵥ (fun _ => 1) = fun _ => 1 := by
  classical
  let eta : I → ℂ := fun _ => 1
  let values (z : Z × Z) : ℂ := υ z.1 z.2
  have line (z : Z × Z) : adjacentKraus (unitaryHostKraus T) z *ᵥ eta = values z • eta := by
    rcases z with ⟨a, b⟩
    funext i
    have h := congrFun (carry (Pi.single b 1)) (i, a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simpa [Matrix.mulVec, dotProduct, unitaryHostKraus_adjacent, eta, values] using h
  have norm : (∑ z : Z × Z, values z * star (values z)) = (Fintype.card Z : ℂ) := by
    have t := congrArg Matrix.trace hυ
    rw [Matrix.trace_one] at t
    rw [← t, Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, values]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have entry : entries (Matrix.vecMulVec eta (star eta)) = fun _ => 1 := by
    funext p
    change (1 : ℂ) * star 1 = 1
    rw [star_one, mul_one]
  simpa only [unitaryHostChannel, entry] using
    normalizedGramChannel_eigenline _ Fintype.card_pos eta values line norm

omit [Nonempty Z] in
/-- **The map `υ` is unitary**: a unitary that carries `1 ⊗ c` to `1 ⊗ υ c` keeps norms. -/
theorem carry_unitary (T : Matrix (I × Z) (I × Z) ℂ) (source : Tᴴ * T = 1) (υ : Matrix Z Z ℂ)
    (carry : ∀ c : Z → ℂ, T *ᵥ (fun p => c p.2) = fun p => (υ *ᵥ c) p.2) :
    υᴴ * υ = 1 ∧ υ * υᴴ = 1 := by
  classical
  let E : Matrix (I × Z) Z ℂ := Matrix.of fun p z => if p.2 = z then 1 else 0
  let E' : Matrix (I × Z) Z ℂ := Matrix.of fun p z => υ p.2 z
  have hE : T * E = E' := by
    ext p z
    have h := congrFun (carry (Pi.single z 1)) p
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simp only [Matrix.mul_apply, E, E', Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [← h]
  have card : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have gram : E'ᴴ * E' = (Fintype.card I : ℂ) • (υᴴ * υ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have gram0 : Eᴴ * E = (Fintype.card I : ℂ) • (1 : Matrix Z Z ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_comm]
    by_cases h : a = b
    · simp [h]
    · simp [h, apply_ite star, Ne.symm h]
  have keep : E'ᴴ * E' = Eᴴ * E := by
    rw [← hE, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, source, Matrix.one_mul]
  rw [gram, gram0] at keep
  have one : υᴴ * υ = 1 := by
    have := congrArg (fun A : Matrix Z Z ℂ => (Fintype.card I : ℂ)⁻¹ • A) keep
    simpa only [smul_smul, inv_mul_cancel₀ card, one_smul] using this
  exact ⟨one, mul_eq_one_comm.mp one⟩

/-- **The host channel of an anchored unitary is a realisable expectation.** Let `W` be a unitary
of `D ⊗ U` whose host channel is realisable, which fixes `x ⊗ ξ` for one nonzero `ξ` and all `x`,
and carries `1 ⊗ c` to `1 ⊗ υ c` for a map `υ` of `U`. Then its host channel is a realisable
expectation of `D` anchored at the identity and at the all-ones matrix. -/
theorem anchored_of_hostUnitary {side : Bool} (J : Matrix (Fin 1 → Colour) I ℂ)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (iso : Jᴴ * J = 1) {T : Matrix (I × Z) (I × Z) ℂ}
    (front : unitaryHostChannel T ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J))
    (source : Tᴴ * T = 1) (target : T * Tᴴ = 1) (υ : Matrix Z Z ℂ)
    (carry : ∀ c : Z → ℂ, T *ᵥ (fun p => c p.2) = fun p => (υ *ᵥ c) p.2)
    (xi : Z → ℂ) (live : xi ≠ 0)
    (ancilla : ∀ v : I → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2)
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord side) (neutralChannelWord side))).Finite) :
    SupportedAnchoredExpectation (I := I) R (neutralChannelWord side) 0 (orderedProductChart J J)
      (unitaryHostChannel T) := by
  let A := unitaryHostChannel T
  have back := R.currentCodeMapBank_adjoint M edge left right conj keep front
  have occupied := orderedProductChart_isometry J J iso iso
  have both := R.currentCodeMapBank_series (B := orderedProductChart J J) (by convert occupied) front back
  obtain ⟨G, s, sLive, read⟩ := both
  have powers := G.finite_serialPowerRays_of_supportedRead emb (orderedProductChart J J) occupied (Aᴴ * A)
    (emb s) ((map_ne_zero emb).mpr sLive) read finite
  have unit := unitaryHostChannel_identities T source target
  obtain ⟨hυ, hυ'⟩ := carry_unitary T source υ carry
  have anchor := unitaryHostChannel_ones T υ hυ carry
  have carryAdj : ∀ c : Z → ℂ, Tᴴ *ᵥ (fun p => c p.2) = fun p => (υᴴ *ᵥ c) p.2 := by
    intro c
    have h := carry (υᴴ *ᵥ c)
    rw [Matrix.mulVec_mulVec, hυ', Matrix.one_mulVec] at h
    calc Tᴴ *ᵥ (fun p => c p.2) = Tᴴ *ᵥ (T *ᵥ fun p => (υᴴ *ᵥ c) p.2) := by rw [h]
      _ = _ := by rw [Matrix.mulVec_mulVec, source, Matrix.one_mulVec]
  have hυadj : υᴴᴴ * υᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hυ'
  have adjAnchor : Aᴴ *ᵥ (1 : I × I → ℂ) = 1 :=
    (unitaryHostChannel_adjoint T).symm ▸ unitaryHostChannel_ones Tᴴ υᴴ hυadj carryAdj
  have nonzero : (1 : I × I → ℂ) ≠ 0 := by
    intro zero
    obtain ⟨a⟩ := (inferInstance : Nonempty I)
    exact one_ne_zero (congrFun zero (a, a))
  have idem := (channel_returns_of_finite_fixed_powerRays A _ _ nonzero anchor adjAnchor powers).1
  have identity := unitaryHostChannel_identity_mem_krausSpan T xi live ancilla
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (unitaryHostKraus T)
      Fintype.card_pos unit.1 unit.2 idem identity
  have herm := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at herm idem
  exact ⟨front, herm, idem, ⟨Z × Z, inferInstance, unitaryHostKraus T, Fintype.card Z, Fintype.card_pos, rfl⟩,
    unit.1, anchor⟩

omit [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem trace_eq_rank_of_proj {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : A * A = A) :
    A.trace = (A.rank : ℂ) := by
  have he : IsIdempotentElem A.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']

omit [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
/-- A hermitian idempotent with the trace `dim` is the identity. -/
theorem eq_one_of_proj_trace {A : Matrix I I ℂ} (herm : Aᴴ = A) (idem : A * A = A)
    (tr : A.trace = (Fintype.card I : ℂ)) : A = 1 := by
  set B := 1 - A
  have hB : Bᴴ * B = B := by
    simp only [B, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, idem, sub_self, sub_zero]
  have t0 : (Bᴴ * B).trace = 0 := by
    rw [hB]
    simp [B, Matrix.trace_sub, tr]
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at t0
  have := sub_eq_zero.mp t0
  exact this.symm

omit [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem sum_blockKraus_mul_adj [Fintype Z] (Q : Matrix (Z × I) (Z × I) ℂ) :
    (∑ z, adjacentKraus (blockKraus Q) z * (adjacentKraus (blockKraus Q) z)ᴴ) = traceFirstFactor (Q * Qᴴ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, adjacentKraus, blockKraus,
    Matrix.of_apply, traceFirstFactor, Fintype.sum_prod_type]

omit [DecidableEq I] [Nonempty I] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem sum_adj_mul_blockKraus [Fintype Z] (Q : Matrix (Z × I) (Z × I) ℂ) :
    (∑ z, (adjacentKraus (blockKraus Q) z)ᴴ * adjacentKraus (blockKraus Q) z) = traceFirstFactor (Qᴴ * Q) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, adjacentKraus, blockKraus,
    Matrix.of_apply, traceFirstFactor, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- **Lemma 15.27(ii), the channel**: let `Q` be a realisable hermitian idempotent of `U ⊗ D` with
`Q (c ⊗ 𝟙) = q c ⊗ 𝟙` for a nonzero projection `q` of `U`, and with the trace `dim D · tr q`. Then
`Φ_Q(Z) = (rank q)⁻¹ ∑_{s,t} B_{st} Z B_{st}^*`, `B_{st} = Q_{(s, ·), (t, ·)}`, is a realisable
expectation of `D` anchored at the identity and the all-ones matrix. -/
theorem anchored_of_transportedProjection {side : Bool} {k : ℕ} (wU : Fin k → Bool) (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Fin k → Colour) Z ℂ) (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (real : ∀ x i, star (J x i) = J x i) (isoJ : Jᴴ * J = 1) (isoK : Kᴴ * K = 1)
    (wireJ : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J)
    (wireK : (1 : Matrix Z Z ℂ) ∈ R.currentCodeMapBank wU wU 0 0 K K)
    {Q : Matrix (Z × I) (Z × I) ℂ}
    (actual : Q ∈ R.currentCodeMapBank (Fin.append wU (fun _ : Fin 1 => side))
      (Fin.append wU (fun _ : Fin 1 => side)) 0 0 (orderedProductChart K J) (orderedProductChart K J))
    (herm : Qᴴ = Q) (idem : Q * Q = Q) (q : Matrix Z Z ℂ) (qherm : qᴴ = q) (qidem : q * q = q) (qne : q ≠ 0)
    (carry : ∀ c : Z → ℂ, Q *ᵥ (fun p => c p.1) = fun p => (q *ᵥ c) p.1)
    (tr : Q.trace = (Fintype.card I : ℂ) * q.trace)
    (finiteSite : (ResidueBoundaryGadget.rays R
      (operatorContour (fun _ : Fin 1 => side) (fun _ : Fin 1 => side))).Finite)
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord side) (neutralChannelWord side))).Finite) :
    SupportedAnchoredExpectation (I := I) R (neutralChannelWord side) 0 (orderedProductChart J J)
      (normalizedGramChannel (blockKraus Q) q.rank) := by
  set m := q.rank with hmdef
  have trq : q.trace = m := trace_eq_rank_of_proj qidem
  have qq : qᴴ * q = q := by rw [qherm, qidem]
  have mpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have t : (qᴴ * q).trace = 0 := by rw [qq, trq, h]; simp
      rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at t
      exact qne t
    · exact h
  have mC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr mpos.ne'
  -- the channel is realisable
  have Qt := dualSwap_mem side wU J K real actual
  have dK := R.currentCodeMapBank_dualWire wireK
  rw [neg_rev_zero] at dK
  have cp := closedPair_mem side (wU ∘ Fin.rev) J (reverseDualProbeChart K) M conj keep edge left right real isoJ
    (reverseDualProbeChart_isometry K isoK) wireJ dK Qt
  have sw := pairSwap_mem side J real cp
  have placed := R.currentCodeMapBank_invNatSmul sw mpos.ne'
  rw [← closedPair_dualSwap Q herm m mpos.ne'] at placed
  -- the partial trace `a = tr_U Q` is `m` times the identity
  have QQ : Qᴴ * Q = Q := by rw [herm, idem]
  have QQ' : Q * Qᴴ = Q := by rw [herm, idem]
  set a := traceFirstFactor Q with hadef
  have aMem : (m : ℂ)⁻¹ • a ∈ R.currentCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) 0 0 J J :=
    R.currentCodeMapBank_invNatSmul (R.currentCodeMapBank_traceFirst isoK actual) mpos.ne'
  have psd : ((m : ℂ)⁻¹ • a).PosSemidef := by
    have e : a = (Matrix.of fun (wk : (Z × I) × Z) (y : I) => Q wk.1 (wk.2, y))ᴴ *
        Matrix.of fun (wk : (Z × I) × Z) (y : I) => Q wk.1 (wk.2, y) := by
      rw [hadef]
      conv_lhs => rw [← QQ]
      ext y x
      simp only [traceFirstFactor, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    refine (Matrix.posSemidef_conjTranspose_mul_self _).smul ?_
    rw [inv_nonneg]
    exact_mod_cast Nat.zero_le m
  have fixOnes : ((m : ℂ)⁻¹ • a) *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext y
    have row : ∑ x, a y x = m := by
      rw [← trq]
      simp only [hadef, traceFirstFactor, Matrix.of_apply, Matrix.trace, Matrix.diag]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h := congrFun (carry (Pi.single t 1)) (t, y)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      rw [Finset.sum_comm] at h
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, row,
      inv_mul_cancel₀ mC]
  obtain ⟨G, sc, scLive, read⟩ := aMem
  have powers := G.finite_serialPowerRays_of_supportedRead emb J isoJ ((m : ℂ)⁻¹ • a) (emb sc)
    ((map_ne_zero emb).mpr scLive) (by simpa only [Matrix.mul_assoc] using read) finiteSite
  have ones : (fun _ : I => (1 : ℂ)) ≠ 0 := by
    intro zero
    obtain ⟨x⟩ := (inferInstance : Nonempty I)
    exact one_ne_zero (congrFun zero x)
  have aIdem := psd_idempotent_of_finite_fixed_powerRays _ psd _ ones fixOnes powers
  have aTrace : ((m : ℂ)⁻¹ • a).trace = (Fintype.card I : ℂ) := by
    have t : a.trace = Q.trace := by
      simp only [hadef, traceFirstFactor, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [Matrix.trace_smul, t, tr, trq, smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ mC, mul_one]
  have aOne := eq_one_of_proj_trace psd.1.eq aIdem.eq aTrace
  have aEq : a = (m : ℂ) • 1 := by
    have := congrArg (fun A : Matrix I I ℂ => (m : ℂ) • A) aOne
    simpa only [smul_smul, mul_inv_cancel₀ mC, one_smul] using this
  -- the anchors
  have cov1 : (∑ z, adjacentKraus (blockKraus Q) z * (adjacentKraus (blockKraus Q) z)ᴴ) = (m : ℂ) • 1 := by
    rw [sum_blockKraus_mul_adj, QQ', ← hadef, aEq]
  have cov2 : (∑ z, (adjacentKraus (blockKraus Q) z)ᴴ * adjacentKraus (blockKraus Q) z) = (m : ℂ) • 1 := by
    rw [sum_adj_mul_blockKraus, QQ, ← hadef, aEq]
  have forward := normalizedGramChannel_identity _ mpos cov1
  have backward := normalizedGramChannel_adjoint_identity _ mpos cov2
  have normq : (∑ z : Z × Z, q z.1 z.2 * star (q z.1 z.2)) = (m : ℂ) := by
    have t := congrArg Matrix.trace qq
    rw [trq] at t
    rw [← t, Fintype.sum_prod_type, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have lineK : ∀ z : Z × Z, adjacentKraus (blockKraus Q) z *ᵥ (fun _ : I => (1 : ℂ)) =
      q z.1 z.2 • (fun _ : I => (1 : ℂ)) := by
    rintro ⟨s, t⟩
    funext x
    have h := congrFun (carry (Pi.single t 1)) (s, x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simpa [Matrix.mulVec, dotProduct, adjacentKraus, blockKraus] using h
  have entryOnes : entries (Matrix.vecMulVec (fun _ : I => (1 : ℂ)) (star fun _ : I => (1 : ℂ))) = fun _ => 1 := by
    funext p
    change (1 : ℂ) * star 1 = 1
    rw [star_one, mul_one]
  have uniform : normalizedGramChannel (blockKraus Q) m *ᵥ (fun _ => 1) = fun _ => 1 := by
    simpa only [entryOnes] using
      normalizedGramChannel_eigenline _ mpos _ (fun z : Z × Z => q z.1 z.2) lineK normq
  have lineK' : ∀ z : Z × Z, adjacentKraus (adjointAdjacentFactor (blockKraus Q)) z *ᵥ (fun _ : I => (1 : ℂ)) =
      q z.2 z.1 • (fun _ : I => (1 : ℂ)) := by
    rintro ⟨s, t⟩
    funext x
    have h := congrFun (carry (Pi.single s 1)) (t, x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_comm] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    have hQ : ∀ a b, star (Q a b) = Q b a := by
      intro a b
      have := congrFun (congrFun herm b) a
      rwa [Matrix.conjTranspose_apply] at this
    simp only [adjacentKraus_adjointAdjacentFactor, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      adjacentKraus, blockKraus, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul, adjointAdjacentFactor]
    have hQ' : ∀ a b, (starRingEnd ℂ) (Q a b) = Q b a := fun a b => hQ a b
    simpa only [hQ'] using h
  have normq' : (∑ z : Z × Z, q z.2 z.1 * star (q z.2 z.1)) = (m : ℂ) := by
    rw [← normq, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have adjUniform : (normalizedGramChannel (blockKraus Q) m)ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
    rw [normalizedGramChannel_adjoint]
    simpa only [entryOnes] using
      normalizedGramChannel_eigenline _ mpos _ (fun z : Z × Z => q z.2 z.1) lineK' normq'
  -- the channel is an idempotent
  set A := normalizedGramChannel (blockKraus Q) m
  have back := R.currentCodeMapBank_adjoint M edge left right conj keep placed
  have occupied := orderedProductChart_isometry J J isoJ isoJ
  have both := R.currentCodeMapBank_series (B := orderedProductChart J J) (by convert occupied) placed back
  obtain ⟨G', s', s'Live, read'⟩ := both
  have powersA := G'.finite_serialPowerRays_of_supportedRead emb (orderedProductChart J J) occupied (Aᴴ * A)
    (emb s') ((map_ne_zero emb).mpr s'Live) read' finite
  have nonzero : (1 : I × I → ℂ) ≠ 0 := by
    intro zero
    obtain ⟨x⟩ := (inferInstance : Nonempty I)
    exact one_ne_zero (congrFun zero (x, x))
  have idemA := (channel_returns_of_finite_fixed_powerRays A _ _ nonzero uniform adjUniform powersA).1
  have span : (1 : Matrix I I ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus (blockKraus Q))) := by
    have e : (∑ t : Z, adjacentKraus (blockKraus Q) (t, t)) = a := by
      ext x y
      simp only [Matrix.sum_apply, adjacentKraus, blockKraus, Matrix.of_apply, hadef, traceFirstFactor]
    have mem : (∑ t : Z, adjacentKraus (blockKraus Q) (t, t)) ∈
        Submodule.span ℂ (Set.range (adjacentKraus (blockKraus Q))) :=
      Submodule.sum_mem _ fun t _ => Submodule.subset_span (Set.mem_range_self (t, t))
    rw [e, aEq] at mem
    simpa only [smul_smul, inv_mul_cancel₀ mC, one_smul] using Submodule.smul_mem _ ((m : ℂ)⁻¹) mem
  have same : A = Aᴴ * A :=
    normalizedGramChannel_eq_return_of_identity_in_krausSpan (blockKraus Q) mpos forward backward idemA span
  have hermA := Matrix.isHermitian_conjTranspose_mul_self A
  rw [← same] at hermA idemA
  exact ⟨placed, hermA, idemA, ⟨Z × Z, inferInstance, blockKraus Q, m, mpos, rfl⟩, forward, uniform⟩

end Anchored



end SymPlGH.Paper.Section15Steps
