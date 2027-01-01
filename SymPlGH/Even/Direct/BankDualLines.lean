module

public import SymPlGH.Even.Direct.BankAtomLines
public import SymPlGH.Even.Direct.RailCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# The duals of the currents are lines

See Section 14.

On the dual `M_fᵛ` of a current, carried by the mate passages (the turned passages `oppositeProbePassage`),
the reader is the mate of the CARRIED reader of `M_f`: the transposed right multiplication by the atoms,
the diagonal unit at `ψ⁻¹ x` on the carried atom chart. Its carried reader is the mate of the left
multiplication, again diagonal. So both are idempotents of rank one (`bankDualReader_readerLineFacts`).

* `mixedBlock_rightAtom_natural`: the mixed cable is natural for the right action `X ↦ X P_x`
  (`1 ⊗ P_xᵀ` on entries), from the same one-site naturality as the left action;
* `restrictedOpposite_rightAtom_natural`: the turned restricted cable is natural for the transposed
  right action;
* `rightAtom_chart`: on the chart of a current, `X ↦ X P_x` is the diagonal unit at `ψ⁻¹ x`;
* `bankCarrier_mate_matched`: the turned passage of the own code permutes the matched diagonal of the
  right action;
* `bankDualReader`, `bankDualReader_readerLineFacts`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {I X Y T : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype T] [DecidableEq T]

/-- **The mixed cable is natural for the right action** `X ↦ X P_x`, once the one-site passage is
natural for the action `P_x`. -/
theorem mixedBlock_rightAtom_natural (A : Matrix (I × T) (T × I) ℂ) (P : X → Matrix I I ℂ)
    (χ : Matrix (X × T) (T × X) ℂ)
    (oneNat : ∀ a c x, passageBlock A a c * P x =
      ∑ b, ∑ x', passageBlock χ b c x' x • (P x' * passageBlock A a b)) (c a : T) (x : X) :
    ((1 : Matrix I I ℂ) ⊗ₖ (P x)ᵀ) * passageBlock (mixedProbePassage A A) c a =
      ∑ b, ∑ x', passageBlock χ b c x' x •
        (passageBlock (mixedProbePassage A A) b a * ((1 : Matrix I I ℂ) ⊗ₖ (P x')ᵀ)) := by
  ext ⟨u, v⟩ ⟨p, q⟩
  have one : ∀ k, (passageBlock A k c * P x) q v =
      ∑ b, ∑ x', passageBlock χ b c x' x * (P x' * passageBlock A k b) q v := by
    intro k
    rw [oneNat k c x]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have lhs : (((1 : Matrix I I ℂ) ⊗ₖ (P x)ᵀ) * passageBlock (mixedProbePassage A A) c a) (u, v) (p, q) =
      ∑ k, passageBlock A k a u p * (passageBlock A k c * P x) q v := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul,
      zero_mul, Matrix.transpose_apply]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true]
    simp only [passageBlock, mixedProbePassage_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
  have rhs : (∑ b, ∑ x', passageBlock χ b c x' x •
      (passageBlock (mixedProbePassage A A) b a * ((1 : Matrix I I ℂ) ⊗ₖ (P x')ᵀ))) (u, v) (p, q) =
      ∑ b, ∑ x', passageBlock χ b c x' x *
        ∑ k, passageBlock A k a u p * (P x' * passageBlock A k b) q v := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      mul_zero, ite_mul, zero_mul, Matrix.transpose_apply]
    rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    simp only [passageBlock, mixedProbePassage_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs]
  simp only [one, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The turned restricted cable is natural for the transposed right action** (Section 14): with an
isometric chart `J` on which `X ↦ X P_x` acts as the Hermitian `ρ_x`, the blocks of the turned restricted
mixed cable satisfy the reader naturality for `ρ_xᵀ`. -/
theorem restrictedOpposite_rightAtom_natural (A : Matrix (I × T) (T × I) ℂ) (P : X → Matrix I I ℂ)
    (χ : Matrix (X × T) (T × X) ℂ)
    (oneNat : ∀ a c x, passageBlock A a c * P x =
      ∑ b, ∑ x', passageBlock χ b c x' x • (P x' * passageBlock A a b))
    (herm : ∀ x, (P x).IsHermitian) (J : Matrix (I × I) Y ℂ) (ρ : X → Matrix Y Y ℂ)
    (ρherm : ∀ x, (ρ x).IsHermitian) (chart : ∀ x, ((1 : Matrix I I ℂ) ⊗ₖ (P x)ᵀ) * J = J * ρ x)
    (a c : T) (x : X) :
    passageBlock (oppositeProbePassage (restrictProbePassage J (mixedProbePassage A A))) a c * (ρ x)ᵀ =
      ∑ b, ∑ x', passageBlock χ b c x' x •
        ((ρ x')ᵀ * passageBlock (oppositeProbePassage (restrictProbePassage J (mixedProbePassage A A))) a b) := by
  have Rherm : ∀ x', ((1 : Matrix I I ℂ) ⊗ₖ (P x')ᵀ)ᴴ = (1 : Matrix I I ℂ) ⊗ₖ (P x')ᵀ := by
    intro x'
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      (herm x').eq]
  have adj : ∀ x', ρ x' * Jᴴ = Jᴴ * ((1 : Matrix I I ℂ) ⊗ₖ (P x')ᵀ) := by
    intro x'
    have h := congrArg Matrix.conjTranspose (chart x')
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (ρherm x').eq, Rherm] at h
    exact h.symm
  simp only [SymPlGH.Record.Direct.passageBlock_oppositeProbePassage, restrictProbePassage_block]
  rw [← Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adj, Matrix.mul_assoc Jᴴ,
    mixedBlock_rightAtom_natural A P χ oneNat c a x]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_sum,
    Matrix.transpose_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← Matrix.transpose_mul]
  congr 1
  first | rw [Matrix.mul_assoc, Matrix.mul_assoc, chart, ← Matrix.mul_assoc, ← Matrix.mul_assoc] | (rw [Matrix.mul_assoc, Matrix.mul_assoc, chart]; dsimp only; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc])

/-- **The right action of an atom on the chart of a current** is the diagonal unit at `ψ⁻¹ x`. -/
theorem rightAtom_chart {P : X → Matrix I I ℂ} (orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (W : Matrix I I ℂ) (J : Matrix (I × I) Y ℂ) (ψ : Y ≃ X) (c : ℂ)
    (col : ∀ y i j, J (i, j) y = c * (W * P (ψ y)) i j) (x : X) :
    ((1 : Matrix I I ℂ) ⊗ₖ (P x)ᵀ) * J =
      J * Matrix.of fun y y' : Y => if y = ψ.symm x ∧ y' = ψ.symm x then (1 : ℂ) else 0 := by
  ext ⟨u, v⟩ y
  have lhs : (((1 : Matrix I I ℂ) ⊗ₖ (P x)ᵀ) * J) (u, v) y = c * (W * P (ψ y) * P x) u v := by
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul,
      zero_mul, Matrix.transpose_apply]
    rw [Finset.sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, col, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have iff : (ψ y = x) ↔ (y = ψ.symm x) := ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  rw [lhs, Matrix.mul_assoc, orth]
  by_cases h : y = ψ.symm x
  · have hx := iff.mpr h
    simp only [hx, ite_true]
    subst h
    simp only [Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (ψ.symm x) (fun b _ hb => by simp [hb]) (by simp)]
    simp [col, Matrix.mul_apply]
  · have hx : ¬ ψ y = x := fun e => h (iff.mp e)
    simp only [hx, ite_false, Matrix.zero_apply, mul_zero]
    simp only [Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    by_cases hb : b = ψ.symm x
    · simp [hb, h]
    · simp [hb]

/-- A row of a unitary read back from a column: if `U e_c = e_r` then the row `r` of `U` is `e_c`. -/
theorem unitary_row_of_column {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (U : Matrix Z Z' ℂ) (iso : Uᴴ * U = 1) {c : Z'} {r : Z}
    (h : U *ᵥ (Pi.single c 1 : Z' → ℂ) = Pi.single r 1) (z : Z') : U r z = if z = c then 1 else 0 := by
  have back : Uᴴ *ᵥ (Pi.single r 1 : Z → ℂ) = Pi.single c 1 := by
    rw [← h, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have e := congrFun back z
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.conjTranspose_apply] at e
  have e' := congrArg star e
  rw [star_star] at e'
  rw [e']
  split_ifs <;> simp

/-- The turned passage at a column whose row in the passage is a unit vector. -/
theorem oppositeProbePassage_single_of_row {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    (B : Matrix (Z × W) (W × Z) ℂ) (x₀ : W) (g : Z) (c : W)
    (row : ∀ j y, B (g, x₀) (j, y) = if (j, y) = (c, g) then 1 else 0) :
    oppositeProbePassage B *ᵥ (Pi.single (x₀, g) 1 : W × Z → ℂ) = Pi.single (g, c) 1 := by
  funext ⟨y, j⟩
  rw [Matrix.mulVec_single_one]
  change B (g, x₀) (j, y) = _
  rw [row]
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : j = c <;> by_cases h2 : y = g <;> simp [h1, h2]

end SymPlGH.CopyPartition

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (Bk : NativeBankShoreData C)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s) (E.chart s))

/-- **The turned own passage permutes the matched diagonal of the right action** (Section 14): it sends
`e_x ⊗ e_(ψ⁻¹ x)` to `e_(ψ⁻¹ x) ⊗ e_(τ x)`, `τ = ψ σ ψ⁻¹`. -/
theorem bankCarrier_mate_matched (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a)) (a : E.X s) :
    oppositeProbePassage ((bankCarrier D E M edge left right conjK keep finite Bk U x).pass s) *ᵥ
        (Pi.single (a, ψ.symm a) 1 : E.X s × Fin C.split.blockCount → ℂ) =
      Pi.single (ψ.symm a, ((ψ.symm.trans (bankAtomPerm Bk x)).trans ψ) a) 1 := by
  set τ : Equiv.Perm (E.X s) := (ψ.symm.trans (bankAtomPerm Bk x)).trans ψ
  set pass := (bankCarrier D E M edge left right conjK keep finite Bk U x).pass s
  have m := bankCarrier_pass_matched D E M edge left right conjK keep finite Bk U x s ψ r vacuum (τ a)
  have he : bankAtomEquiv Bk x ψ (τ a) = ψ.symm a := by simp [τ, bankAtomEquiv]
  have hπ : τ.symm (τ a) = a := τ.symm_apply_apply a
  rw [he] at m
  change pass *ᵥ _ = Pi.single (ψ.symm a, τ.symm (τ a)) 1 at m
  rw [hπ] at m
  have iso := ((bankCarrier D E M edge left right conjK keep finite Bk U x).unitary s).1
  exact oppositeProbePassage_single_of_row pass a (ψ.symm a) (τ a)
    (fun j y => unitary_row_of_column pass iso m (j, y))

/-- **The reader of the dual of a current** (for Lemma 14.32): the mate of the carried reader, the transposed
right multiplication by the atoms, `E_(ψ⁻¹ x)` on the carried atom chart. -/
def bankDualReader (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) :
    (exchangeCodes D E M edge left right conjK keep finite).Reader
      (CodeFamily.Carrier.mate (bankCarrier D E M edge left right conjK keep finite Bk U x)) s where
  proj := embeddedOperator (diagonalReaderOf ψ.symm)
  herm := diagonalReaderOf_hermitian _
  orth := diagonalReaderOf_orth _
  sum := diagonalReaderOf_sum _
  natural t a c y := by
    have blocks := checkerboardBlockProjections_of_copyNatural (U s).passage (U s).iso (U s).coiso
      (U s).copyNatural (U s).probeUnit
    have symm : ∀ z, (embeddedOperator (diagonalReaderOf ψ.symm) z)ᵀ = embeddedOperator (diagonalReaderOf ψ.symm) z := by
      intro z
      ext u v
      simp only [Matrix.transpose_apply, embeddedOperator_diagonalReaderOf]
      exact if_congr and_comm rfl rfl
    have chart : ∀ z, ((1 : Matrix I I ℂ) ⊗ₖ (passageBlock (U s).passage r z)ᵀ) *
        C.carriedAtomProbeChart x.selected.representative Bk.root =
        C.carriedAtomProbeChart x.selected.representative Bk.root *
          embeddedOperator (diagonalReaderOf ψ.symm) z := by
      intro z
      rw [rightAtom_chart (fun a b => blocks.rowProduct r a b) x.selected.representative
        (C.carriedAtomProbeChart x.selected.representative Bk.root) ψ (C.codeAtomLength Bk.root)⁻¹
        (fun y i j => by rw [C.carriedAtomProbeChart_entry, vacuum]; simp) z]
      rfl
    have n := restrictedOpposite_rightAtom_natural (U t).passage (fun z => passageBlock (U s).passage r z)
      ((exchangeCodes D E M edge left right conjK keep finite).cross t s)
      (strand_pointNatural D E M edge left right conjK keep finite Bk U s r flips t)
      (fun z => (U s).hermitian_block r z) _ _ (fun z => diagonalReaderOf_hermitian _ z) chart a c y
    rw [symm y] at n
    simp only [symm] at n
    exact n

/-- **The dual of a current, and of a pad, is a line letter** (for Lemma 14.32). -/
theorem bankDualReader_readerLineFacts (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) :
    ReaderLineFacts (CodeFamily.Carrier.mate (bankCarrier D E M edge left right conjK keep finite Bk U x)) s
      (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips) :=
  SymPlGH.Evaluation.Odd.Record.ComplexRecordData.diagonal_lineFacts ψ.symm
    ((ψ.symm.trans (bankAtomPerm Bk x)).trans ψ) _
    (bankCarrier_mate_matched D E M edge left right conjK keep finite Bk U x s ψ r vacuum) _
    (fun _ _ _ => rfl)

end SymPlGH.Record.Direct
