module

public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTracesW
public import SymPlGH.Evaluation.Odd.Record.FrameCentralBlocks
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockUnitsRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLitClosure

/-!
# The slot image of a column crossing every code literally is a central block mask (Section 15)

Theorem 15.1 (the column statement of the copied-point flip), Lemma 15.16 (the relative unit at the distinguished
pair), Lemma 13.19, Lemma 15.17 (the blocks of the reference).

A column `e` of the code of a sort `s` crosses a code `c` literally when the crossing takes `e ⊗ y` to `P_c y ⊗ e`.
This is a statement about the one column `e`, not about a basis of the code.

* `crossGen_col`, `mat_crossOver_col`, `lineCableMat_col`: a column crossing every code literally crosses every word of
  codes literally;
* `m_gmat_col_comm`, `frameMul_colSlotState_flip`: its slot state commutes with every vector of the frame;
* `slotImg`, `slotImg_eq`: the slot image `γ_i(e) = Σ_h e_h h_(i,h)` is the compression of the slot state;
  `slotImg_central`: it is central in the regular frame; `vecProd_slotImg`, `vecProd_slotImg_self`: the slot map is
  multiplicative, so the image of an idempotent column is idempotent;
* `openedSuppW_unitWeights`, `carriedSuppW_unitWeights`: the supports of a product of three opened readers with the
  weights `η₁(p) η₂(p') w(h)` are the right and the left multiplication by `γ_i(w)`;
* `ResolvedChargedData.blockMask_of_central_idem`: the right and the left multiplication by a central idempotent of the
  frame are the same block sum `Σ c_α E_α` with `c_α ∈ {0, 1}`;
  `ResolvedChargedData.blockMask_mem_range`: with the central idempotents of the reference read from the field, its
  vector of block units lies in the record field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record
open scoped Kronecker

/-! ### A column crossing every code literally -/

section CrossCol

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ) {a : σ} {e : (F.code a).H → ℂ}

end CrossCol

section FrameCol

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords) {s : σ}
  {e : (F.code s).H → ℂ}

/-- **The slot state of a column** of the code of a sort at a place of the sort, in the regular frame (`γ_x(e)`). -/
def colSlotState (s : σ) (x : C.X s) (e : (F.code s).H → ℂ) : C.frameCode.H → ℂ :=
  fun t => (C.gmat s x * Matrix.of fun d (_ : Unit) => e d) t ()

/-- **The slot states of two columns of a code at one place multiply as the columns** (Lemma 13.19, the slot embedding
is multiplicative). -/
theorem frameMul_colSlotState_mul (x : C.X s) (u v : (F.code s).H → ℂ) :
    C.frameCode.m *ᵥ (fun tt => colSlotState C s x u tt.1 * colSlotState C s x v tt.2) =
      colSlotState C s x (fun j => ∑ h, ∑ h₂, (F.code s).m j (h, h₂) * u h * v h₂) := by
  have key := congrArg (· * ((Matrix.of fun d (_ : Unit) => u d) ⊗ₖ (Matrix.of fun d (_ : Unit) => v d)))
    (C.gmat_mul_mul s x)
  simp only [Matrix.mul_assoc] at key
  rw [← Matrix.mul_kronecker_mul] at key
  funext r
  have h' := congrFun (congrFun key r) ((), ())
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.of_apply] at h'
  simp only [Matrix.mulVec, dotProduct, colSlotState, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.of_apply]
  rw [← h']
  simp only [mul_assoc]

end FrameCol

/-! ### The slot image of a column -/

section SlotImg

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The slot image of a column** of the code of a sort at a slot of the sort: `γ_i(v) = Σ_h v_h h_(i,h)`. -/
def slotImg (s : σ) (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ) : Fin k → ℂ :=
  ∑ h, v h • R.copyImage s i h

/-- **The slot image of a column is the compression of its slot state.** -/
theorem slotImg_eq (s : σ) (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ) :
    slotImg R s i v = R.ιᴴ *ᵥ colSlotState C s ((Fintype.equivFin (C.X s)).symm i) v := by
  funext t
  simp only [slotImg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, copyImage_eq, Matrix.mulVec, dotProduct,
    colSlotState, frameSlotState, pointCol, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The slot map is multiplicative** (Lemma 13.19): `γ_i(u) γ_i(v) = γ_i(u v)`. -/
theorem vecProd_slotImg (s : σ) (i : Fin (Fintype.card (C.X s))) (u v : (F.code s).H → ℂ) :
    vecProd R.toSlotFrame.mul (slotImg R s i u) (slotImg R s i v) =
      slotImg R s i (fun j => ∑ h, ∑ h₂, (F.code s).m j (h, h₂) * u h * v h₂) := by
  rw [slotImg_eq, slotImg_eq, vecProd_compress_frame, frameMul_colSlotState_mul, slotImg_eq]

/-- **The slot image of an idempotent column is idempotent.** -/
theorem vecProd_slotImg_self (s : σ) (i : Fin (Fintype.card (C.X s))) (v : (F.code s).H → ℂ)
    (hv : ∀ j, ∑ h, ∑ h₂, (F.code s).m j (h, h₂) * v h * v h₂ = v j) :
    vecProd R.toSlotFrame.mul (slotImg R s i v) (slotImg R s i v) = slotImg R s i v := by
  rw [vecProd_slotImg]
  exact congrArg (slotImg R s i) (funext hv)

/-- The right multiplication is linear in the multiplier. -/
theorem rightMulM_sum_smul {G ι : Type} [Fintype G] [Fintype ι] (m : Matrix G (G × G) ℂ) (c : ι → ℂ)
    (u : ι → G → ℂ) : rightMulM m (∑ h, c h • u h) = ∑ h, c h • rightMulM m (u h) := by
  ext a b
  simp only [rightMulM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {s₁ s₂ s₃ : σ}

end SlotImg

/-! ### Central idempotents of the frame are block masks -/

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

/-- A block sum times a block unit. -/
theorem blockSum_mul_blockE (c : Fin X.refUnits.blocks → ℂ) (α : Fin X.refUnits.blocks) :
    (∑ β, c β • X.blockE β) * X.blockE α = c α • X.blockE α := by
  rw [Finset.sum_mul, Finset.sum_eq_single α (fun β _ hb => by
    rw [Matrix.smul_mul, X.blockE_mul, ite_eq_right_iff.2 (fun h => absurd h hb),
    smul_zero]) (fun h => absurd (Finset.mem_univ α) h), Matrix.smul_mul, X.blockE_mul]
  simp only [ite_true]

/-- **Products of block sums**: `(Σ a_α E_α)(Σ b_α E_α) = Σ a_α b_α E_α`. -/
theorem blockSum_mul_blockSum (a b : Fin X.refUnits.blocks → ℂ) :
    (∑ α, a α • X.blockE α) * (∑ α, b α • X.blockE α) = ∑ α, (a α * b α) • X.blockE α := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mul_smul, X.blockSum_mul_blockE, smul_smul, mul_comm]

variable (E : X.ExtendedReaders)

end ResolvedChargedData

section SlotMask

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  {R : C.FrameResolution k} {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (C.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd)

end SlotMask

end SymPlGH.Evaluation.Odd.Record
