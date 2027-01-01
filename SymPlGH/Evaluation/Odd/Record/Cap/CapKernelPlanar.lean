module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelFormula
public import SymPlGH.Evaluation.Odd.Record.MaskedRoot

/-!
# The pieces of the kernel as planar maps with free code legs

See Section 15.

Maps between opened words that hold in the calculus of code legs (`LHolds`) are closed under products, recasts of
the words, placing between identities (`LHolds.sandwich`, `LHolds.between`, through the tensor rule of opened maps)
and contain the values at the unit of the record terms at any labels with the slot permutations of any set of
positions inverted (`lholds_termX_invAt`). The root on the reference of the empty word, `L_h`, holds with no leg
(`lholds_rootMat`): it is `(m ⊗ 1)((h ⊗ 1) ⊗ 1)(c_[] ⊗ 1)(1 ⊗ δ)` for the root vector `h = m(m^* h)` and the
splitting `δ` of the empty word; hence so does the root between two words (`lholds_rootBetween`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {q : ℕ} (CL : RecordCodeLegs R laws q)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **A labelled map between opened words holds** in the calculus of code legs. -/
abbrev LHolds {σ : LabShape R.letters} {u v : List (Fin R.letters)}
    (M : LabShape.Idx R.Perms R.readerCount σ →
      Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) : Prop :=
  (legCalculus R laws CL).Holds (σ := σ) (s := .prod .ref (.word u)) (t := .prod .ref (.word v)) M

variable {laws CL}

/-- Planar maps with free code legs are closed under products. -/
theorem LHolds.mul {σ σ' : LabShape R.letters} {u v w : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K}
    {N : LabShape.Idx R.Perms R.readerCount σ' → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hM : LHolds laws CL M) (hN : LHolds laws CL N) : LHolds laws CL (σ := .prod σ σ') fun ℓ => M ℓ.1 * N ℓ.2 :=
  (legCalculus R laws CL).mul hM hN

/-- A constant matrix times a planar map is planar. -/
theorem LHolds.const_mul {σ : LabShape R.letters} {u v w : List (Fin R.letters)}
    {M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K}
    {N : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hM : LHolds laws CL (σ := .unit) fun _ => M) (hN : LHolds laws CL N) : LHolds laws CL fun ℓ => M * N ℓ :=
  (legCalculus R laws CL).const_mul hM hN

/-- A planar map times a constant matrix is planar. -/
theorem LHolds.mul_const {σ : LabShape R.letters} {u v w : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K}
    {N : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hM : LHolds laws CL M) (hN : LHolds laws CL (σ := .unit) fun _ => N) : LHolds laws CL fun ℓ => M ℓ * N :=
  (legCalculus R laws CL).mul_const hM hN

/-- Planar maps are closed under casting along equalities of words. -/
theorem LHolds.castM {σ : LabShape R.letters} {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : LHolds laws CL M) : LHolds laws CL fun ℓ => castM hu hv (M ℓ) := by
  subst hu hv
  exact h

/-- Planar maps are closed under relabelling the shape. -/
theorem LHolds.relabel {σ σ' : LabShape R.letters} {u v : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (r : Rearr σ' σ) (h : LHolds laws CL M) :
    LHolds laws CL (M ∘ LabShape.Rearr.equiv (G := R.Perms) (readers := R.readerCount) r) :=
  (legCalculus R laws CL).relabel r h

/-- The planar condition respects pointwise equality. -/
theorem LHolds.congr {σ : LabShape R.letters} {u v : List (Fin R.letters)}
    {M M' : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : LHolds laws CL M) (e : M = M') : LHolds laws CL M' := e ▸ h

/-- The value at the unit of an opened map that holds. -/
theorem lholds_atUnit {σ : LabShape R.letters} {u v : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → R.OMap u v}
    (h : (legCalculus R laws CL).Holds (σ := σ) (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v)) M) :
    LHolds laws CL fun ℓ => atUnit (R.regAlgebra laws) (M ℓ) :=
  (legCalculus R laws CL).holds_atUnit (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit) h

/-- The extension on the left of a map that holds. -/
theorem LHolds.extendLeft {σ : LabShape R.letters} {u v : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : LHolds laws CL M) :
    (legCalculus R laws CL).Holds (σ := σ) (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v))
      fun ℓ => leftExtend (R.regAlgebra laws) (M ℓ) :=
  (legCalculus R laws CL).holds_leftExtend (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.mul) h

/-- **The opened identity of a word holds.** -/
theorem holds_oid (u : List (Fin R.letters)) :
    (legCalculus R laws CL).Holds (σ := .unit) (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word u))
      fun _ => oid laws u :=
  (legCalculus R laws CL).holds_completion (sY := .word u) (sV := .word u) (R.regAlgebra laws)
    (legCalculus_base R laws CL RecordBase.mul) _ _ (legCalculus_base R laws CL (RecordBase.passage u))
    (legCalculus_base R laws CL (RecordBase.passageInv u)) (legCalculus R laws CL).one

/-- **The tensor product of opened maps that hold holds.** -/
theorem holds_otensor {σ σ' : LabShape R.letters} {u v u' v' : List (Fin R.letters)}
    {f : LabShape.Idx R.Perms R.readerCount σ → R.OMap u v} {g : LabShape.Idx R.Perms R.readerCount σ' → R.OMap u' v'}
    (hf : (legCalculus R laws CL).Holds (σ := σ) (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v)) f)
    (hg : (legCalculus R laws CL).Holds (σ := σ') (s := .prod (.prod .ref .ref) (.word u')) (t := .prod .ref (.word v')) g) :
    (legCalculus R laws CL).Holds (σ := .prod σ σ') (s := .prod (.prod .ref .ref) (.word (u ++ u')))
      (t := .prod .ref (.word (v ++ v'))) fun ℓ => otensor laws (f ℓ.1) (g ℓ.2) := by
  have hX := (legCalculus R laws CL).holds_tensorNode (sY := .word u) (sY' := .word u') (sV := .word v) (wV' := v')
    (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit) (legCalculus_base R laws CL RecordBase.mul) _
    (legCalculus_base R laws CL (RecordBase.passage u)) (legCalculus_base R laws CL (RecordBase.passageInv u)) hf hg
  have hS := (legCalculus R laws CL).mul_const ((legCalculus R laws CL).const_mul
    (legCalculus_base R laws CL (RecordBase.appendRows v v')) hX)
    (legCalculus_base R laws CL (RecordBase.appendCols u u'))
  have e : (fun ℓ : LabShape.Idx R.Perms R.readerCount (.prod σ σ') => otensor laws (f ℓ.1) (g ℓ.2)) = fun ℓ =>
      (1 : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
        (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) L.K).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) id *
        tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (f ℓ.1) (g ℓ.2) *
        (1 : Matrix ((R.Reg × R.Reg) × (WordIdx R.letterDim u × WordIdx R.letterDim u'))
          ((R.Reg × R.Reg) × (WordIdx R.letterDim u × WordIdx R.letterDim u')) L.K).submatrix id
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim u u')) :=
    funext fun ℓ => submatrix_eq_mul _ _ _
  rw [e]
  exact hS

/-! ### Placing between identities -/

/-- **A map between the identities of the outer words is the value at the unit of the opened tensor products.** -/
theorem atUnit_otensor_between (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (otensor laws (otensor laws (oid laws l) f) (oid laws r)) =
      R.between laws l r (atUnit (R.regAlgebra laws) f) := by
  rw [atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid_one, R.loopMap_one, Matrix.mul_one,
    atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid_one, R.extendRight_one, Matrix.one_mul]
  rfl

/-- **A map that holds, placed between identities, holds.** -/
theorem LHolds.sandwich (l r : List (Fin R.letters)) {σ : LabShape R.letters} {u v : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : LHolds laws CL M) : LHolds laws CL fun ℓ => R.sandwich laws l r (M ℓ) := by
  have h1 := lholds_atUnit (holds_otensor (σ := .unit) (σ' := .prod σ .unit) (holds_oid l)
    (holds_otensor h.extendLeft (holds_oid r)))
  refine (h1.relabel ((Rearr.unitR σ).symm.trans (Rearr.unitL (.prod σ .unit)).symm)).congr (funext fun ℓ => ?_)
  change atUnit (R.regAlgebra laws) (otensor laws (oid laws l)
    (otensor laws (leftExtend (R.regAlgebra laws) (M ℓ)) (oid laws r))) = _
  rw [atUnit_otensor_oid_oid, atUnit_leftExtend]

/-- **A map that holds, placed between the outer identities, holds.** -/
theorem LHolds.between (l r : List (Fin R.letters)) {σ : LabShape R.letters} {u v : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : LHolds laws CL M) : LHolds laws CL fun ℓ => R.between laws l r (M ℓ) := by
  have h1 := lholds_atUnit (holds_otensor (σ := .prod .unit σ) (σ' := .unit)
    (holds_otensor (holds_oid l) h.extendLeft) (holds_oid r))
  refine (h1.relabel ((Rearr.unitL σ).symm.trans (Rearr.unitR (.prod .unit σ)).symm)).congr (funext fun ℓ => ?_)
  change atUnit (R.regAlgebra laws) (otensor laws (otensor laws (oid laws l)
    (leftExtend (R.regAlgebra laws) (M ℓ))) (oid laws r)) = _
  rw [atUnit_otensor_between, atUnit_leftExtend]

/-! ### The terms at inverted labels -/

/-- **The value at the unit of a record term, at its labels with the slot permutations of a set of positions
inverted, holds.** -/
theorem lholds_termX_invAt {u v : List (Fin R.letters)} (e : Expr R.signature u v) (m : ℕ → Bool) :
    LHolds laws CL (σ := e.labelShape) fun x =>
      R.termX laws e (Expr.invAt e m (Expr.labelsEquiv R.Perms R.readerCount e x)) :=
  lholds_atUnit (holds_term_invAt R laws CL e m)

/-! ### The root -/

variable (R) in
/-- The root `h` as a vector from the empty word. -/
def rootVecH : Matrix ⟦.ref⟧ ⟦.word []⟧ L.K := Matrix.of fun i _ => R.root i

include laws in
/-- The root vector `rootVecH` is the product of the regular embedding, the multiplication of the
    regular algebra and the comultiplied root. -/
theorem rootVecH_eq :
    (Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) *
      (((R.regAlgebra laws).mul ⊗ₖ (1 : Matrix ⟦.word []⟧ ⟦.word []⟧ L.K)) *
      (Matrix.of fun (p : (R.Reg × R.Reg) × Unit) (_ : Unit) => (R.comul *ᵥ R.root) p.1)) = R.rootVecH := by
  have hs := laws.special
  ext i ⟨⟩
  rw [← Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, rootVecH, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Fintype.sum_unique, mul_one]
  have := congrFun (congrArg (· *ᵥ R.root) hs) i
  simp only [Matrix.one_mulVec] at this
  rw [← this]
  simp only [Matrix.mulVec, dotProduct, regAlgebra, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (show (R.Reg × R.Reg × R.Reg) ≃ (R.Reg × R.Reg × R.Reg) from
    ⟨fun p => (p.2.2, p.1, p.2.1), fun p => (p.2.1, p.2.2, p.1), fun p => rfl, fun p => rfl⟩) _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring

/-- The root vector satisfies the planar condition. -/
theorem holds_rootVecH :
    (legCalculus R laws CL).Holds (σ := .unit) (s := .word []) (t := .ref) fun _ => R.rootVecH := by
  rw [← rootVecH_eq (laws := laws)]
  exact (legCalculus R laws CL).const_mul (legCalculus_base R laws CL RecordBase.drop)
    ((legCalculus R laws CL).const_mul ((legCalculus R laws CL).kron_one (w := [])
      (legCalculus_base R laws CL RecordBase.mul)) (legCalculus_base R laws CL RecordBase.rootVec))

include laws in
/-- **`L_h` on the empty word from the generators**: `(m ⊗ 1)((h ⊗ 1) ⊗ 1)(c_[] ⊗ 1) α (1 ⊗ δ)`. -/
theorem rootMat_eq_planar : R.rootMat =
    ((R.regAlgebra laws).mul ⊗ₖ (1 : Matrix ⟦.word []⟧ ⟦.word []⟧ L.K)) *
    (((R.rootVecH ⊗ₖ (1 : Matrix ⟦.ref⟧ ⟦.ref⟧ L.K)) ⊗ₖ (1 : Matrix ⟦.word []⟧ ⟦.word []⟧ L.K)) *
    (((wordPassage (R.refPassage laws) []).c ⊗ₖ (1 : Matrix ⟦.word []⟧ ⟦.word []⟧ L.K)) *
    ((1 : Matrix ⟦.prod (.prod .ref (.word [])) (.word [])⟧ ⟦.prod (.prod .ref (.word [])) (.word [])⟧ L.K).submatrix
      id (Equiv.prodAssoc ⟦.ref⟧ ⟦.word []⟧ ⟦.word []⟧).symm *
    ((1 : Matrix ⟦.ref⟧ ⟦.ref⟧ L.K) ⊗ₖ (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : L.K)))))) := by
  ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp only [rootMat, leftMul, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, rootVecH, wordPassage, RefPassage.trivial,
    Fintype.sum_unique, regAlgebra]
  simp only [mul_one, Prod.mk.injEq, and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- The root matrix is a planar map with free code legs. -/
theorem lholds_rootMat : LHolds laws CL (σ := .unit) (u := []) (v := []) fun _ => R.rootMat := by
  rw [rootMat_eq_planar (laws := laws)]
  exact (legCalculus R laws CL).const_mul ((legCalculus R laws CL).kron_one (w := [])
      (legCalculus_base R laws CL RecordBase.mul))
    ((legCalculus R laws CL).const_mul ((legCalculus R laws CL).kron_one (w := [])
      ((legCalculus R laws CL).kron_const holds_rootVecH (legCalculus R laws CL).one))
    ((legCalculus R laws CL).const_mul ((legCalculus R laws CL).kron_one (w := [])
      (legCalculus_base R laws CL (RecordBase.passage [])))
    ((legCalculus R laws CL).const_mul (legCalculus R laws CL).assoc
      ((legCalculus R laws CL).kron_const (legCalculus R laws CL).one (legCalculus_base R laws CL RecordBase.split)))))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
