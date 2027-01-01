module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitImplementers
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of the guarded roles through implementers at the cut

See Lemma 17.27.

When the coupon family of a guarded role carries the units of a letter of its input to the images of the units of a
letter of its output under an implementer (the units in the gauge, `unitConjF`), the block of the role carries the
units of the row slot of the input to the images of the units of the row slot of the output under the implementer
(`guard_comm_implRow`), and likewise for the column slots, the indices exchanged (`guard_comm_implCol`). The images of
units read with exchanged indices are the images under the transposed implementer (`UnitImpl.conj_swap`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped Matrix

namespace UnitImpl

variable {Blk : Type} {B : ℕ}

/-- **The transposed implementer**: the transposes of the inverse and of the matrices, for units read with their two
indices exchanged. -/
def tr (J : UnitImpl Blk B) : UnitImpl Blk B where
  blk := J.blk
  W j := (J.Wi j)ᵀ
  Wi j := (J.W j)ᵀ
  mul_inv j := by rw [← Matrix.transpose_mul, J.mul_inv, Matrix.transpose_one]
  inv_mul j := by rw [← Matrix.transpose_mul, J.inv_mul, Matrix.transpose_one]

/-- **The image of a unit read with exchanged indices** is the image under the transposed implementer. -/
theorem conj_swap (J : UnitImpl Blk B) {M : Type} [AddCommMonoid M] [Module ℂ M] (f : Blk → Fin B → Fin B → M)
    (i : Blk) (p q : Fin B) : J.conj (fun i' r s => f i' s r) i p q = J.tr.conj f i q p := by
  unfold conj tr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  show _ = (J.Wi i q s * J.W i r p) • f (J.blk i) s r
  rw [mul_comm]

end UnitImpl

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Linearity of the operators by position and of the letter columns -/

section Linear

variable {n : ℕ} {dim : Fin n → ℕ} {κ : Type} [Fintype κ]

/-- Shifting by one a family concentrated at position zero gives the identity family. -/
theorem posFam_shift_single_zero (M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
    PosFam.shift 1 (PosFam.single 0 M) = (1 : PosFam dim) := by
  funext k
  simp [PosFam.shift, PosFam.single]

/-- Shifting by one a family concentrated at position `m + 1` gives the family concentrated at
    position `m`. -/
theorem posFam_shift_single_succ (m : ℕ) (M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
    PosFam.shift 1 (PosFam.single (m + 1) M) = PosFam.single m M := by
  funext k
  simp [PosFam.shift, PosFam.single]

/-- **The operator by position of a combination of letter operators at a position of a word** is the combination of
the operators by position. -/
theorem posOp_single_sum (c : κ → ℂ) (Lk : κ → ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :
    ∀ (w : List (Fin n)) (m : ℕ), m < w.length →
      posOp w (PosFam.single m (fun x => ∑ k, c k • Lk k x)) = ∑ k, c k • posOp w (PosFam.single m (Lk k))
  | [], _, hm => absurd hm (Nat.not_lt_zero _)
  | a :: w, 0, _ => by
    ext ⟨ja, j⟩ ⟨ja', j'⟩
    simp only [posOp_cons_apply, posFam_shift_single_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [PosFam.single, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  | a :: w, m + 1, hm => by
    have ih := posOp_single_sum c Lk w m (by simpa using hm)
    have hs : ∀ M : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ, PosFam.single (m + 1) M 0 = 1 :=
      fun M => by simp [PosFam.single]
    ext ⟨ja, j⟩ ⟨ja', j'⟩
    simp only [posOp_cons_apply, hs, posFam_shift_single_succ, ih, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

end Linear

section CutRoles
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)

open scoped Notation.PΦ_2_strands Notation.CoreT Notation.MTup Notation.GPt Notation.GPg

variable (hexM : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hL : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)
  (hliveA : ∀ s : Fin (pdim PΦ (someL σ') (ρ.letter .even)), liveT P gg σ' liveI (ρ.letter .even) s = true)
  (hptXlive : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → liveT P gg σ' liveI (ρ.letter (.odd b)) s = true)
  (blkXv : Bool → Fin d → Blk × Blk)
  (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coreT P gg σ' fam blkX multX (ρ.letter (.odd b)) s).2.2.1 = blkXv b v)

open scoped Notation.CutRow Notation.CutCol Notation.MFr Notation.WO Notation.WI Notation.FA

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k) (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).1)
  (hptXl : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
    coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s = coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s')
  (hXr : ∀ b v i r s, letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)))
  (hXc : ∀ b v i r s, letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)))

open scoped Notation.RowL Notation.ColL Notation.RowPt Notation.ColPt Notation.PtL Notation.SRA Notation.SCA
  Notation.SRX Notation.SCX Notation.TIP Notation.KRA Notation.KCA Notation.KRX Notation.KCX Notation.SHR Notation.SHC
  Notation.TCM

variable (Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hPgl : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hPgR : ∀ i r s x v, letterOps (ActsT ρ) CutRow i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutRow i r s x)
  (hPgC : ∀ i r s x v, letterOps (ActsT ρ) CutCol i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutCol i r s x)

open scoped Notation.EKl

include hexM hinjA hinjX hR hptXl hXc hPgl hPgC in
/-- **A guarded role through an implementer on the column slots** (Lemma 17.27): when its coupon family,
at the label of its left face and the end of its input, carries the right units of the letter at the position `m'` of
its input to the images under `J` of the right units of the letter at the position `m` of its output, in the gauge,
its block carries the units of the column slot of the input to the images under the transposed implementer of the
units of the column slot of the output. -/
theorem guard_comm_implCol (k : CompiledRole N W) (J : UnitImpl Blk B) (τ : Config d) (l : J₀) (m m' : ℕ)
    (hm : m < (WO k).length) (hm' : m' < (WI k).length) (ho : ActsT ρ (WO k)[m]) (hi : ActsT ρ (WI k)[m'])
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' (unitConjF J MR) i p q) (WO k) m l (EKl k τ l) * (FA k) z r l (EKl k τ l) =
        (FA k) z r l (EKl k τ l) * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI k) m' l (EKl k τ l))
    (i : Blk) (p q : Fin B) :
    J.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO k) m hm ho).op j r s) i p q *
        guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l =
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l *
        (wordShift (ActsT ρ) CutCol (WI k) m' hm' hi).op i p q := by
  set Lo : ∀ x : Fin T.letters, Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ :=
    fun x => ∑ rs : Fin B × Fin B, (J.W i rs.1 q * J.Wi i p rs.2) • letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1 x
    with hLo
  have hLl : ∀ x s s', Lo x s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
    intro x s s' h
    simp only [hLo, Matrix.sum_apply] at h
    obtain ⟨rs, -, hrs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at hrs
    exact (ColL (J.blk i) rs.2 rs.1) x s s' (right_ne_zero_of_mul hrs)
  have hLt : ∀ x v, Lo x * GPt x v = GPt x v * Lo x := fun x v => by
    have hr : ∀ r s, letterOps (ActsT ρ) CutCol (J.blk i) r s x * GPt x v =
        GPt x v * letterOps (ActsT ρ) CutCol (J.blk i) r s x := fun r s => (ColPt (J.blk i) r s) x v
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hr]
  have hLg : ∀ x v, Lo x * Pg x v = Pg x v * Lo x := fun x v => by
    simp only [hLo, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hPgC (J.blk i) _ _ x v]
  have hcol : colBlocks PΦ (someL σ') Lo (WO k)[m] = gUnits gg σ' (unitConjF J MR) i q p (WO k)[m] := by
    funext a b
    have e : ∀ rs : Fin B × Fin B, colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1)
        (WO k)[m] a b = gUnits gg σ' MR (J.blk i) rs.1 rs.2 (WO k)[m] a b := fun rs =>
      congrFun (congrFun (colBlocks_cutCol_eq ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR
        (J.blk i) rs.2 rs.1 _ ho) a) b
    simp only [colBlocks] at e ⊢
    simp only [hLo, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
    simp only [gUnits, unitConjF, UnitImpl.conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΨ := guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl k τ l Lo _ hLl (ColL i p q) hLt hLg (ColPt i p q)
    (hPgC i p q) m m' (by
      rw [shapeAt_congr PΦ (someL σ') _ _ _ m hm hcol, SHC i p q _ m' hm' hi]
      exact hF _ _ i q p)
  rw [posOp_single_op (ActsT ρ) CutCol i p q _ m' hm' hi, hLo,
    posOp_single_sum (fun rs : Fin B × Fin B => J.W i rs.1 q * J.Wi i p rs.2)
      (fun rs => letterOps (ActsT ρ) CutCol (J.blk i) rs.2 rs.1) _ m hm] at hΨ
  simp only [posOp_single_op (ActsT ρ) CutCol _ _ _ _ m hm ho] at hΨ
  rw [← hΨ, ← UnitImpl.conj_swap]
  unfold UnitImpl.conj
  rw [← Finset.univ_product_univ, Finset.sum_product, Matrix.sum_mul]

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
