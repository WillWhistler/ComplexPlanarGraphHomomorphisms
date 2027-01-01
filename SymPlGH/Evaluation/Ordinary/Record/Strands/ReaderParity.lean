module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedUnitBasis
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitBlockKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Constant parity sums of the reader letters at the cut

See Lemma 17.27.

The block of a reader is the Kronecker operator of its family on the one-letter word of its letter, at the outer
labels. When that operator joins only coordinates whose strands have equal parities, every reader letter has parity
sum zero (`reader_hpM`). It does so on a letter whose strands are all even: a line (`parI_cutLine`) and a letter with
no compiled role, whose strands are the codes of the other letters (`parI_cut_none`, `readerP_of_even`); on `A`,
where it is the diagonal projector of the tag (`readerP_A`); and on a typed `X` when it keeps the indices of the row
and column slots at live coordinates and the parity `Γc`, which is that of the row index plus that of the column
index plus that of the multiplicity strand (`readerP_X`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix BigOperators

section Words

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ : Fin T.letters → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin T.letters → ℕ} {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k} (parI : Fin k → ZMod 2)

/-- **The letters of the block of a family on a one-letter word have parity sum zero** when the Kronecker operator of
the family joins only coordinates whose strands have equal parities. -/
theorem kron_one_keySum {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σ v) b c) (Φ.Idx (ofList σ u) b c) ℂ) (b c : J₀)
    (hP : ∀ t t', readerKron Φ σ x (castFam Φ σ hu hv M) t t' ≠ 0 →
      ∀ j, parI (tupT Φ σ s tup x t j) = parI (tupT Φ σ s tup x t' j)) (j : Fin (s x)) :
    KeySumConst parI (readerPos crd (s x)) (fun o i => (kronAt Φ σ v b c * M b c * (kronAt Φ σ u b c)ᴴ) o i)
      (fun o => toListS s v (tupCoords Φ σ crd s gr tup v o))
      (fun i => toListS s u (tupCoords Φ σ crd s gr tup u i)) j := by
  subst hu hv
  refine keySumConst_of_eq fun o i h => ?_
  obtain ⟨t, u₁⟩ := o
  obtain ⟨t', u₂⟩ := i
  obtain ⟨⟨ξ, hξ⟩, -⟩ := exists_ne_of_mul_conj_ne h
  have hl := coordLabels_of_kronAt_one_ne Φ σ hξ
  have hK : readerKron Φ σ x (castFam Φ σ rfl rfl M) t t' ≠ 0 := by
    rw [readerKron_eq_entry Φ σ x _ b c t t' hl]
    exact h
  rw [readerPos_coords crd x]
  exact hP t t' hK j

/-- **The letters of a collected block have parity sum zero on every family of blocks** whose nonzero entries carry the
strands of the input after the first `L` strands of the output. -/
theorem block_parM {Γ' O I : Type} (L : ℕ) (Bf : Γ' → O → I → ℂ) (sO : O → List (Fin sd)) (sI : I → List (Fin sd))
    (hio : ∀ g o i, Bf g o i ≠ 0 → (sO o).drop L = sI i) (j : Fin 2) :
    KeySumConstFam parI (blockPos crd L) Bf sO sI j :=
  keySumConstFam_of_val parI 0 fun g o i h => by
    have e : ∀ a : ZMod 2, a + a = 0 := by decide
    unfold keySum
    fin_cases j
    · show parI (crdAt crd (sO o) (L + 0)) + parI (crdAt crd (sI i) 0) = 0
      rw [crdAt_drop, hio g o i h, e]
    · show parI (crdAt crd (sO o) (L + 1)) + parI (crdAt crd (sI i) 1) = 0
      rw [crdAt_drop, hio g o i h, e]

/-- **The letter of the root has constant parity sum**: alone on its block of output `A` and empty input, it has the
slot parity of the output when that is the same at all nonzero entries. -/
theorem root_parM (a : Fin T.letters) (hs : s a = 2) {wo wi : List (Fin T.letters)} (hwo : wo = [a]) (hwi : wi = [])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 1) :
    KeySumConst parI (rootPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  refine keySumConst_of_total_one _ htot (fun o i _ => ?_) j
  unfold keySum rootPos
  rw [toListS_one_two crd a hs]
  simp only [wordSlotPar, add_zero]
  rw [coordSlotPar_two tup parI a hs]
  simp only [crdAt, List.getD_cons_zero, List.getD_cons_succ, crdIdx_crd]
  ring

end Words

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


variable (parI : Fin n → ZMod 2) (upar : Blk → Fin B → ZMod 2)
  (hparE : ∀ p, parI (encE p) = upar p.2.1 p.2.2) (hpar0 : parI 0 = 0)

/-- **A matrix commuting with the diagonal units of a slot joins coordinates of one block and one index**, at a live
coordinate. -/
theorem IdxShift.diag_support {O : Type} [Fintype O] [DecidableEq O] (S : IdxShift O Blk B) (Kx : Matrix O O ℂ)
    (h : ∀ i r, S.op i r r * Kx = Kx * S.op i r r) {t t' : O} (hne : Kx t t' ≠ 0) (hl : S.live t = true) :
    S.blk t' = S.blk t ∧ S.idx t' = S.idx t := by
  have e := congrFun (congrFun (h (S.blk t) (S.idx t)) t) t'
  rw [IdxShift.op_mul_apply, ite_eq_left ⟨hl, rfl, rfl⟩, S.set_idx, IdxShift.mul_op_apply] at e
  by_contra hc
  rw [ite_eq_right (fun h' => hc ⟨h'.2.1, h'.2.2⟩)] at e
  exact hne e

/-- **The letters of the block of a reader at the cut have parity sum zero** when the Kronecker operator of its family
joins only coordinates whose strands have equal parities. -/
theorem reader_hpM (x : Fin T.letters) (v : Fin d) (l : J₀)
    (hP : ∀ t t', readerKron PΦ (someL σ') x (readerFam PΦ (someL σ') (Fam [v]) x 0) t t' ≠ 0 →
      ∀ j, parI (tupT PΦ (someL σ') (sOf ρ) MTup x t j) = parI (tupT PΦ (someL σ') (sOf ρ) MTup x t' j))
    (j : Fin (sOf ρ x)) :
    KeySumConst parI (readerPos crd (sOf ρ x)) (fun o i => readerBlk tagTr Fam x v l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j :=
  kron_one_keySum PΦ (someL σ') crd parI (withReaders_input_reader T.signature x)
    (withReaders_output_reader T.signature x) _ l (tagTr v • l) hP j

/-- **A letter whose strands are all even joins strands of equal parity.** -/
theorem readerP_of_even (x : Fin T.letters) (Kx : Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
    (h0 : ∀ t j, parI (tupT PΦ (someL σ') (sOf ρ) MTup x t j) = 0) :
    ∀ t t', Kx t t' ≠ 0 → ∀ j, parI (tupT PΦ (someL σ') (sOf ρ) MTup x t j) =
      parI (tupT PΦ (someL σ') (sOf ρ) MTup x t' j) :=
  fun t t' _ j => (h0 t j).trans (h0 t' j).symm

/-- **The reader of `A` joins strands of equal parity** when its Kronecker operator is the projector of its tag in the
gauge, diagonal on `A`. -/
theorem readerP_A (v : Fin d)
    (hRd : readerKron PΦ (someL σ') (ρ.letter .even) (readerFam PΦ (someL σ') (Fam [v]) (ρ.letter .even) 0) =
      GPt (ρ.letter .even) v) :
    ∀ t t', readerKron PΦ (someL σ') (ρ.letter .even) (readerFam PΦ (someL σ') (Fam [v]) (ρ.letter .even) 0) t t' ≠ 0 →
      ∀ j, parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j) =
        parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t' j) := by
  intro t t' h j
  rw [hRd, gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) (letter_odd_ne_even ρ) v] at h
  by_cases e : t = t'
  · rw [e]
  · exact absurd (Matrix.diagonal_apply_ne _ e) h

include hexM hinjA hinjX hparE hpar0 in
/-- **The reader of a typed `X` joins strands of equal parity** when its Kronecker operator commutes with the diagonal
units of the row and the column slots, has its nonzero entries at live coordinates and commutes with the parity
operator of `Γc`, the parity of the row index plus that of the column index plus that of the multiplicity strand. -/
theorem readerP_X (b : Bool) (Kx : Matrix (Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
      (Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))) ℂ)
    (hcR : ∀ i r, letterOps (ActsT ρ) CutRow i r r (ρ.letter (.odd b)) * Kx =
      Kx * letterOps (ActsT ρ) CutRow i r r (ρ.letter (.odd b)))
    (hcC : ∀ i r, letterOps (ActsT ρ) CutCol i r r (ρ.letter (.odd b)) * Kx =
      Kx * letterOps (ActsT ρ) CutCol i r r (ρ.letter (.odd b)))
    (hrd : ∀ s s', Kx s s' ≠ 0 → liveT P gg σ' liveI (ρ.letter (.odd b)) s = true)
    (Γc : ∀ x : Fin T.letters, Fin (pdim PΦ (someL σ') x) → ZMod 2)
    (hΓr : gradingOp (Γc (ρ.letter (.odd b))) * Kx = Kx * gradingOp (Γc (ρ.letter (.odd b))))
    (hΓX : ∀ t, Γc (ρ.letter (.odd b)) t =
      upar ((CutRow _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutRow _ (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((CutCol _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutCol _ (Or.inr ⟨b, rfl⟩)).idx t) +
      parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩)) :
    ∀ t t', Kx t t' ≠ 0 → ∀ j, parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j) =
      parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t' j) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  intro t t' h j
  have hl := hrd t t' h
  have hR := IdxShift.diag_support (CutRow _ hX) Kx (fun i r => by
    have e := hcR i r
    rwa [letterOps_acts ρ P gg σ' _ i r r _ hX] at e) h (by rw [cutRow_live]; exact hl)
  have hC := IdxShift.diag_support (CutCol _ hX) Kx (fun i r => by
    have e := hcC i r
    rwa [letterOps_acts ρ P gg σ' _ i r r _ hX] at e) h (by rw [cutCol_live]; exact hl)
  have hΓe : Γc (ρ.letter (.odd b)) t = Γc (ρ.letter (.odd b)) t' := by
    have e := congrFun (congrFun hΓr t) t'
    simp only [gradingOp, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    rw [mul_comm] at e
    exact eq_of_sgn_eq (mul_left_cancel₀ h e)
  have PRX := parI_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE b hX
  have PCX := parI_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE b hX
  have PUX := parI_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 b
  by_cases h0 : j.val = 0
  · rw [PRX t j h0, PRX t' j h0, hR.1, hR.2]
  by_cases h3 : j.val = 3
  · rw [PCX t j h3, PCX t' j h3, hC.1, hC.2]
  by_cases hm : j.val = if b then 2 else 1
  · have ej : j = ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩ := Fin.ext hm
    rw [ej]
    have e1 := hΓX t
    have e2 := hΓX t'
    rw [hΓe, e2, hR.1, hR.2, hC.1, hC.2] at e1
    exact (add_left_cancel e1).symm
  · have hu : j.val = if b then 1 else 2 := by
      have hlt := j.isLt
      have hs := sOf_odd ρ b
      cases b <;> simp at hm ⊢ <;> omega
    rw [PUX t j hu, PUX t' j hu]

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
