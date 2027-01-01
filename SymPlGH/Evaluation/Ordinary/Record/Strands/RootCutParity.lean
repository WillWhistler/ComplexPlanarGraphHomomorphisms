module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The constant parity sum of the root at the cut

See Lemma 17.27.

The root emits the left and the right unit of its output `A` alike. Read through the slots of the rows and the columns
of `A`, its block is then balanced in the two slots of its one output coordinate, so a nonzero entry has equal row and
column indices (`root_rowCol`). Its slot parity, the parity of the row index plus that of the column index, is zero at
every nonzero entry (`root_tot`), and the letter of the root has constant parity sum (`root_hpM`).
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

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {k : ℕ} {s : Fin n → ℕ} {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k}
  {Blk : Type} [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B) (parI : Fin k → ZMod 2) (upar : Blk → Fin B → ZMod 2)

/-- **A block on the word of one letter emitting the units of its row slot and its column slot alike has equal row
and column indices, and equal blocks of them, at its nonzero entries**, at live coordinates. -/
theorem root_rowCol (a : Fin n) (hA : Acts a) {wi : List (Fin n)}
    (K : Matrix (WordIdx (pdim Φ σ) [a]) (WordIdx (pdim Φ σ) wi) ℂ)
    (hU : ∀ i r r', posOp [a] (PosFam.single 0 (letterOps Acts Srow i r' r)) * K =
      posOp [a] (PosFam.single 0 (letterOps Acts Scol i r r')) * K)
    (hlive : ∀ t, (Srow a hA).live t = true) {o : WordIdx (pdim Φ σ) [a]} {x : WordIdx (pdim Φ σ) wi}
    (he : K o x ≠ 0) : (Srow a hA).blk o.1 = (Scol a hA).blk o.1 ∧ (Srow a hA).idx o.1 = (Scol a hA).idx o.1 := by
  have h0 : 0 < ([a] : List (Fin n)).length := by simp
  have hBal : OpBalancedOut (wordShift Acts Srow [a] 0 h0 hA) (wordShift Acts Scol [a] 0 h0 hA) K :=
    fun i r r' => by
      have e := hU i r r'
      rw [posOp_single_op Acts Srow i r' r [a] 0 h0 hA, posOp_single_op Acts Scol i r r' [a] 0 h0 hA] at e
      exact e
  exact hBal.support he (hlive o.1)

/-- **The slot parity of a block on the word of one letter with two strands emitting the units of its two slots alike
is zero at its nonzero entries**, when the parities of the two strands are those of the indices of their slots. -/
theorem root_tot (a : Fin n) (hA : Acts a) (hs : s a = 2) {wo wi : List (Fin n)} (hwo : wo = [a]) (hwi : wi = [])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r' r)) * K =
      posOp wo (PosFam.single 0 (letterOps Acts Scol i r r')) * K)
    (hlive : ∀ t, (Srow a hA).live t = true)
    (hpR : ∀ t, parI (tupT Φ σ s tup a t ⟨0, by omega⟩) = upar ((Srow a hA).blk t) ((Srow a hA).idx t))
    (hpC : ∀ t, parI (tupT Φ σ s tup a t ⟨1, by omega⟩) = upar ((Scol a hA).blk t) ((Scol a hA).idx t)) :
    ∀ o i, K o i ≠ 0 → wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = 0 := by
  subst hwo hwi
  intro o i he
  have e := root_rowCol Srow Scol a hA K hU hlive he
  simp only [wordSlotPar, add_zero]
  rw [coordSlotPar_two tup parI a hs, hpR, hpC, e.1, e.2]
  have k : ∀ z : ZMod 2, z + z = 0 := by decide
  exact k _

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
  (blkA : Gy (someL σ' (ρ.letter .even)) → Blk)
  (hblkA : ∀ t, (CoreT (ρ.letter .even) t).2.2.1 =
    (blkA (CoreT _ t).2.1, blkA (ιA _ (CoreT _ t).2.1)))
  (hparA : ∀ p, parI (encA (ρ.letter .even) p) = upar (blkA p.2.1) p.2.2)

include hexM hinjA hinjX hL hR hliveA hblkA hparA in
/-- **The letter of the root at the cut has constant parity sum** (Lemma 17.27): under the law of its coupon
family emitting the left and the right units of its output `A` alike, its row and column indices agree on its block,
and the parity sum of its letter, the slot parity of its output, is zero. -/
theorem root_hpM
    (hF : ∀ (i : Blk) (p q : Fin B) (l : J₀),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO .root) 0 l l *
          Fam [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) l l =
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO .root) 0 l l *
          Fam [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) l l)
    (l : J₀) (j : Fin 1) :
    KeySumConst parI (rootPos crd) (fun o i => rootBlk ρ Fam l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := root_output ρ
  have ho0 : 0 < (WO .root).length := by rw [hwo]; simp
  have hao0 : ActsT ρ (WO .root)[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hU : ∀ i r r', posOp (WO .root) (PosFam.single 0 (letterOps (ActsT ρ) CutRow i r' r)) * rootBlk ρ Fam l =
      posOp (WO .root) (PosFam.single 0 (letterOps (ActsT ρ) CutCol i r r')) * rootBlk ρ Fam l := by
    intro i r r'
    unfold rootBlk
    refine kron_posOp_out _ _ (RowL i r' r) (ColL i r r') 0 0 l l _ ?_
    rw [SHR i r' r _ 0 ho0 hao0, SHC i r r' _ 0 ho0 hao0]
    exact hF i r' r l
  have htot := root_tot CutRow CutCol parI upar (ρ.letter .even) hA (sOf_even ρ) hwo (root_input ρ) _ hU
    (fun t => by rw [cutRow_live]; exact hliveA t)
    (fun t => parI_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
      parI upar blkA hblkA hparA hA t _ rfl)
    (fun t => parI_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
      parI upar blkA hblkA hparA hA t _ (by simp))
  exact root_parM PΦ (someL σ') crd parI (ρ.letter .even) (sOf_even ρ) hwo (root_input ρ) _
    (fun o i o' i' he he' => (htot o i he).trans (htot o' i' he').symm) j

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
