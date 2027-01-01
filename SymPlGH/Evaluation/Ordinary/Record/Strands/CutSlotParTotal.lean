module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SlotParTotal
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The total slot parity of the blocks of the guarded roles at the cut

See Section 17.

Take a parity `Γc` of the coordinates at the cut and its difference from the slot parity (`cutCorr`). On a typed `X`
whose parity is that of its row index plus that of its column index plus that of its multiplicity strand the
difference vanishes (`cutCorr_odd`); on the sets of the ports of a word, where the coordinates of a sort letter lie in
the support of the projector of one tag and all coordinates at one position have one pair of labels, it is the same
when on `A` it depends only on the labels and the tag and on the other letters only on the labels
(`cutCorr_portSet`). So the block of a guarded role whose coupon family commutes with the parity operators of `Γc`,
with nonzero entries on the sets of its ports, has the same slot parity of the output and the input together at all
nonzero entries (`cutTot_of_ports`): the hypothesis `htot` of the role lemmas (`copy_hpM`, …).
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
  (hparE : ∀ p, parI (encE p) = upar p.2.1 p.2.2)
  (hpar0 : parI 0 = 0) (Γc : ∀ x : Fin T.letters, Fin (pdim PΦ (someL σ') x) → ZMod 2)

/-- **The difference of a parity of the coordinates at the cut from the slot parity.** -/
def cutCorr (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) : ZMod 2 :=
  Γc x t + coordSlotPar MTup parI x t

/-- A parity of the coordinates is the slot parity plus its difference from it. -/
theorem cutCorr_spec (x : Fin T.letters) (t : Fin (pdim PΦ (someL σ') x)) :
    Γc x t = coordSlotPar MTup parI x t + cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc
      x t := by
  unfold cutCorr
  have k : ∀ a b : ZMod 2, a = b + (a + b) := by decide
  exact k _ _

include hparE hpar0 in
/-- **On a typed `X` the difference vanishes** when its parity is that of its row index plus that of its column index
plus that of its multiplicity strand. -/
theorem cutCorr_odd (b : Bool)
    (hΓX : ∀ t, Γc (ρ.letter (.odd b)) t =
      upar ((CutRow _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutRow _ (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((CutCol _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutCol _ (Or.inr ⟨b, rfl⟩)).idx t) +
      parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩))
    (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))) :
    cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc (ρ.letter (.odd b)) t = 0 := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  unfold cutCorr
  rw [coordSlotPar_four MTup parI _ (sOf_odd ρ b) t, hΓX,
    parI_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar
      hparE b hX t ⟨0, by have := sOf_odd ρ b; omega⟩ rfl,
    parI_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar
      hparE b hX t ⟨3, by have := sOf_odd ρ b; omega⟩ rfl]
  have k : ∀ r c m : ZMod 2, r + c + m + (r + m + 0 + c) = 0 := by decide
  have k' : ∀ r c m : ZMod 2, r + c + m + (r + 0 + m + c) = 0 := by decide
  cases b
  · rw [parI_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 false t
      ⟨2, by have := sOf_odd ρ false; omega⟩ rfl]
    exact k _ _ _
  · rw [parI_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 true t
      ⟨1, by have := sOf_odd ρ true; omega⟩ rfl]
    exact k' _ _ _

include hparE hpar0 in
/-- **The difference is the same on the sets of the ports of a word** when it vanishes on a typed `X`, depends on `A`
only on the labels and the tag, and on the other letters only on the labels. -/
theorem cutCorr_portSet
    (hΓX : ∀ b t, Γc (ρ.letter (.odd b)) t =
      upar ((CutRow _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutRow _ (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((CutCol _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutCol _ (Or.inr ⟨b, rfl⟩)).idx t) +
      parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩))
    (hΓA : ∀ t t', coordLabels PΦ (someL σ') (ρ.letter .even) t = coordLabels PΦ (someL σ') (ρ.letter .even) t' →
      (CoreT _ t).2.1 = (CoreT _ t').2.1 →
      cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc (ρ.letter .even) t =
        cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc (ρ.letter .even) t')
    (hΓo : ∀ x, x ≠ ρ.letter .even → (∀ b, x ≠ ρ.letter (.odd b)) → ∀ t t',
      coordLabels PΦ (someL σ') x t = coordLabels PΦ (someL σ') x t' →
      cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc x t =
        cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc x t')
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters) (t t' : Fin (pdim PΦ (someL σ') x))
    (ht : PortSet ρ PΦ σ' GPt len vs Ls m x t) (ht' : PortSet ρ PΦ σ' GPt len vs Ls m x t') :
    cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc x t =
      cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc x t' := by
  by_cases hX : ∃ b, x = ρ.letter (.odd b)
  · obtain ⟨b, rfl⟩ := hX
    rw [cutCorr_odd ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar
      hparE hpar0 Γc b (hΓX b) t, cutCorr_odd ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA
      hexM hinjA hinjX parI upar hparE hpar0 Γc b (hΓX b) t']
  · by_cases hA : x = ρ.letter .even
    · subst hA
      exact hΓA t t' (ht.2.2.trans ht'.2.2.symm)
        ((famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))).trans
          (famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht'.2.1 (isSortT_even ρ))).symm)
    · exact hΓo x hA (fun b h => hX ⟨b, h⟩) t t' (ht.2.2.trans ht'.2.2.symm)

include hexM hinjA hinjX hptXl hPgl hparE hpar0 in
/-- **The total slot parity of the block of a guarded role at the cut** (Lemma 17.19): when the parity operators of
`Γc` commute with the projectors of the tags and the grade projectors, the coupon family at the configuration and
the label commutes with them in Kronecker coordinates, the difference of `Γc` from the slot parity is as in
`cutCorr_portSet`, and the nonzero entries of the block have their coordinates in the sets of the ports of its words,
the slot parity of the output and the input together is the same at all nonzero entries. -/
theorem cutTot_of_ports (k : CompiledRole N W) (τ : Config d) (l : J₀)
    (hΓt : ∀ x v, gradingOp (Γc x) * GPt x v = GPt x v * gradingOp (Γc x))
    (hΓg : ∀ x v, gradingOp (Γc x) * Pg x v = Pg x v * gradingOp (Γc x))
    (hΨ : (kronAt PΦ (someL σ') (WO k) l (EKl k τ l))ᴴ * posOp (WO k) (gradFam Γc) *
        kronAt PΦ (someL σ') (WO k) l (EKl k τ l) * Fam (cfgList τ) (Fin.castAdd T.letters (ρ.coupon k), refs₀) l
          (EKl k τ l) =
      Fam (cfgList τ) (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (EKl k τ l) *
        ((kronAt PΦ (someL σ') (WI k) l (EKl k τ l))ᴴ * posOp (WI k) (gradFam Γc) *
          kronAt PΦ (someL σ') (WI k) l (EKl k τ l)))
    (hΓX : ∀ b t, Γc (ρ.letter (.odd b)) t =
      upar ((CutRow _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutRow _ (Or.inr ⟨b, rfl⟩)).idx t) +
      upar ((CutCol _ (Or.inr ⟨b, rfl⟩)).blk t) ((CutCol _ (Or.inr ⟨b, rfl⟩)).idx t) +
      parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t
        ⟨if b then 2 else 1, by have := sOf_odd ρ b; split <;> omega⟩))
    (hΓA : ∀ t t', coordLabels PΦ (someL σ') (ρ.letter .even) t = coordLabels PΦ (someL σ') (ρ.letter .even) t' →
      (CoreT _ t).2.1 = (CoreT _ t').2.1 →
      cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc (ρ.letter .even) t =
        cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc (ρ.letter .even) t')
    (hΓo : ∀ x, x ≠ ρ.letter .even → (∀ b, x ≠ ρ.letter (.odd b)) → ∀ t t',
      coordLabels PΦ (someL σ') x t = coordLabels PΦ (someL σ') x t' →
      cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc x t =
        cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc x t')
    (lenO lenI : ℕ) (vsO vsI : ℕ → Fin d) (LsO LsI : ℕ → J₀ × J₀)
    (hnz : ∀ o i, guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l o i ≠ 0 →
      WordIn (PortSet ρ PΦ σ' GPt lenO vsO LsO) (WO k) o ∧ WordIn (PortSet ρ PΦ σ' GPt lenI vsI LsI) (WI k) i) :
    ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam k τ l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO k) o + wordSlotPar MTup parI (WI k) i =
        wordSlotPar MTup parI (WO k) o' + wordSlotPar MTup parI (WI k) i' :=
  wordSlotPar_const_of_comm Γc MTup parI
    (cutCorr ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc) _
    (cutCorr_spec ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI Γc)
    (guardBlk_comm_grading ρ roleOf tagTr lineR GPt Pg Fam (gaugePt_labels ρ P gg σ' fam tagIx ptX hptXl) hPgl Γc
      k τ l hΓt hΓg hΨ) _ _ hnz
    (fun m x t t' => cutCorr_portSet ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX parI upar hparE hpar0 Γc hΓX hΓA hΓo lenO vsO LsO m x t t')
    (fun m x t t' => cutCorr_portSet ρ P gg σ' fam mult tagIx enc rowI colI blkX multX liveI encA encE encX ιA ptX hexM
      hinjA hinjX parI upar hparE hpar0 Γc hΓX hΓA hΓo lenI vsI LsI m x t t')

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
