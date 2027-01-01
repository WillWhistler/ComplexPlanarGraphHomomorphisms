module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedImpl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Constant parity sums of the letters of the guarded roles at the cut with matrix indices

See Lemma 17.27.

Take parities of the slot indices at the cut that give a strand of `A` the parity of its matrix index, the row and the
column strand of a typed `X` the parity of its matrix index and the reserved index zero parity zero (`hparA`,
`hparE`, `hpar0`). The units of the slots of the guarded roles at the cut, carried by their coupon families as for the
keyed forms (`copy_hkM`, …), then join indices of equal parity at the letters joining two slots, and the unit strands
are even. So when the slot parity of the output and the input of the block of a guarded role together is the same at
all nonzero entries, every letter of the role has constant parity sum: the copy (`copy_hpM`), a split (`split_hpM`),
a cup (`cup_hpM`) and a cap (`cap_hpM`) of `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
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
  (hpar0 : parI 0 = 0)

include hblkA hparA in
/-- The parity of the first strand of a coordinate of `A` at the cut is that of the index of its row slot. -/
theorem parI_cutA_zero (hA : ActsT ρ (ρ.letter .even)) (t : Fin (pdim PΦ (someL σ') (ρ.letter .even)))
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val = 0) :
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j) = upar ((CutRow _ hA).blk t) ((CutRow _ hA).idx t) := by
  rw [tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj, hparA]
  show _ = upar (CoreT _ t).2.2.1.1 _
  rw [hblkA]
  rfl

include hblkA hparA in
/-- The parity of the second strand of a coordinate of `A` at the cut is that of the index of its column slot. -/
theorem parI_cutA_one (hA : ActsT ρ (ρ.letter .even)) (t : Fin (pdim PΦ (someL σ') (ρ.letter .even)))
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 0) :
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter .even) t j) = upar ((CutCol _ hA).blk t) ((CutCol _ hA).idx t) := by
  rw [tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj, hparA]
  show _ = upar (CoreT _ t).2.2.1.2 _
  rw [hblkA]
  rfl

include hparE in
/-- The parity of the row strand of a coordinate of a typed `X` at the cut is that of the index of its row slot. -/
theorem parI_cutX_row (b : Bool) (hX : ActsT ρ (ρ.letter (.odd b)))
    (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))) (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = 0) :
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j) =
      upar ((CutRow _ hX).blk t) ((CutRow _ hX).idx t) := by
  rw [tupT_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j hj, hparE]
  rfl

include hparE in
/-- The parity of the column strand of a coordinate of a typed `X` at the cut is that of the index of its column
slot. -/
theorem parI_cutX_col (b : Bool) (hX : ActsT ρ (ρ.letter (.odd b)))
    (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))) (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = 3) :
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j) =
      upar ((CutCol _ hX).blk t) ((CutCol _ hX).idx t) := by
  rw [tupT_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j hj, hparE]
  rfl

include hpar0 in
/-- The unit strand of a coordinate of a typed `X` at the cut is even. -/
theorem parI_cutX_unit (b : Bool) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = if b then 1 else 2) :
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (.odd b)) t j) = 0 := by
  have h0 : j.val ≠ 0 := by rw [hj]; split <;> omega
  have h3 : j.val ≠ 3 := by rw [hj]; split <;> omega
  have hm : j.val ≠ multIdx b := by rw [hj]; unfold multIdx; cases b <;> simp
  rw [tupT_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j h0 h3 hm, hpar0]

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hblkA hparA in
/-- **The letters of the block of a copy at the cut have constant parity sums** (Lemma 17.19), under the laws of its
coupon family of its keyed form (`copy_hkM`), when the slot parity of its output and input together is the same at all
nonzero entries. -/
theorem copy_hpM
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO .copy) 1 a c * (FA .copy) z r a c =
          (FA .copy) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI .copy) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO .copy) 0 a c * (FA .copy) z r a c =
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO .copy) 1 a c * (FA .copy) z r a c)
    (v v₁ v₂ : Fin d) (l : J₀)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .copy (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .copy (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO .copy) o + wordSlotPar MTup parI (WI .copy) i =
        wordSlotPar MTup parI (WO .copy) o' + wordSlotPar MTup parI (WI .copy) i')
    (j : Fin 3) :
    KeySumConst parI (copyPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .copy (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have TC := cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
    encE encX ιA ptX H hinjA hinjX hptX
  have hwo := copy_output ρ _ (rfl : ρ.coupon .copy = ρ.coupon .copy)
  have hwi := copy_input ρ _ (rfl : ρ.coupon .copy = ρ.coupon .copy)
  have ho0 : 0 < (WO .copy).length := by rw [hwo]; simp
  have ho1 : 1 < (WO .copy).length := by rw [hwo]; simp
  have hi0 : 0 < (WI .copy).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO .copy)[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hao1 : ActsT ρ (WO .copy)[1] := by rw [getElem_of_eq' hwo]; exact hA
  have hai0 : ActsT ρ (WI .copy)[0] := by rw [getElem_of_eq' hwi]; exact hA
  refine copy_parM crd CutRow CutCol parI upar (ρ.letter .even) hA (sOf_even ρ) hwo hwi _ (fun i r r' => ?_)
    (fun i r r' => ?_) _ _ (fun o i h => ports_one_two ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam TC .copy _ _ _
      (isSortT_even ρ) hwi hwo (v, v₁, v₂) (inPort_first ρ roleOf GPt Pg hinj _ (Or.inl rfl) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inl rfl) _) (outPort_second ρ roleOf GPt Pg hinj _ (Or.inl rfl) _)
      l o i h)
    (fun m => ⟨SCA hA _ _ _ m, SCA hA _ _ _ m⟩)
    (fun t => parI_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
      parI upar blkA hblkA hparA hA t _ rfl)
    (fun t => parI_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
      parI upar blkA hblkA hparA hA t _ (by simp)) htot j
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl .copy (v, v₁, v₂) l _ _ (ColL i r r') (ColL i r r')
      (ColPt i r r') (hPgC i r r') (ColPt i r r') (hPgC i r r') 1 0 ?_
    rw [SHC i r r' _ 1 ho1 hao1, SHC i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r' r).1
  · refine guard_out ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl .copy (v, v₁, v₂) l _ _ (ColL i r' r) (RowL i r r')
      (ColPt i r' r) (hPgC i r' r) (RowPt i r r') (hPgR i r r') 0 1 ?_
    rw [SHC i r' r _ 0 ho0 hao0, SHR i r r' _ 1 ho1 hao1]
    exact (hF _ _ _ _ i r r').2

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hblkA hparA hparE hpar0 hptXblk
  in
/-- **The letters of the block of a split at the cut have constant parity sums** (Lemma 17.19), under the laws of its
coupon family of its keyed form (`split_hkM`), when the slot parity of its output and input together is the same at
all nonzero entries. -/
theorem split_hpM (b : Bool)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.split b)) 0 a c * (FA (.split b)) z r a c =
          (FA (.split b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.split b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.split b)) 1 a c * (FA (.split b)) z r a c =
          (FA (.split b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.split b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.split b)) 0 a c * (FA (.split b)) z r a c =
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.split b)) 1 a c * (FA (.split b)) z r a c)
    (v v₁ v₂ : Fin d) (l : J₀)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.split b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.split b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.split b)) o + wordSlotPar MTup parI (WI (.split b)) i =
        wordSlotPar MTup parI (WO (.split b)) o' + wordSlotPar MTup parI (WI (.split b)) i')
    (j : Fin 5) :
    KeySumConst parI (splitPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.split b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := split_output ρ b
  have hwi := split_input ρ b
  have PRX := parI_cutX_row
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar hparE
  have PCX := parI_cutX_col
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar hparE
  have PRA := parI_cutA_zero
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar blkA hblkA hparA
  have PCA := parI_cutA_one
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar blkA hblkA hparA
  have PUX := parI_cutX_unit
    ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0
  have ho0 : 0 < (WO (.split b)).length := by rw [hwo]; simp
  have ho1 : 1 < (WO (.split b)).length := by rw [hwo]; simp
  have hi0 : 0 < (WI (.split b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.split b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hao1 : ActsT ρ (WO (.split b))[1] := by rw [getElem_of_eq' hwo]; exact hA
  have hai0 : ActsT ρ (WI (.split b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  refine split_parM crd CutRow CutCol parI upar b (ρ.letter (.odd b)) (ρ.letter .even) hX hA (sOf_odd ρ b)
    (sOf_even ρ) hwo hwi _ (fun i r r' => ?_) (fun i r r' => ?_) (fun i r r' => ?_) _ _
    (fun o i h => ports_one_two ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      TCM (.split b) _ _ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _)
      (outPort_second ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _) l o i h)
    (fun m => ⟨SRX b hX _ _ _ m, SRX b hX _ _ _ m⟩) (fun m => ⟨SCX b hX _ _ _ m, SCX b hX _ _ _ m⟩)
    (fun m => SCA hA _ _ _ m) (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) (fun t => PRA hA t _ rfl)
    (fun t => PCA hA t _ (by simp)) (fun t => PUX b t _ rfl) htot j
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.split b) (v, v₁, v₂) l _ _ (RowL i r r')
      (RowL i r r') (RowPt i r r') (hPgR i r r') (RowPt i r r') (hPgR i r r') 0 0 ?_
    rw [SHR i r r' _ 0 ho0 hao0, SHR i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r r').1
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.split b) (v, v₁, v₂) l _ _ (ColL i r r')
      (ColL i r r') (ColPt i r r') (hPgC i r r') (ColPt i r r') (hPgC i r r') 1 0 ?_
    rw [SHC i r r' _ 1 ho1 hao1, SHC i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r' r).2.1
  · refine guard_out ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.split b) (v, v₁, v₂) l _ _ (ColL i r' r)
      (RowL i r r') (ColPt i r' r) (hPgC i r' r) (RowPt i r r') (hPgR i r r') 0 1 ?_
    rw [SHC i r' r _ 0 ho0 hao0, SHR i r r' _ 1 ho1 hao1]
    exact (hF _ _ _ _ i r r').2.2

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hblkA hparA hparE hpar0 hptXblk
  in
/-- **The letters of the block of a cup of `X` at the cut have constant parity sums** (Lemma 17.19), under the laws of
its coupon family of its keyed form (`cup_hkM`), when the slot parity of its output and input together is the same at
all nonzero entries. -/
theorem cup_hpM (b : Bool)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.cup b)) 0 a c * (FA (.cup b)) z r a c =
          (FA (.cup b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.cup b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.cup b)) 1 a c * (FA (.cup b)) z r a c =
          (FA (.cup b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.cup b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.cup b)) 0 a c * (FA (.cup b)) z r a c =
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.cup b)) 1 a c * (FA (.cup b)) z r a c)
    (v v₁ v₂ : Fin d) (l : J₀)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cup b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cup b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.cup b)) o + wordSlotPar MTup parI (WI (.cup b)) i =
        wordSlotPar MTup parI (WO (.cup b)) o' + wordSlotPar MTup parI (WI (.cup b)) i')
    (j : Fin 5) :
    KeySumConst parI (cupPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cup b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hY : ActsT ρ (ρ.letter (.odd (!b))) := Or.inr ⟨!b, rfl⟩
  have hwo := cup_output ρ b
  have hwi := cup_input ρ b
  have PRX := parI_cutX_row
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar hparE
  have PCX := parI_cutX_col
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar hparE
  have PRA := parI_cutA_zero
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar blkA hblkA hparA
  have PCA := parI_cutA_one
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar blkA hblkA hparA
  have PUX := parI_cutX_unit
    ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0
  have ho0 : 0 < (WO (.cup b)).length := by rw [hwo]; simp
  have ho1 : 1 < (WO (.cup b)).length := by rw [hwo]; simp
  have hi0 : 0 < (WI (.cup b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.cup b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hao1 : ActsT ρ (WO (.cup b))[1] := by rw [getElem_of_eq' hwo]; exact hY
  have hai0 : ActsT ρ (WI (.cup b))[0] := by rw [getElem_of_eq' hwi]; exact hA
  refine cup_parM crd CutRow CutCol parI upar b (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (ρ.letter .even) hX hY
    hA (sOf_odd ρ b) (sOf_odd ρ (!b)) (sOf_even ρ) hwo hwi _ (fun i r r' => ?_) (fun i r r' => ?_)
    (fun i r r' => ?_) _ _
    (fun o i h => ports_one_two ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      TCM (.cup b) _ _ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) _)
      (outPort_second ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr ⟨b, rfl⟩)) _) l o i h)
    (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m) (fun m => SCX (!b) hY _ _ _ m)
    (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) (fun t => PRX (!b) hY t _ rfl)
    (fun t => PCX (!b) hY t _ rfl) (fun t => PRA hA t _ rfl) (fun t => PCA hA t _ (by simp))
    (fun t => PUX b t _ rfl) (fun t => PUX (!b) t _ (by cases b <;> rfl)) htot j
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cup b) (v, v₁, v₂) l _ _ (RowL i r r')
      (RowL i r r') (RowPt i r r') (hPgR i r r') (RowPt i r r') (hPgR i r r') 0 0 ?_
    rw [SHR i r r' _ 0 ho0 hao0, SHR i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r r').1
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cup b) (v, v₁, v₂) l _ _ (ColL i r r')
      (ColL i r r') (ColPt i r r') (hPgC i r r') (ColPt i r r') (hPgC i r r') 1 0 ?_
    rw [SHC i r r' _ 1 ho1 hao1, SHC i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r' r).2.1
  · refine guard_out ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cup b) (v, v₁, v₂) l _ _ (ColL i r' r)
      (RowL i r r') (ColPt i r' r) (hPgC i r' r) (RowPt i r r') (hPgR i r r') 0 1 ?_
    rw [SHC i r' r _ 0 ho0 hao0, SHR i r r' _ 1 ho1 hao1]
    exact (hF _ _ _ _ i r r').2.2

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hparE hpar0 hptXblk in
/-- **The letters of the block of a cap of `X` at the cut have constant parity sums** (Lemma 17.19), under the laws of
its coupon family of its keyed form (`cap_hkM`), when the slot parity of its input is the same at all nonzero
entries. -/
theorem cap_hpM (b : Bool)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.cap b)) 0 a c =
          (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.cap b)) 1 a c ∧
        (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.cap b)) 0 a c =
          (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.cap b)) 1 a c)
    (v v₁ v₂ : Fin d) (l : J₀)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cap b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cap b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.cap b)) o + wordSlotPar MTup parI (WI (.cap b)) i =
        wordSlotPar MTup parI (WO (.cap b)) o' + wordSlotPar MTup parI (WI (.cap b)) i')
    (j : Fin 4) :
    KeySumConst parI (capPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cap b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hY : ActsT ρ (ρ.letter (.odd (!b))) := Or.inr ⟨!b, rfl⟩
  have hwo := cap_output ρ b
  have hwi := cap_input ρ b
  have PRX := parI_cutX_row
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar hparE
  have PCX := parI_cutX_col
    ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX parI upar hparE
  have PUX := parI_cutX_unit
    ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0
  have hi0 : 0 < (WI (.cap b)).length := by rw [hwi]; simp
  have hi1 : 1 < (WI (.cap b)).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WI (.cap b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  have hai1 : ActsT ρ (WI (.cap b))[1] := by rw [getElem_of_eq' hwi]; exact hY
  refine cap_parM crd CutRow CutCol parI upar b (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) hX hY (sOf_odd ρ b)
    (sOf_odd ρ (!b)) hwo hwi _ (fun i r r' => ?_) (fun i r r' => ?_) _
    (fun o i h => ports_two_zero ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      TCM (.cap b) _ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) _)
      (cap_inPort₁ ρ roleOf GPt Pg hinj b _) l o i h)
    (fun m => SRX b hX _ _ _ m) (fun m => SRX (!b) hY _ _ _ m)
    (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) (fun t => PRX (!b) hY t _ rfl)
    (fun t => PCX (!b) hY t _ rfl) (fun t => PUX b t _ rfl) (fun t => PUX (!b) t _ (by cases b <;> rfl)) htot j
  · refine guard_in ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cap b) (v, v₁, v₂) l _ _ (RowL i r r')
      (ColL i r' r) (RowPt i r r') (hPgR i r r') (ColPt i r' r) (hPgC i r' r) 1 0 ?_
    rw [SHR i r r' _ 1 hi1 hai1, SHC i r' r _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r r').1.symm
  · refine guard_in ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cap b) (v, v₁, v₂) l _ _ (RowL i r r')
      (ColL i r' r) (RowPt i r r') (hPgR i r r') (ColPt i r' r) (hPgC i r' r) 0 1 ?_
    rw [SHR i r r' _ 0 hi0 hai0, SHC i r' r _ 1 hi1 hai1]
    exact (hF _ _ _ _ i r r').2

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
