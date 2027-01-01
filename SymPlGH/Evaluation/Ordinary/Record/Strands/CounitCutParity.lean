module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The total slot parity of the counit at the cut

See Lemma 17.27.

The counit sees the left and the right unit of its input `A` alike. Read through the slots of the rows and the columns
of `A`, its block is then paired in the two slots of its one input coordinate, so a nonzero entry has equal row and
column indices (`counit_rowCol`), and its slot parity, the parity of the row index plus that of the column index, is
zero at every nonzero entry (`counit_tot`, `counit_tot_cut`): the hypothesis `htot` of `counit_hpM`.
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

/-- **A block on the word of one letter seeing the units of its row slot and its column slot alike has equal row and
column indices, and equal blocks of them, at its nonzero entries**, at live coordinates. -/
theorem counit_rowCol (a : Fin n) (hA : Acts a) {wo : List (Fin n)}
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) [a]) ℂ)
    (hU : ∀ i r r', K * posOp [a] (PosFam.single 0 (letterOps Acts Srow i r r')) =
      K * posOp [a] (PosFam.single 0 (letterOps Acts Scol i r' r)))
    (hlive : ∀ t, (Srow a hA).live t = true) {o : WordIdx (pdim Φ σ) wo} {x : WordIdx (pdim Φ σ) [a]}
    (he : K o x ≠ 0) : (Srow a hA).blk x.1 = (Scol a hA).blk x.1 ∧ (Srow a hA).idx x.1 = (Scol a hA).idx x.1 := by
  have h0 : 0 < ([a] : List (Fin n)).length := by simp
  have hP : OpPairedIn (wordShift Acts Srow [a] 0 h0 hA) (wordShift Acts Scol [a] 0 h0 hA) K :=
    fun i r r' => by
      have e := hU i r r'
      rw [posOp_single_op Acts Srow i r r' [a] 0 h0 hA, posOp_single_op Acts Scol i r' r [a] 0 h0 hA] at e
      exact e
  exact hP.support he (hlive x.1)

/-- **The slot parity of a block from the word of one letter with two strands to the empty word seeing the units of
its two slots alike is zero at its nonzero entries**, when the parities of the two strands are those of the indices of
their slots. -/
theorem counit_tot (a : Fin n) (hA : Acts a) (hs : s a = 2) {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [a])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hU : ∀ i r r', K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')) =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r' r)))
    (hlive : ∀ t, (Srow a hA).live t = true)
    (hpR : ∀ t, parI (tupT Φ σ s tup a t ⟨0, by omega⟩) = upar ((Srow a hA).blk t) ((Srow a hA).idx t))
    (hpC : ∀ t, parI (tupT Φ σ s tup a t ⟨1, by omega⟩) = upar ((Scol a hA).blk t) ((Scol a hA).idx t)) :
    ∀ o i, K o i ≠ 0 → wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = 0 := by
  subst hwo hwi
  intro o i he
  have e := counit_rowCol Srow Scol a hA K hU hlive he
  simp only [wordSlotPar, add_zero, zero_add]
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

include hexM hinjA hinjX hL hR hliveA hptX hptXl hXr hXc hPgl hPgR hPgC hblkA hparA in
/-- **The slot parity of the block of the counit at the cut is zero at its nonzero entries** (Lemma 17.27):
under the law of its coupon family seeing the left and the right units of its input `A` alike, its row and column
indices agree on its block. -/
theorem counit_tot_cut
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      (FA .counit) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI .counit) 0 a c =
        (FA .counit) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI .counit) 0 a c)
    (v : Fin d) (l : J₀) :
    ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO .counit) o + wordSlotPar MTup parI (WI .counit) i =
        wordSlotPar MTup parI (WO .counit) o' + wordSlotPar MTup parI (WI .counit) i' := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwi := counit_input ρ
  have hi0 : 0 < (WI .counit).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WI .counit)[0] := by rw [getElem_of_eq' hwi]; exact hA
  have hU : ∀ i r r', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l *
        posOp (WI .counit) (PosFam.single 0 (letterOps (ActsT ρ) CutRow i r r')) =
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l *
        posOp (WI .counit) (PosFam.single 0 (letterOps (ActsT ρ) CutCol i r' r)) := by
    intro i r r'
    refine guard_in ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl .counit (v, v, v) l _ _ (RowL i r r')
      (ColL i r' r) (RowPt i r r') (hPgR i r r') (ColPt i r' r) (hPgC i r' r) 0 0 ?_
    rw [SHR i r r' _ 0 hi0 hai0, SHC i r' r _ 0 hi0 hai0]
    exact hF _ _ _ _ i r r'
  have htot := counit_tot CutRow CutCol parI upar (ρ.letter .even) hA (sOf_even ρ) (counit_output ρ) hwi _ hU
    (fun t => by rw [cutRow_live]; exact hliveA t)
    (fun t => parI_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
      parI upar blkA hblkA hparA hA t _ rfl)
    (fun t => parI_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
      parI upar blkA hblkA hparA hA t _ (by simp))
  exact fun o i o' i' he he' => (htot o i he).trans (htot o' i' he').symm

include hinj hptX H hinjA hinjX enc encA encE encX ιA in
/-- **The ports of a nonzero entry of a cap at the cut**: none on the empty output, on the input the two tags through
the step of the first, from the label back to it. -/
theorem cap_portsM (b : Bool) (v v₁ v₂ : Fin d) (l : J₀)
    (o : WordIdx (pdim PΦ (someL σ')) (WO (.cap b))) (i : WordIdx (pdim PΦ (someL σ')) (WI (.cap b)))
    (h : guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cap b) (v, v₁, v₂) l o i ≠ 0) :
    WordIn (PortSet ρ PΦ σ' GPt 0 (fun _ => v) (fun _ => (l, l))) (WO (.cap b)) o ∧
      WordIn (PortSet ρ PΦ σ' GPt 2 (fun m => if m = 0 then v else v₁)
        (fun m => if m = 0 then (l, (tagSteps tagTr v : Equiv.Perm J₀) • l)
          else ((tagSteps tagTr v : Equiv.Perm J₀) • l, l))) (WI (.cap b)) i := by
  have key : ∀ {w : List (Fin T.letters)} (_ : w = []) (o' : WordIdx (pdim PΦ (someL σ')) w),
      WordIn (PortSet ρ PΦ σ' GPt 0 (fun _ => v) (fun _ => (l, l))) w o' := fun hw _ => by
    subst hw
    trivial
  exact ⟨key (cap_output ρ b) o, ports_two_zero ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam TCM (.cap b) _ _
    (isSortT_odd ρ b) (cap_input ρ b) (cap_output ρ b) (v, v₁, v₂)
    (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) _)
    (cap_inPort₁ ρ roleOf GPt Pg hinj b _) l o i h⟩

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
