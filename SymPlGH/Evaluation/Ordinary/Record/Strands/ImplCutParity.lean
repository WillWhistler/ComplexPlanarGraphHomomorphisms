module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplRoleParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Constant parity sums of the letters of the gates through implementers at the cut

See Lemma 17.27.

At the cut with matrix indices, with the parities of the slot indices of `MatrixUnitCutParity` and implementers
homogeneous of degrees on the blocks, the letters of an edge, a line exchange, an even and an odd field and an odd leaf
have constant parity sums when the slot parity of the output and the input of the block together is the same at all
nonzero entries: the letters through the implementers the degrees at the blocks of the tags, the letters of the lines
and the unit strands zero, the carrier the total minus the others (`edge_hpM`, `exch_hpM`, `evenField_hpM`,
`oddField_hpM`, `oddLeaf_hpM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix UnitImpl
open SymPlGH.Algebra.Super (gradingOp sgn sgn_mul_self)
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

include hpar0 in
/-- The strands of a line at the cut are even. -/
theorem parI_cutLine (ℓ : LineLetter N) (t : Fin (pdim PΦ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
    (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    parI (tupT PΦ (someL σ') (sOf ρ) MTup (ρ.letter (CompiledLetter.ofLine ℓ)) t j) = 0 := by
  rw [cutM_lineTup ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA ℓ t j, hpar0]

/-- The sign of a parity times twice another is one. -/
theorem sgn_mul_add_self (a b : ZMod 2) : sgn (a * (b + b)) = 1 := by
  have e : b + b = 0 := by revert b; decide
  rw [e, mul_zero, SymPlGH.Algebra.Super.sgn_zero]

/-- **The parity operator to an even power at one position of a word is the identity.** -/
theorem posOp_single_parDiag_self (w : List (Fin T.letters)) (m : ℕ)
    (Γc : ∀ x : Fin T.letters, Fin (pdim PΦ (someL σ') x) → ZMod 2) (b : ZMod 2) :
    posOp w (PosFam.single m (parDiag Γc (b + b))) = 1 := by
  have e : b + b = 0 := by revert b; decide
  have h1 : PosFam.single m (parDiag Γc (b + b)) = (1 : PosFam (pdim PΦ (someL σ'))) := by
    funext k x
    rw [e]
    by_cases hk : k = m
    · subst hk
      ext s s'
      simp [PosFam.single, parDiag, gradingOp, Matrix.one_apply, Matrix.diagonal_apply, SymPlGH.Algebra.Super.sgn_zero]
    · simp [PosFam.single, hk]
  rw [h1, posOp_one]

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hparE hpar0 in
/-- **The letters of the block of an edge at the cut have constant parity sums** (Lemma 17.20), under the laws of
its keyed form with odd units (`edge_hkW_par`), with implementers homogeneous of degrees, when the slot parity of its
output and input together is the same at all nonzero entries. -/
theorem edge_hpM [Fintype Blk] (b : Bool) (JΨ JΦ : UnitImpl Blk B) (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀) (Γc : ∀ x : Fin T.letters, Fin (pdim PΦ (someL σ') x) → ZMod 2)
    (hΓt : ∀ x v, gradingOp (Γc x) * GPt x v = GPt x v * gradingOp (Γc x))
    (hΓg : ∀ x v, gradingOp (Γc x) * Pg x v = Pg x v * gradingOp (Γc x))
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (upar i p * (upar i p + upar i q)) •
          (gUnits gg σ' (unitConjF JΨ ML) i p q x a b *
            colBlocks PΦ (someL σ') (parDiag Γc (upar i p + upar i q)) x a b))
            (WO (.edge b)) 0 l (EKl (.edge b) (v, v₁, v₂) l) * (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) =
          (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i q p) (WI (.edge b)) 0 l (EKl (.edge b) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (fun x a b => sgn (upar i q * (upar i q + upar i p)) •
          (gUnits gg σ' (unitConjF JΦ MR) i q p x a b *
            colBlocks PΦ (someL σ') (parDiag Γc (upar i q + upar i p)) x a b))
            (WO (.edge b)) 0 l (EKl (.edge b) (v, v₁, v₂) l) * (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) =
          (FA (.edge b)) z r l (EKl (.edge b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.edge b)) 0 l (EKl (.edge b) (v, v₁, v₂) l))
    (wΨ wΦ : Blk → ZMod 2) (hdΨ : ImplDeg JΨ upar wΨ) (hdΦ : ImplDeg JΦ upar wΦ)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.edge b)) o + wordSlotPar MTup parI (WI (.edge b)) i =
        wordSlotPar MTup parI (WO (.edge b)) o' + wordSlotPar MTup parI (WI (.edge b)) i')
    (j : Fin 4) :
    KeySumConst parI (edgePos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) (v, v₁, v₂) l with hGdef
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := edge_output ρ b
  have hwi := edge_input ρ b
  have ho0 : 0 < (WO (.edge b)).length := by rw [hwo]; simp
  have hi0 : 0 < (WI (.edge b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.edge b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hai0 : ActsT ρ (WI (.edge b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  have hW : ∀ i p, JΨ.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.edge b)) 0 ho0 hao0).op j r s) i p p *
      G = G * (wordShift (ActsT ρ) CutCol (WI (.edge b)) 0 hi0 hai0).op i p p := fun i p => by
    have h := edge_comm_implRow_par ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML MR Fam
      hexM hinjA hinjX hL hR hptXl hXr hXc Pg hPgl hPgR hPgC upar Γc hΓt hΓg (.edge b) JΨ (v, v₁, v₂) l 0 0 ho0 hi0
      hao0 hai0 i p p (fun z r => (hF z r i p p).1)
    rwa [posOp_single_parDiag_self, Matrix.mul_one, sgn_mul_add_self, one_smul] at h
  have hV : ∀ i p, JΦ.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.edge b)) 0 ho0 hao0).op j r s) i p p *
      G = G * (wordShift (ActsT ρ) CutRow (WI (.edge b)) 0 hi0 hai0).op i p p := fun i p => by
    have h := edge_comm_implCol_par ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML MR Fam
      hexM hinjA hinjX hL hR hptXl hXr hXc Pg hPgl hPgR hPgC upar Γc hΓt hΓg (.edge b) JΦ (v, v₁, v₂) l 0 0 ho0 hi0
      hao0 hai0 i p p (fun z r => (hF z r i p p).2)
    rwa [posOp_single_parDiag_self, Matrix.mul_one, sgn_mul_add_self, one_smul] at h
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)) 0
      (ρ.letter (.odd b)) t → (CoreT _ t).2.2.1 = blkXv b v₁ := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht
  have PRX := parI_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PCX := parI_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PUX := parI_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0
  exact edge_parM crd CutRow CutCol parI upar b JΨ JΦ.tr (ρ.letter (.odd b)) hX (sOf_odd ρ b) hwo hwi ho0 hi0 hao0
    hai0 G hW hV
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)))
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v) (fun _ => (l, EKl (.edge b) (v, v₁, v₂) l)))
    (fun o i h => ports_one_one ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.edge b) _ _ hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩)))) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))) _) l o i h)
    (blkXv b v₁).1 (blkXv b v₁).2 (fun t ht => ⟨congrArg Prod.fst (hbl t ht), congrArg Prod.snd (hbl t ht)⟩)
    (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m) wΨ wΦ hdΨ hdΦ.tr
    (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) (fun t => PUX b t _ rfl) htot j

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hparE hpar0 in
/-- **The letters of the block of a line exchange at the cut have constant parity sums** (Section 17), under the laws
of its keyed form (`exch_hkW_plain`), with implementers homogeneous of degrees, when the slot parity of its output and
input together is the same at all nonzero entries. -/
theorem exch_hpM [Fintype Blk] (ℓ : LineLetter N) (b : Bool) (JL JR : UnitImpl Blk B)
    (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀) (lam : ZMod 2)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (upar i p + upar i q)) •
          gUnits gg σ' (unitConjF JL ML) i p q x a b) (WO (.exch ℓ b)) 0 l
            (EKl (.exch ℓ b) (v, v₁, v₂) l) * (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) =
          (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.exch ℓ b)) 1 l (EKl (.exch ℓ b) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (upar i p + upar i q)) •
          gUnits gg σ' (unitConjF JR MR) i p q x a b) (WO (.exch ℓ b)) 0 l
            (EKl (.exch ℓ b) (v, v₁, v₂) l) * (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) =
          (FA (.exch ℓ b)) z r l (EKl (.exch ℓ b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.exch ℓ b)) 1 l (EKl (.exch ℓ b) (v, v₁, v₂) l))
    (wL wR : Blk → ZMod 2) (hdL : ImplDeg JL upar wL) (hdR : ImplDeg JR upar wR)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.exch ℓ b)) o + wordSlotPar MTup parI (WI (.exch ℓ b)) i =
        wordSlotPar MTup parI (WO (.exch ℓ b)) o' + wordSlotPar MTup parI (WI (.exch ℓ b)) i')
    (j : Fin 6) :
    KeySumConst parI (exchPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.exch ℓ b) (v, v₁, v₂) l with hGdef
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := exch_output ρ ℓ b
  have hwi := exch_input ρ ℓ b
  have ho0 : 0 < (WO (.exch ℓ b)).length := by rw [hwo]; simp
  have hi1 : 1 < (WI (.exch ℓ b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.exch ℓ b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hai1 : ActsT ρ (WI (.exch ℓ b))[1] := by rw [getElem_of_eq' hwi]; exact hX
  set Lo : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, (tagSteps tagTr v₁ : Equiv.Perm J₀) • l)
    else ((tagSteps tagTr v₁ : Equiv.Perm J₀) • l, EKl (.exch ℓ b) (v, v₁, v₂) l) with hLo
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR ℓ • l) else (lineR ℓ • l, EKl (.exch ℓ b) (v, v₁, v₂) l)
    with hLi
  have hW : ∀ i p, JL.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.exch ℓ b)) 0 ho0 hao0).op j r s) i p p *
      G = G * (wordShift (ActsT ρ) CutRow (WI (.exch ℓ b)) 1 hi1 hai1).op i p p := fun i p => by
    have h := guard_comm_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML Fam
      hexM hinjA hinjX hL hptXl hXr Pg hPgl hPgR (.exch ℓ b) JL (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p p _
      (sgn_mul_self _) (fun z r => (hF z r i p p).1)
    rwa [sgn_mul_add_self, one_smul] at h
  have hV : ∀ i p, JR.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.exch ℓ b)) 0 ho0 hao0).op j r s)
      i p p * G = G * (wordShift (ActsT ρ) CutCol (WI (.exch ℓ b)) 1 hi1 hai1).op i p p := fun i p => by
    have h := guard_comm_implCol_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX MR Fam
      hexM hinjA hinjX hR hptXl hXc Pg hPgl hPgC (.exch ℓ b) JR (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p p _
      (sgn_mul_self _) (fun z r => (hF z r i p p).2)
    rwa [sgn_mul_add_self, one_smul] at h
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 2 (fun _ => v₁) Lo 0 (ρ.letter (.odd b)) t →
      (CoreT _ t).2.2.1 = blkXv b v₁ := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 0 t ht
  have PRX := parI_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PCX := parI_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PUX := parI_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0
  exact exch_parM crd CutRow CutCol parI upar b JL JR.tr (ρ.letter (.odd b)) (ρ.letter (CompiledLetter.ofLine ℓ)) hX
    (sOf_odd ρ b) (sOf_ofLine ρ ℓ)
    (parI_cutLine ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 ℓ)
    hwo hwi ho0 hi1 hao0 hai1 G hW hV
    (PortSet ρ PΦ σ' GPt 2 (fun _ => v₁) Lo) (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_exch ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines TCM (.exch ℓ b) ℓ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (exch_inPort ρ roleOf GPt Pg hinj ℓ b _) (exch_outPort ρ roleOf GPt Pg hinj ℓ b _) l o i h)
    (blkXv b v₁).1 (blkXv b v₁).2 (fun t ht => ⟨congrArg Prod.fst (hbl t ht), congrArg Prod.snd (hbl t ht)⟩)
    (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m) wL wR hdL hdR.tr
    (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) (fun t => PUX b t _ rfl) htot j

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hblkA hparA hpar0 in
/-- **The letters of the block of an even field at the cut have constant parity sums** (Section 17), under the
laws of its keyed form with odd units (`evenField_hkW_par`), with implementers homogeneous of degrees. -/
theorem evenField_hpM [Fintype Blk] (r₀ : Fin N) (JL JR : UnitImpl Blk B) (v v₁ v₂ : Fin d) (l : J₀) (lam : ZMod 2)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (upar i p + upar i q)) •
          gUnits gg σ' (unitConjF JL ML) i p q x a b) (WO (.evenField r₀)) 0 l
            (EKl (.evenField r₀) (v, v₁, v₂) l) * (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) =
          (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.evenField r₀)) 1 l
              (EKl (.evenField r₀) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' (unitConjF JR MR) i p q) (WO (.evenField r₀)) 0 l
            (EKl (.evenField r₀) (v, v₁, v₂) l) * (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) =
          (FA (.evenField r₀)) z r l (EKl (.evenField r₀) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.evenField r₀)) 1 l
              (EKl (.evenField r₀) (v, v₁, v₂) l))
    (wL wR : Blk → ZMod 2) (hdL : ImplDeg JL upar wL) (hdR : ImplDeg JR upar wR) (j : Fin 3) :
    KeySumConst parI (evenFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.evenField r₀) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.evenField r₀) (v, v₁, v₂) l with hGdef
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := evenField_output ρ r₀
  have hwi : (WI (.evenField r₀)) = [ρ.letter (CompiledLetter.ofLine (r₀, false)), ρ.letter .even] :=
    evenField_input ρ r₀
  have ho0 : 0 < (WO (.evenField r₀)).length := by rw [hwo]; simp
  have hi1 : 1 < (WI (.evenField r₀)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.evenField r₀))[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hai1 : ActsT ρ (WI (.evenField r₀))[1] := by rw [getElem_of_eq' hwi]; exact hA
  set Lo : ℕ → J₀ × J₀ := fun _ => (l, EKl (.evenField r₀) (v, v₁, v₂) l) with hLo
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR (r₀, false) • l)
    else (lineR (r₀, false) • l, EKl (.evenField r₀) (v, v₁, v₂) l) with hLi
  have hW : ∀ i p, JL.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.evenField r₀)) 0 ho0 hao0).op j r s)
      i p p * G = G * (wordShift (ActsT ρ) CutRow (WI (.evenField r₀)) 1 hi1 hai1).op i p p := fun i p => by
    have h := guard_comm_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML Fam
      hexM hinjA hinjX hL hptXl hXr Pg hPgl hPgR (.evenField r₀) JL (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p p _
      (sgn_mul_self _) (fun z r => (hF z r i p p).1)
    rwa [sgn_mul_add_self, one_smul] at h
  have hV : ∀ i p, JR.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.evenField r₀)) 0 ho0 hao0).op j r s)
      i p p * G = G * (wordShift (ActsT ρ) CutCol (WI (.evenField r₀)) 1 hi1 hai1).op i p p := fun i p =>
    guard_comm_implCol ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX MR Fam hexM hinjA hinjX
      hR hptXl hXc Pg hPgl hPgC (.evenField r₀) JR (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1
      (fun z r i p q => (hF z r i p q).2) i p p
  have hcore : ∀ t t', PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo 0 (ρ.letter .even) t →
      PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo 0 (ρ.letter .even) t' → (CoreT _ t).2.2 = (CoreT _ t').2.2 :=
    fun t t' ht ht' => portSet_core_A ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hliveA hA 1 _ _ 0
      t t' ht ht'
  have PRA := parI_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar blkA hblkA hparA
  have PCA := parI_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar blkA hblkA hparA
  exact evenField_parM crd CutRow CutCol parI upar JL JR.tr (ρ.letter (CompiledLetter.ofLine (r₀, false)))
    (ρ.letter .even) hA (sOf_ofLine ρ (r₀, false)) (sOf_even ρ)
    (parI_cutLine ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 (r₀, false))
    hwo hwi ho0 hi1 hao0 hai1 G hW hV
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo) (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_line_one ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines (.evenField r₀) (r₀, false) _ _ hwi hwo (v, v₁, v₂)
      (inPort_line ρ roleOf GPt Pg hinj _ (Or.inl ⟨r₀, rfl⟩) _)
      (outPort_field ρ roleOf GPt Pg hinj _ (Or.inl ⟨r₀, rfl⟩) _) l o i h)
    (fun t t' ht ht' => ⟨congrArg (fun p => p.1.1) (hcore t t' ht ht'),
      congrArg (fun p => p.1.2) (hcore t t' ht ht')⟩)
    (fun m => SRA hA _ _ _ m) (fun m => SCA hA _ _ _ m) wL wR hdL hdR.tr
    (fun t => PRA hA t _ rfl) (fun t => PCA hA t _ (by simp)) j

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hblkA hparA hparE hpar0 in
/-- **The letters of the block of an odd field at the cut have constant parity sums** (Section 17), under the
laws of its keyed form with odd units (`oddField_hkW_par`), with implementers homogeneous of degrees, when the slot
parity of its output and input together is the same at all nonzero entries. -/
theorem oddField_hpM [Fintype Blk] (r₀ : Fin N) (b : Bool) (JL JR : UnitImpl Blk B)
    (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀) (lam : ZMod 2)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (upar i p + upar i q)) •
          gUnits gg σ' (unitConjF JL ML) i p q x a b) (WO (.oddField r₀ b)) 0 l
            (EKl (.oddField r₀ b) (v, v₁, v₂) l) * (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) =
          (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.oddField r₀ b)) 1 l
              (EKl (.oddField r₀ b) (v, v₁, v₂) l) ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' (unitConjF JR MR) i p q) (WO (.oddField r₀ b)) 0 l
            (EKl (.oddField r₀ b) (v, v₁, v₂) l) * (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) =
          (FA (.oddField r₀ b)) z r l (EKl (.oddField r₀ b) (v, v₁, v₂) l) *
            shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.oddField r₀ b)) 1 l
              (EKl (.oddField r₀ b) (v, v₁, v₂) l))
    (wL wR : Blk → ZMod 2) (hdL : ImplDeg JL upar wL) (hdR : ImplDeg JR upar wR)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.oddField r₀ b)) o + wordSlotPar MTup parI (WI (.oddField r₀ b)) i =
        wordSlotPar MTup parI (WO (.oddField r₀ b)) o' + wordSlotPar MTup parI (WI (.oddField r₀ b)) i')
    (j : Fin 4) :
    KeySumConst parI (oddFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddField r₀ b) (v, v₁, v₂) l with hGdef
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := oddField_output ρ r₀ b
  have hwi : (WI (.oddField r₀ b)) = [ρ.letter (CompiledLetter.ofLine (r₀, !b)), ρ.letter .even] :=
    oddField_input ρ r₀ b
  have ho0 : 0 < (WO (.oddField r₀ b)).length := by rw [hwo]; simp
  have hi1 : 1 < (WI (.oddField r₀ b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.oddField r₀ b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hai1 : ActsT ρ (WI (.oddField r₀ b))[1] := by rw [getElem_of_eq' hwi]; exact hA
  set Lo : ℕ → J₀ × J₀ := fun _ => (l, EKl (.oddField r₀ b) (v, v₁, v₂) l) with hLo
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR (r₀, !b) • l)
    else (lineR (r₀, !b) • l, EKl (.oddField r₀ b) (v, v₁, v₂) l) with hLi
  have hW : ∀ i p, JL.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WO (.oddField r₀ b)) 0 ho0 hao0).op j r s)
      i p p * G = G * (wordShift (ActsT ρ) CutRow (WI (.oddField r₀ b)) 1 hi1 hai1).op i p p := fun i p => by
    have h := guard_comm_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML Fam
      hexM hinjA hinjX hL hptXl hXr Pg hPgl hPgR (.oddField r₀ b) JL (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1 i p p _
      (sgn_mul_self _) (fun z r => (hF z r i p p).1)
    rwa [sgn_mul_add_self, one_smul] at h
  have hV : ∀ i p, JR.tr.conj (fun j r s => (wordShift (ActsT ρ) CutCol (WO (.oddField r₀ b)) 0 ho0 hao0).op j r s)
      i p p * G = G * (wordShift (ActsT ρ) CutCol (WI (.oddField r₀ b)) 1 hi1 hai1).op i p p := fun i p =>
    guard_comm_implCol ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX MR Fam hexM hinjA hinjX
      hR hptXl hXc Pg hPgl hPgC (.oddField r₀ b) JR (v, v₁, v₂) l 0 1 ho0 hi1 hao0 hai1
      (fun z r i p q => (hF z r i p q).2) i p p
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo 0 (ρ.letter (.odd b)) t →
      (CoreT _ t).2.2.1 = blkXv b v₁ := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 1 _ _ 0 t ht
  have PRX := parI_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PCX := parI_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PRA := parI_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar blkA hblkA hparA
  have PCA := parI_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar blkA hblkA hparA
  exact oddField_parM crd CutRow CutCol parI upar JL JR.tr (ρ.letter (CompiledLetter.ofLine (r₀, !b)))
    (ρ.letter .even) (ρ.letter (.odd b)) hA hX (sOf_ofLine ρ (r₀, !b)) (sOf_even ρ) (sOf_odd ρ b)
    (parI_cutLine ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 (r₀, !b))
    hwo hwi ho0 hi1 hao0 hai1 G hW hV
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v₁) Lo) (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_line_one ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines (.oddField r₀ b) (r₀, !b) _ _ hwi hwo (v, v₁, v₂)
      (inPort_line ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨r₀, b, rfl⟩)) _)
      (outPort_field ρ roleOf GPt Pg hinj _ (Or.inr ⟨r₀, b, rfl⟩) _) l o i h)
    (blkXv b v₁).1 (blkXv b v₁).2 (fun t ht => ⟨congrArg Prod.fst (hbl t ht), congrArg Prod.snd (hbl t ht)⟩)
    (fun m => SRA hA _ _ _ m) (fun m => SCA hA _ _ _ m) wL wR hdL hdR.tr
    (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) (fun t => PRA hA t _ rfl)
    (fun t => PCA hA t _ (by simp)) htot j

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hparE hpar0 in
/-- **The letters of the block of an odd leaf at the cut have constant parity sums** (Section 17), under the law of
its keyed form with odd units (`oddLeaf_hkW_par`), with an implementer homogeneous of a degree, when the slot parity
of its input is the same at all nonzero entries. -/
theorem oddLeaf_hpM [Fintype Blk] (r₀ : Fin N) (b : Bool) (J : UnitImpl Blk B) (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v)
    (v v₁ v₂ : Fin d) (l : J₀) (lam : ZMod 2)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (i : Blk) (p q : Fin B),
      (FA (.oddLeaf r₀ b)) z r l (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (fun x a b => sgn (lam * (upar i p + upar i q)) •
            gUnits gg σ' (unitConjF J ML) i p q x a b) (WI (.oddLeaf r₀ b)) 1 l
            (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l) =
        (FA (.oddLeaf r₀ b)) z r l (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l) *
          shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.oddLeaf r₀ b)) 1 l
            (EKl (.oddLeaf r₀ b) (v, v₁, v₂) l))
    (w : Blk → ZMod 2) (hd : ImplDeg J upar w)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO (.oddLeaf r₀ b)) o + wordSlotPar MTup parI (WI (.oddLeaf r₀ b)) i =
        wordSlotPar MTup parI (WO (.oddLeaf r₀ b)) o' + wordSlotPar MTup parI (WI (.oddLeaf r₀ b)) i')
    (j : Fin 3) :
    KeySumConst parI (oddLeafPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j := by
  set G := guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.oddLeaf r₀ b) (v, v₁, v₂) l with hGdef
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := oddLeaf_output ρ r₀ b
  have hwi : (WI (.oddLeaf r₀ b)) = [ρ.letter (CompiledLetter.ofLine (r₀, b)), ρ.letter (.odd b)] :=
    oddLeaf_input ρ r₀ b
  have hi1 : 1 < (WI (.oddLeaf r₀ b)).length := by rw [hwi]; simp
  have hai1 : ActsT ρ (WI (.oddLeaf r₀ b))[1] := by rw [getElem_of_eq' hwi]; exact hX
  set Li : ℕ → J₀ × J₀ := fun m => if m = 0 then (l, lineR (r₀, b) • l) else (lineR (r₀, b) • l, l) with hLi
  have hW : ∀ i p, G * J.conj (fun j r s => (wordShift (ActsT ρ) CutRow (WI (.oddLeaf r₀ b)) 1 hi1 hai1).op j r s)
      i p p = G * (wordShift (ActsT ρ) CutCol (WI (.oddLeaf r₀ b)) 1 hi1 hai1).op i p p := fun i p => by
    have h := guard_in_implRow_sgn ρ roleOf tagTr lineR P gg σ' fam tagIx rowI colI blkX multX liveI ptX ML MR Fam
      hexM hinjA hinjX hL hR hptXl hXr hXc Pg hPgl hPgR hPgC (.oddLeaf r₀ b) J (v, v₁, v₂) l 1 1 hi1 hi1 hai1 hai1 i p
      p _ (sgn_mul_self _) (fun z r => hF z r i p p)
    rwa [sgn_mul_add_self, one_smul] at h
  have hbl : ∀ t, PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li 1 (ρ.letter (.odd b)) t →
      (CoreT _ t).2.2.1 = blkXv b v := fun t ht =>
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b 2 _ _ 1 t ht
  have PRX := parI_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  have PCX := parI_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX
    parI upar hparE
  exact oddLeaf_parM crd CutRow CutCol parI upar J (ρ.letter (CompiledLetter.ofLine (r₀, b))) (ρ.letter (.odd b)) hX
    (sOf_ofLine ρ (r₀, b)) (sOf_odd ρ b)
    (parI_cutLine ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 (r₀, b))
    hwo hwi hi1 hai1 G hW (PortSet ρ PΦ σ' GPt 2 (fun _ => v) Li)
    (fun o i h => ports_line_zero ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      H.lines (.oddLeaf r₀ b) (r₀, b) _ hwi hwo (v, v₁, v₂)
      (inPort_line ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr ⟨r₀, b, rfl⟩)) _) l o i h)
    (blkXv b v).1 (fun t ht => congrArg Prod.fst (hbl t ht)) (fun m => SCX b hX _ _ _ m) w hd
    (fun t => PRX b hX t _ rfl) (fun t => PCX b hX t _ rfl) htot j

include hexM hinjA hinjX in
/-- **The letter of the block of the counit at the cut has constant parity sum** (Lemma 17.19) when the slot parity of
its input is the same at all nonzero entries. -/
theorem counit_hpM (v : Fin d) (l : J₀)
    (htot : ∀ o i o' i', guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l o i ≠ 0 →
      guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l o' i' ≠ 0 →
      wordSlotPar MTup parI (WO .counit) o + wordSlotPar MTup parI (WI .counit) i =
        wordSlotPar MTup parI (WO .counit) o' + wordSlotPar MTup parI (WI .counit) i')
    (j : Fin 1) :
    KeySumConst parI (counitPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .counit (v, v, v) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j :=
  counit_parM crd parI (ρ.letter .even) (sOf_even ρ) (counit_output ρ) (counit_input ρ) _ htot j

include hpar0 in
/-- **The letter of a line swap at the cut has parity sum zero** on every family of blocks of its coupon: its strands
are those of lines. -/
theorem swap_hpM (ℓ ℓ' : LineLetter N) {Γ' : Type}
    (Bf : Γ' → AtomBlock PΦ σ' (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))) (j : Fin 1) :
    KeySumConstFam parI (swapPos crd) (fun g o i => Bf g o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) j :=
  swap_parM crd parI (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (CompiledLetter.ofLine ℓ'))
    (sOf_ofLine ρ ℓ) (sOf_ofLine ρ ℓ')
    (parI_cutLine ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA parI hpar0 ℓ')
    (swap_output ρ ℓ ℓ') (swap_input ρ ℓ ℓ') Bf j

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
