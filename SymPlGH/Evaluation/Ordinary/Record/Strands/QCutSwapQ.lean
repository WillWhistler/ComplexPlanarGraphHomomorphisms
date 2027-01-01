module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QPlainTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainTagConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QReaderBlind
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the line swaps read off at the cut, type Q

See Lemma 17.27.

The reader letters of a line read off by keys are one exactly at the index of the strand of the line at the label
(`qKeyFrRL_line`, `qKeyFrRL_line_supp`, `qKeyFrRL_line_codes`), and the reader letters at the slots the plain roles
read are diagonal (`qKeyFrRL_isDiag`). At the cut the matrix parts of a line have the unit grade and vanishing index
tuples, so every strand of a line swap is the unit strand `crd (1, 0)` (`swap_strands_cut`), the gate of a line swap
is one at it, and with the lines on the index pair `(0, 0)` the sector-blind matrix part of a line swap is its gate and
the sign of its crossings times the signed matrix part (`swap_hblk_cut`). Where the law holds this matrix part is the
union at the unit grade of the matrix parts of the line swap (`qSwapBlk_blind`), so the letter of a line swap is read
off from it (`swap_hread_cut`): the hypotheses `hPl`, `hRd`, `hLT`, `hL`, `hblk` and `hread` of `qM₀TableK_swap`.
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

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section QLines

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G) {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (trX : Bool → J₀ → Fin d → G) {dim₀ : Fin T.letters → ℕ} (κ : Lp.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (K : QKeyBlocks ρ dim₀ (G := G) (n := n) (d := d) (J₀ := J₀))
  (str : ∀ w : List (Fin T.letters), WordIdx dim₀ w → List (Fin sd))

/-- Every tuple of matrix parts lies in the full sets. -/
theorem wordIn₀_true : ∀ (w : List (Fin T.letters)) (o : WordIdx dim₀ w),
    WordIn₀ (fun (_ : ℕ) (x : Fin T.letters) (_ : Fin (dim₀ x)) => True) w o
  | [], _ => trivial
  | _ :: w, (_, o) => ⟨trivial, wordIn₀_true w o⟩

/-- The reader letters of a line read off by keys vanish off the unit transition. -/
theorem qKeyFrRL_line_off [NeZero n] (m : LineLetter N) (l : J₀) (j : Fin 4) (v : Fin d) (h : G) (hh : h ≠ 1) :
    qKeyFrRL tagTr trX κ crd K str (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v h l = 0 := by
  simp only [qKeyFrRL, qKeyReader, letterOf_letter, CompiledLetter.ofLine]
  exact ite_eq_right hh

/-- **The reader letters of a line read off by keys** are one at the index of the strand of the line at the label. -/
theorem qKeyFrRL_line [NeZero n] (m : LineLetter N) (l : J₀) (j : Fin 4) (v : Fin d) :
    qKeyFrRL tagTr trX κ crd K str (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v 1 l =
      Matrix.single (lineIdxAt (K.lineIdx m l) j) (lineIdxAt (K.lineIdx m l) j) 1 := by
  simp only [qKeyFrRL, qKeyReader, letterOf_letter, CompiledLetter.ofLine, ↓reduceIte]

/-- **A nonzero diagonal reader entry of a line read off by keys** sits at the strand of the line at the label. -/
theorem qKeyFrRL_line_supp [NeZero n] (m : LineLetter N) (l : J₀) (j : Fin 4) (v : Fin d) (z : Fin sd)
    (hz : rdDiag crd (qKeyFrRL tagTr trX κ crd K str) (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v l z ≠ 0) :
    z = crd (1, lineIdxAt (K.lineIdx m l) j) := by
  obtain ⟨g, μ, rfl, hF⟩ := exists_of_readerL_diag_ne crd hz
  by_cases hg : g = 1
  · subst hg
    rw [qKeyFrRL_line, Matrix.single_apply] at hF
    by_cases hμ : lineIdxAt (K.lineIdx m l) j = μ
    · rw [hμ]
    · exact absurd (by rw [ite_eq_right (fun h => hμ h.1)]) hF
  · exact absurd (by rw [qKeyFrRL_line_off tagTr trX κ crd K str m l j v g hg, Matrix.zero_apply]) hF

/-- **The diagonal reader entry of a line read off by keys at a strand coordinate of the unit transition**: one
exactly at the index of its strand at the label. -/
theorem rdDiag_qline_crd [NeZero n] (m : LineLetter N) (j : Fin 4) (v : Fin d) (l : J₀) (μ : Fin n) :
    rdDiag crd (qKeyFrRL tagTr trX κ crd K str) (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v l (crd (1, μ)) =
      if lineIdxAt (K.lineIdx m l) j = μ then 1 else 0 := by
  simp only [rdDiag, readerL, gradedL_crd, blockL, id, ↓reduceIte, qKeyFrRL_line, Matrix.single_apply, and_self]

/-- **The reader letters read off by keys at the slots the plain roles read are diagonal.** -/
theorem qKeyFrRL_isDiag [NeZero n] (s : Slot N T.letters T.signature.coupons) (v : Fin d) (h : G) (l : J₀)
    (hs : PlainRd ρ s) : (qKeyFrRL tagTr trX κ crd K str s v h l).IsDiag := by
  intro μ ν hμν
  rcases hs with ⟨m, j, rfl⟩ | ⟨j, rfl⟩
  · show qKeyReader tagTr trX κ crd K str (ρ.letter (CompiledLetter.ofLine m)) j v h l μ ν = 0
    simp only [qKeyReader, letterOf_letter, CompiledLetter.ofLine]
    by_cases hc : h = 1
    · rw [ite_eq_left hc, Matrix.single_apply]
      exact ite_eq_right fun hc => hμν (hc.1.symm.trans hc.2)
    · rw [ite_eq_right hc, Matrix.zero_apply]
  · show qKeyGradeReader tagTr crd K str (ρ.letter .even) j v h l μ ν = 0
    unfold qKeyGradeReader
    split_ifs
    · exact Matrix.diagonal_apply_ne _ hμν
    · rfl

/-- **The strand pair of a line at a label**: the coordinates of its index pair at the unit transition. -/
abbrev qKeyCS (m : LineLetter N) (l : J₀) : Fin sd × Fin sd :=
  (crd (1, (K.lineIdx m l).1), crd (1, (K.lineIdx m l).2))

/-- **The reader letters of a line read off by keys accept only the strands of the line at the label.** -/
theorem qKeyFrRL_line_codes [NeZero n] (m : LineLetter N) (v : Fin d) (l : J₀) (z : Fin sd) :
    (rdDiag crd (qKeyFrRL tagTr trX κ crd K str) (.reader (ρ.letter (CompiledLetter.ofLine m)) ⟨0, by norm_num⟩)
        v l z ≠ 0 → z = (qKeyCS crd K m l).1) ∧
      (rdDiag crd (qKeyFrRL tagTr trX κ crd K str) (.reader (ρ.letter (CompiledLetter.ofLine m)) ⟨1, by norm_num⟩)
        v l z ≠ 0 → z = (qKeyCS crd K m l).2) :=
  ⟨fun h => qKeyFrRL_line_supp tagTr trX κ crd K str m l _ v z h,
    fun h => qKeyFrRL_line_supp tagTr trX κ crd K str m l _ v z h⟩

end QLines



variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K) [Nonempty Blk]

open scoped Notation.GG_2_strands Notation.PG Notation.QTup Notation.TupQ Notation.CRow Notation.CCol Notation.CoreOf
  Notation.RowOf Notation.ColOf

variable (hσ : Function.Injective σ')

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  {Gq : Type} [CommGroup Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
  (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k') (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open scoped Notation.QT_strands SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC Notation.K₀ Notation.LK Notation.TupF

open Classical

variable {d : ℕ} (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)

variable [Nonempty Gq] {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (tg : Fin d → G')
  (hPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → Option.map Prod.fst (CoreOf _ t).2.1 = some (tg v))
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (Pr Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (hPl : ∀ x t s s', Pr x t s s' ≠ 0 → coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hPgl : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hcP : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pr x t =
    Pr x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPg : ∀ b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * Pg x t =
    Pg x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (sec : ∀ x, Fin ((hQ.qCoords hlA2 hlX2 hσ).dim₀ x) → Fin 2)
  (hsec : ∀ b x h m r, sec x ((hQ.slotQ hσ hlA2 hlX2 b x h).set m r) = sec x m)
  (Bt : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoords hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (hub : ∀ a : RefAtom (withReaders T.signature), Fin ((withReaders T.signature).output a.1).length ⊕
    Fin ((withReaders T.signature).input a.1).length)

open scoped Notation.CF_strands Notation.BM Notation.QPS Notation.STR SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.AC
  Notation.WOC Notation.WIC Notation.WOK Notation.WIK Notation.AK Notation.UQ

variable [NeZero d] {Dp : ℕ} {e : Fin d ≃ Fin Dp} [MulAction Gq J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (Pgt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψt : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (tagTr : Fin d → Gq)
  (hgrPt : ∀ v t, InSupp (Pt (ρ.letter .even) v) t → grT PG (someL σ') gr (ρ.letter .even) t = tagTr v)
  (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels PG (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels PG (someL σ') x s).1)
  (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
    Ψt a (tagPointAt ι e t (idx a)) =
      cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt (List.ofFn t)) (ptAt PG (someL σ') Pgt (List.ofFn t))
        (Fam (List.ofFn t)) a)
  (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
    Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hPlz : ∀ z x t s s', ptAt PG (someL σ') Pt z x t s s' ≠ 0 →
    coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hPglz : ∀ z x t s s', ptAt PG (someL σ') Pgt z x t s s' ≠ 0 →
    coordLabels PG (someL σ') x s = coordLabels PG (someL σ') x s')
  (hcPz : ∀ z b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * ptAt PG (someL σ') Pt z x t =
    ptAt PG (someL σ') Pt z x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (hcPgz : ∀ z b i r s x t, letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x * ptAt PG (someL σ') Pgt z x t =
    ptAt PG (someL σ') Pgt z x t * letterOps (ActsT ρ) (hQ.cutSlotQ hσ b) i r s x)
  (Btz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)
  (τz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ ((withReaders T.signature).output a.1) →
      WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ ((withReaders T.signature).input a.1) → Fin 2)
  (κ : Lp.K →+* ℂ) (par : Fin sd → ZMod 2)
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → Gq →
    QAtomBlock (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → Gq →
    QAtomBlock (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin (qCodeN σ' P G' Blk B K) × Fin (qCodeN σ' P G' Blk B K))
  (Btc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).output a.1))
      (WordIdx (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx ((withReaders T.signature).input a.1)) ℂ)

open scoped Notation.QCQ_strands Notation.LKG Notation.TWc Notation.STRf Notation.LFt Notation.CFt

variable {kyE : Bool → Fin 4 → Prop} {kyX : LineLetter N → Bool → Fin 6 → Prop} {kyEv : Fin N → Fin 3 → Prop}
  {kyO : Fin N → Bool → Fin 4 → Prop} {kyL : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.KBc Notation.CFG Notation.AT Notation.QTX Notation.S2

set_option hygiene false in
local notation "STRb" w:max o:max => toListS (sOf ρ) w (tupCoordsQ (sOf ρ) (QTX).gr₀ (QTX).tup₀ crd w o)

open scoped Notation.C1

set_option hygiene false in
local notation "WSO" ℓ:max ℓ':max => (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))

set_option hygiene false in
local notation "WSI" ℓ:max ℓ':max => (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))

variable (hgrL : ∀ (ℓ : LineLetter N) (t : Fin (pdim PG (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
    grT PG (someL σ') gr (ρ.letter (CompiledLetter.ofLine ℓ)) t = 1)
  (trX : Bool → J₀ → Fin d → Gq)

include hgrL in
/-- **The strands of a matrix part of a line at the cut** are two unit strands. -/
theorem line_strands_cut (ℓ : LineLetter N) (a : Fin ((QCQ).dim₀ (ρ.letter (CompiledLetter.ofLine ℓ)))) :
    (List.ofFn fun j => crd ((QTX).gr₀ _ a, (QTX).tup₀ _ a j)) = [C1, C1] := by
  have e : (fun j => crd ((QTX).gr₀ _ a, (QTX).tup₀ _ a j)) = fun _ => C1 := funext fun j => by
    rw [hQ.gr₀_line ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet hgrL ℓ a,
      hQ.lineTup₀_zero ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet ℓ a j]
  rw [e, List.ofFn_const, sOf_ofLine ρ ℓ]
  rfl

include hgrL in
/-- **The strand list of a tuple of matrix parts of two lines at the cut** is four unit strands. -/
theorem two_lines_strands_cut (ℓ₁ ℓ₂ : LineLetter N) (w : List (Fin T.letters))
    (hw : w = [ρ.letter (CompiledLetter.ofLine ℓ₁), ρ.letter (CompiledLetter.ofLine ℓ₂)])
    (o : WordIdx (QCQ).dim₀ w) : STRb w o = [C1, C1, C1, C1] := by
  obtain ⟨a, b, -, -, h⟩ := S2 (fun _ _ _ => True) w hw o (wordIn₀_true w o)
  rw [h, hQ.line_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd hgrL ℓ₁ a,
    hQ.line_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd hgrL ℓ₂ b]
  rfl

/-- **The gate of a line swap is one at the unit strands** when the lines sit on the index pair `(0, 0)`. -/
theorem swap_gate_cut (hlix : ∀ m l, lineIdx m l = (0, 0)) (ℓ ℓ' : LineLetter N) {kt' : ℕ} (t : Fin kt' → Fin d)
    (refs : TagRefs) (l : J₀) :
    swapGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) ℓ ℓ' t refs l [C1, C1, C1, C1] [C1, C1, C1, C1] = 1 := by
  have hK : ∀ m l, (KBc).lineIdx m l = (0, 0) := hlix
  simp [swapGate, rdDiag_qline_crd, hK, lineIdxAt]

include hinj in
/-- At a line swap the configured family is the family. -/
theorem cfgFamily_swap_cut (z : List (Fin d)) (ℓ ℓ' : LineLetter N) (r : TagRefs) :
    cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z) (Fam z)
      (AT (.swap ℓ ℓ') r) = Fam z (AT (.swap ℓ ℓ') r) := by
  have hin : inProj roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z)
      (AT (.swap ℓ ℓ') r) = 1 := by
    simp only [inProj, Fin.addCases_left, hinj]
    rfl
  have hout : outProj ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt z) (ptAt PG (someL σ') Pgt z)
      (AT (.swap ℓ ℓ') r) = 1 := by
    simp only [outProj, Fin.addCases_left, hinj]
    rfl
  exact projFamily_of_one PG (someL σ') _ _ (Fam z) _ hout hin

include hgrL in
/-- **The sector-blind matrix part of a line swap at the cut is its gate and the sign of its crossings times the
signed matrix part** (the hypothesis `hblk` of `qM₀TableK_swap` with `U` the matrix part times the sign of the
crossings), the lines on the index pair `(0, 0)`. -/
theorem swap_hblk_cut (hlix : ∀ m l, lineIdx m l = (0, 0)) (ℓ ℓ' : LineLetter N) (refs : TagRefs)
    (t : Fin kt → Fin d) (p : Path J₀ (WSI ℓ ℓ')) (o : WordIdx (QCQ).dim₀ (WSO ℓ ℓ'))
    (i : WordIdx (QCQ).dim₀ (WSI ℓ ℓ')) :
    blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i =
      κ (swapGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) ℓ ℓ' t refs (p 0) (STRb _ o) (STRb _ i) *
          swapSg par (STRb _ i)) *
        (κ (swapSg par (STRb _ i)) * blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i) := by
  have hg := swap_gate_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (lineR := lineR)
    (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU)
    (blockU := blockU) (lineIdx := lineIdx) (trX := trX) (hlix := hlix) (ℓ := ℓ) (ℓ' := ℓ') (t := t)
    (refs := refs) (l := p 0) (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL)
  rw [hQ.two_lines_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd hgrL ℓ' ℓ _
      (swap_output ρ ℓ ℓ') o,
    hQ.two_lines_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd hgrL ℓ ℓ' _
      (swap_input ρ ℓ ℓ') i, hg,
    one_mul, ← mul_assoc, ← map_mul, swapSg_mul_self, map_one, one_mul]

include hΨ hFc hinj in
/-- **Where the law holds the matrix part of a line swap at the unit grade is the sector-blind matrix part of its family
at the tags**, from the label to its steps by the two lines, when the bit matrices and the twists at the tags are those
at the empty tag list. -/
theorem qSwapBlk_blind (ℓ ℓ' : LineLetter N) (refs : TagRefs) (h : AT (.swap ℓ ℓ') refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WSI ℓ ℓ')) (q : Path J₀ (WSO ℓ ℓ'))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.swap ℓ ℓ') refs) p = some q)
    (hBt : Btc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) =
      Btz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) =
      τz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _))) :
    qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (lineR ℓ' (lineR ℓ (p 0))) =
      blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) := by
  have hend : p (Fin.last _) = lineR ℓ' (lineR ℓ (p 0)) :=
    (last_eq_endOfP ρ roleOf tagTr lineR hinj (.swap ℓ ℓ') rfl _ refs p q hlaw).trans
      (endOfP_swap ρ tagTr lineR ℓ ℓ' _ _)
  have hF : liveFam (fullCoords PG (someL σ')) LKG
      (kronFam PG (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf PG (someL σ') (ptAt PG (someL σ') Pt []) (ptAt PG (someL σ') Pgt []) (Fam [])))
        (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _)) =
      (LFt t) (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) := by
    ext j i
    unfold liveFam kronFam
    dsimp only
    rw [hΨ t _ h, cfgFamily_swap_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (roleOf := roleOf) (Pt := Pt) (Pgt := Pgt)
        (Fam := Fam) (hinj := hinj) (z := []) (ℓ := ℓ) (ℓ' := ℓ') (r := refs₀),
      cfgFamily_swap_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (roleOf := roleOf) (Pt := Pt) (Pgt := Pgt)
        (Fam := Fam) (hinj := hinj) (z := List.ofFn t) (ℓ := ℓ) (ℓ' := ℓ') (r := refs),
      hFc [] (List.ofFn t) (ρ.coupon (.swap ℓ ℓ')) refs₀ refs]
  rw [← hend]
  unfold qBlindBl blindM
  rw [hF, hBt, hτ]

include hΨ hFc hinj hgrL in
/-- **The letter of a line swap at the cut is read off from its signed sector-blind matrix part** where the gate does
not vanish (the hypothesis `hread` of `qM₀TableK_swap`, with `Mg h _` the keyed letter of the union of the signed
matrix parts at the grade `h`, `cs := qKeyCS crd KBc` and `U` the matrix part times the sign of the crossings), when
the union of the matrix parts at the unit grade is the matrix part from the label to its steps by the lines
(`hsw1`), the lines sit on the index pair `(0, 0)`, the law holds and the bit matrices and twists at the tags are those
at the empty tag list. -/
theorem swap_hread_cut (hlix : ∀ m l, lineIdx m l = (0, 0)) (ℓ ℓ' : LineLetter N)
    (hsw1 : ∀ l, swapU ℓ ℓ' l 1 =
      qBlindBl ρ roleOf PG σ' Pt Pgt Fam LKG Btz τz [] (AT (.swap ℓ ℓ') refs₀) l (lineR ℓ' (lineR ℓ l)))
    (refs : TagRefs) (h : AT (.swap ℓ ℓ') refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ (WSI ℓ ℓ')) (q : Path J₀ (WSO ℓ ℓ'))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT (.swap ℓ ℓ') refs) p = some q)
    (hBt : Btc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) =
      Btz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) =
      τz [] (AT (.swap ℓ ℓ') refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (SwapCond crd 1 (qKeyCS crd KBc ℓ (p 0)).1 (qKeyCS crd KBc ℓ (p 0)).2
        (qKeyCS crd KBc ℓ' (lineR ℓ (p 0))).2) (swapPos crd)
      (fun _ => keyLetters κ (swapPos crd) 0 (fun o i => κ (swapSg par (STRf _ i)) * (KBc).swap ℓ ℓ' (p 0) 1 o i)
        (fun o => STRf _ o) (fun i => STRf _ i) 0)
      (fun o i => if swapGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) ℓ ℓ' t refs (p 0) (STRb _ o) (STRb _ i) *
          swapSg par (STRb _ i) = 0 then 0
        else κ (swapSg par (STRb _ i)) * blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRb _ o) (fun i => STRb _ i) := by
  have hB := qSwapBlk_blind (hQ := hQ) (ρ := ρ) (σ' := σ') (roleOf := roleOf) (Pt := Pt) (Pgt := Pgt) (Fam := Fam)
    (hΨ := hΨ) (hFc := hFc) (hinj := hinj) (lineR := lineR) (tagTr := tagTr) (Btz := Btz) (τz := τz) (Btc := Btc)
    (sec := sec) (hub := hub) (ℓ := ℓ) (ℓ' := ℓ') (refs := refs) (h := h) (t := t) (p := p) (q := q) (hlaw := hlaw)
    (hBt := hBt) (hτ := hτ)
  have hso := fun o => hQ.two_lines_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet
    crd hgrL ℓ' ℓ _ (swap_output ρ ℓ ℓ') o
  have hsi := fun i => hQ.two_lines_strands_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet
    crd hgrL ℓ ℓ' _ (swap_input ρ ℓ ℓ') i
  have hg := swap_gate_cut (hQ := hQ) (ρ := ρ) (σ' := σ') (g₀ := g₀) (m₀ := m₀) (rest := rest) (hσ := hσ)
    (hlA2 := hlA2) (hlX2 := hlX2) (gr := gr) (hrest := hrest) (hrest_tog := hrest_tog) (hline := hline)
    (hgrA := hgrA) (hgrX := hgrX) (hdet := hdet) (Pt := Pt) (crd := crd) (roleOf := roleOf) (lineR := lineR)
    (Pgt := Pgt) (Fam := Fam) (tagTr := tagTr) (Btz := Btz) (τz := τz) (κ := κ) (swapU := swapU)
    (blockU := blockU) (lineIdx := lineIdx) (trX := trX) (hlix := hlix) (ℓ := ℓ) (ℓ' := ℓ') (t := t)
    (refs := refs) (l := p 0) (kyE := kyE) (kyX := kyX) (kyEv := kyEv) (kyO := kyO) (kyL := kyL)
  have hsg : ∀ xs : List (Fin sd), swapSg (K := Lp.K) par xs ≠ 0 := fun xs h0 => by
    have e := swapSg_mul_self (K := Lp.K) par xs
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  have e1 : (fun o i => if swapGate ρ lineR crd (qKeyFrRL tagTr trX κ crd KBc STRf) ℓ ℓ' t refs (p 0) (STRb _ o)
      (STRb _ i) * swapSg par (STRb _ i) = 0 then 0
      else κ (swapSg par (STRb _ i)) * blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i) =
      fun o i => κ (swapSg par (STRb _ i)) *
        blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i := by
    funext o i
    rw [hso o, hsi i, hg, one_mul]
    exact ite_eq_right_of_eq_false _ _ (eq_false (hsg _))
  have hBU : (fun o i => κ (swapSg par (STRf _ i)) * (KBc).swap ℓ ℓ' (p 0) 1 o i) =
      fun o i => κ (swapSg par (STRb _ i)) *
        blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i := by
    funext o i
    show κ (swapSg par (STRb _ i)) * swapU ℓ ℓ' (p 0) 1 o i = _
    rw [hsw1, hB]
  have e2 : (fun _ : Fin 1 => keyLetters κ (swapPos crd) 0
      (fun o i => κ (swapSg par (STRf _ i)) * (KBc).swap ℓ ℓ' (p 0) 1 o i) (fun o => STRf _ o) (fun i => STRf _ i) 0) =
      keyLetters κ (swapPos crd) 0
        (fun o i => κ (swapSg par (STRb _ i)) *
          blindM (LFt t) Btc TWc (AT (.swap ℓ ℓ') refs) (p 0) (p (Fin.last _)) o i)
        (fun o => STRb _ o) (fun i => STRb _ i) := by
    funext j
    rw [Subsingleton.elim j 0]
    exact congrArg (fun B => keyLetters κ (swapPos crd) 0 B (fun o => STRb _ o) (fun i => STRb _ i) 0) hBU
  rw [e1, e2]
  have hK : ∀ m l, (KBc).lineIdx m l = (0, 0) := hlix
  refine keyLetters_readOff κ (fun ys xs ys' xs' h₁ h₂ hp => swapPos_det crd _ _ _ _ ys xs ys' xs' h₁ h₂ hp)
    (fun o i _ => ?_) (keyedBy_one _ _ _ _ 0) (fun o i => ?_)
  · rw [hso o, hsi i]
    simp [SwapCond, crdAt, crdIdx_crd, hK]
  · obtain ⟨c, hc⟩ := blindM_mem_range κ hbb hcov _ _ _ o i
    exact ⟨swapSg par (STRb _ i) * c, by rw [map_mul, hc]⟩

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
