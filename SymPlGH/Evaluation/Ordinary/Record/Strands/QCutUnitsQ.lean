module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutReadQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QReaderBlind
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardGradeMaps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the root and of the counit read off at the cut, type Q

See Lemma 17.27.

A nonzero entry of an operator on a word of one letter vanishing after the diagonal grade operators of the grades other
than the unit has its coordinate at the unit grade (`wordIn_unit_of_posOp`), and a matrix part of a live coordinate at
a grade has that grade (`gr₀_grade`). So at the cut the nonzero entries of the sector-blind matrix part of the root
have their output at the unit grade when the family of the root vanishes before the grade readers of the other grades
(`root_pat_cut`), and those of the counit read the unit transition at the tag of its input and have their input at the
unit grade when the configured blocks keep their grade laws and the grade projectors of the tags have the grades of
the tags (`counit_pat_cut`). With the entries images of field elements (`blindM_mem_range`) and the blocks of one
letter keyed, the letters of the root and of the counit are read off from the sector-blind matrix parts of the family
at the tags (`root_hread_cut`, `counit_hread_cut`: the hypotheses `hread` of `qM₀TableK_root` and
`qM₀TableK_counit`).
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

section UnitGrade

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [One G] (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)

/-- Every tuple lies in the full sets. -/
theorem wordIn_true : ∀ (w : List (Fin n)) (o : WordIdx (pdim Φ σ) w),
    WordIn (fun (_ : ℕ) (x : Fin n) (_ : Fin (pdim Φ σ x)) => True) w o
  | [], _ => trivial
  | _ :: w, (_, o) => ⟨trivial, wordIn_true w o⟩

/-- **The coordinate of a nonzero entry of an operator on a word of one letter has the unit grade** when the diagonal
grade operators `Q` are one at the grade of every coordinate (`hQt`) and the operator vanishes after the grade
operators of the grades other than the unit (`hY`). -/
theorem wordIn_unit_of_posOp {w : List (Fin n)} {x : Fin n} (hw : w = [x]) {β : Type} [Fintype β]
    (Bk : Matrix (WordIdx (pdim Φ σ) w) β ℂ) (Q : G → ∀ y : Fin n, Matrix (Fin (pdim Φ σ y)) (Fin (pdim Φ σ y)) ℂ)
    (hQd : ∀ h y s s', s ≠ s' → Q h y s s' = 0) (hQt : ∀ t, Q (grT Φ σ gr x t) x t t = 1)
    (hY : ∀ h, h ≠ 1 → posOp w (PosFam.single 0 (Q h)) * Bk = 0) (o : WordIdx (pdim Φ σ) w) (i : β)
    (hne : Bk o i ≠ 0) : WordIn (fun (_ : ℕ) (y : Fin n) (s : Fin (pdim Φ σ y)) => grT Φ σ gr y s = 1) w o := by
  subst hw
  obtain ⟨t, ⟨⟩⟩ := o
  refine ⟨?_, trivial⟩
  by_contra h1
  apply hne
  have e := congrFun (congrFun (hY _ h1) ((t, ()) : WordIdx (pdim Φ σ) [x])) i
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single ((t, ()) : WordIdx (pdim Φ σ) [x])] at e
  · rw [posOp_cons_apply, posOp_nil_apply] at e
    have hq : PosFam.single 0 (Q (grT Φ σ gr x t)) 0 x t t = 1 := hQt t
    rw [hq, one_mul, one_mul] at e
    exact e
  · rintro ⟨t', ⟨⟩⟩ _ ht'
    have hne' : t ≠ t' := fun h => ht' (by rw [h])
    rw [posOp_cons_apply]
    have hq : PosFam.single 0 (Q (grT Φ σ gr x t)) 0 x t t' = 0 := hQd _ x t t' hne'
    rw [hq, zero_mul, zero_mul]
  · simp

end UnitGrade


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

open scoped Notation.KBc Notation.CFG Notation.AT Notation.QTX Notation.S1

set_option hygiene false in
local notation "S0" => hQ.str_nil ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet crd

set_option hygiene false in
local notation "LSG" g:max => LiveSet (fullCoords PG (someL σ')) LKG
  (fun (_ : ℕ) (y : Fin T.letters) (s : Fin (pdim PG (someL σ') y)) => grT PG (someL σ') gr y s = g)

set_option hygiene false in
local notation "LST" => LiveSet (fullCoords PG (someL σ')) LKG
  (fun (_ : ℕ) (y : Fin T.letters) (_ : Fin (pdim PG (someL σ') y)) => True)

/-- **A matrix part of a live coordinate at a grade has that grade.** -/
theorem gr₀_grade (g : Gq) (m : ℕ) (x : Fin T.letters) (i : Fin ((QCQ).dim₀ x))
    (hi : LiftSet₀ (QCQ).sp (LSG g) m x i) : (QTX).gr₀ x i = g := by
  obtain ⟨b, hb⟩ := hi
  have e := (QTX).hgr _ (((QCQ).sp _).symm (i, b))
  have e' : (QTX).gr₀ _ i = (QTX).gr₀ _ (((QCQ).sp _) (((QCQ).sp _).symm (i, b))).1 :=
    congrArg (fun m => (QTX).gr₀ _ m) (congrArg Prod.fst (Equiv.apply_symm_apply ((QCQ).sp _) (i, b))).symm
  exact e'.trans (e.symm.trans hb)

set_option hygiene false in
local notation "GG1" => hQ.gr₀_grade ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet 1 0

variable (GK : Gq → ∀ x : Fin T.letters, Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)
  (GB : Gq → ∀ x : Fin T.letters, ∀ a b : J₀,
    Matrix ((PG).Idx (.letter (someL σ' x)) a b) ((PG).Idx (.letter (someL σ' x)) a b) ℂ)
  (hGK : ∀ h x s s', s ≠ s' → GK h x s s' = 0)
  (hGKt : ∀ t, GK (grT PG (someL σ') gr (ρ.letter .even) t) (ρ.letter .even) t t = 1)
  (hGKB : ∀ h a b, (letterCol PG (someL σ') (ρ.letter .even) a b)ᴴ * GK h (ρ.letter .even) *
    letterCol PG (someL σ') (ρ.letter .even) a b = GB h (ρ.letter .even) a b)
  (hroot : ∀ h : Gq, h ≠ 1 → ∀ a c : J₀,
    shapeAt PG (someL σ') (GB h) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))) 0 a c *
      Fam [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) a c = 0)
  (hGL : GuardLaws ρ roleOf tagTr lineR Pt Pgt Fam)
  (hgrPg : ∀ v s, InSupp (Pgt (ρ.letter .even) v) s → grT PG (someL σ') gr (ρ.letter .even) s = tagTr v)

include hΨ hFc hinj hGK hGKt hGKB hroot in
/-- **The strand lists of a nonzero entry of the root at the cut satisfy the condition of the root**: its output sits
at the unit grade, when the family of the root vanishes before the grade readers of the grades other than the unit
(`hroot`), the grade operators being diagonal, one at the grade of every coordinate of `A`, with the grade readers as
their blocks on `A`. -/
theorem root_pat_cut (refs : TagRefs) (h : AT .root refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (o : WordIdx (QCQ).dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (hne : blindM (LFt t) Btc TWc (AT .root refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    rootCond crd (STRf _ o) (STRf _ i) := by
  have hr : (isGuardedRole (roleOf (ρ.coupon .root)) || isPlain (roleOf (ρ.coupon .root))) = false := by
    rw [hinj]; rfl
  have hs : ∀ j i₀, (LFt t) (AT .root refs) (p 0) (p (Fin.last _)) j i₀ ≠ 0 →
      WordIn₀ (LSG 1) _ j ∧ WordIn₀ LST _ i₀ := by
    intro j i₀ hj
    have e : (LFt t) (AT .root refs) (p 0) (p (Fin.last _)) j i₀ =
        (kronAt PG (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))
            (p 0) (p (Fin.last _)) * Fam (List.ofFn t) (AT .root refs) (p 0) (p (Fin.last _)) *
          (kronAt PG (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))
            (p 0) (p (Fin.last _)))ᴴ)
          (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ j)
          (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i₀) := by
      unfold liveFam kronFam
      dsimp only
      rw [hΨ t _ h, cfgFamily_unguarded ρ roleOf PG (someL σ') _ _ _ _ hr refs]
    rw [e] at hj
    refine ⟨(wordIn₀_liveSet_iff _ _ _ _ j).2 ((wordIn₀_iff_wordIn _ _ _).2 ?_),
      (wordIn₀_liveSet_iff _ _ _ _ i₀).2 ((wordIn₀_iff_wordIn _ _ _).2 (wordIn_true _ _))⟩
    refine wordIn_unit_of_posOp gr (root_output ρ) _ GK hGK hGKt (fun g hg => ?_) _ _ hj
    refine root_shape_zero (root_output ρ) _ _ (GK g) (hGK g) (GB g) (hGKB g) _ ?_
    rw [hFc (List.ofFn t) [] (ρ.coupon .root) refs refs₀]
    exact hroot g hg _ _
  obtain ⟨ho, -⟩ := blindM_ports (LFt t) Btc TWc (AT .root refs) (p 0) (p (Fin.last _)) _ _ hs o i hne
  obtain ⟨a, ha, hstr⟩ := S1 _ _ (root_output ρ) o ho
  rw [GG1 _ a ha, ofFn_of_eq_two (sOf_even ρ)] at hstr
  refine ⟨?_, S0 _ (root_input ρ) i⟩
  dsimp only
  rw [hstr]
  simp [crdAt, crdIdx_crd]

include hΨ hFc hinj hGL hgrPg in
/-- **The strand lists of a nonzero entry of the counit at the cut satisfy the guarded condition of the counit**:
the tag of its input reads the unit transition and its input sits at the unit grade, when the configured blocks keep
their grade laws (`hGL`) and the grade projectors of the tags have the grades of the tags (`hgrPg`), where the law
holds. -/
theorem counit_pat_cut (refs : TagRefs) (h : AT .counit refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .counit refs) p = some q)
    (o : WordIdx (QCQ).dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (i : WordIdx (QCQ).dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hne : blindM (LFt t) Btc TWc (AT .counit refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    tagTr (CFG t refs).1 = 1 ∧ CounitCond crd (STRf _ o) (STRf _ i) := by
  have hlive : ∀ j i₀, (LFt t) (AT .counit refs) (p 0) (p (Fin.last _)) j i₀ ≠ 0 →
      tagTr (CFG t refs).1 = 1 ∧
        WordIn (fun (_ : ℕ) (y : Fin T.letters) (s : Fin (pdim PG (someL σ') y)) => grT PG (someL σ') gr y s = 1)
          _ (embW (liveEmb (fullCoords PG (someL σ')) LKG) _ i₀) := by
    intro j i₀ hj
    rw [liveFam_guard ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG hΨ hFc hinj .counit rfl refs h t p q hlaw j i₀] at hj
    have hL : tagTr (CFG t refs).1 = 1 := hGL.law .counit (CFG t refs) (p 0) _ _ hj
    refine ⟨hL, ?_⟩
    obtain ⟨-, ⟨p', -, -, hpf⟩, -, hi⟩ := cfgFamily_ports ρ roleOf PG (someL σ') Pt Pgt Fam
      (cfgList (CFG t refs)) (AT .counit refs₀) (p 0) (endOf ρ tagTr lineR .counit (CFG t refs) (p 0)) _ _ hj
    refine wordIn_one (counit_input ρ) _ p' _ hpf hi _ fun s hs _ => ?_
    rw [counit_inPort ρ roleOf Pt Pgt hinj (CFG t refs)] at hs
    exact (hgrPg _ s hs).trans hL
  obtain ⟨b', b, hne'⟩ := blindM_ne_zero_entry (LFt t) Btc TWc hne
  have hL := (hlive _ _ hne').1
  have hs : ∀ j i₀, (LFt t) (AT .counit refs) (p 0) (p (Fin.last _)) j i₀ ≠ 0 →
      WordIn₀ LST _ j ∧ WordIn₀ (LSG 1) _ i₀ := fun j i₀ hj =>
    ⟨(wordIn₀_liveSet_iff _ _ _ _ j).2 ((wordIn₀_iff_wordIn _ _ _).2 (wordIn_true _ _)),
      (wordIn₀_liveSet_iff _ _ _ _ i₀).2 ((wordIn₀_iff_wordIn _ _ _).2 (hlive j i₀ hj).2)⟩
  obtain ⟨-, hi⟩ := blindM_ports (LFt t) Btc TWc (AT .counit refs) (p 0) (p (Fin.last _)) _ _ hs o i hne
  obtain ⟨a, ha, hstr⟩ := S1 _ _ (counit_input ρ) i hi
  rw [GG1 _ a ha, ofFn_of_eq_two (sOf_even ρ)] at hstr
  refine ⟨hL, S0 _ (counit_output ρ) o, ?_⟩
  dsimp only
  rw [hstr]
  simp [crdAt, crdIdx_crd]

include hΨ hFc hinj hGK hGKt hGKB hroot in
/-- **The letter of the root at the cut is read off from the sector-blind matrix part of the family at the tags** (the
hypothesis `hread` of `qM₀TableK_root`, whose plain letter `qKeyPlainML` at the root is the graded unit letter of this
letter), when the family of the root vanishes before the grade readers of the grades other than the unit, the bit
matrices and twists at the tags being those at the empty tag list. -/
theorem root_hread_cut (refs : TagRefs) (h : AT .root refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (hBt : Btc (AT .root refs) (p 0) (p (Fin.last _)) = Btz [] (AT .root refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT .root refs) (p 0) (p (Fin.last _)) = τz [] (AT .root refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (rootCond crd) (rootPos crd)
      (fun _ => keyLetters κ (rootPos crd) 0 (fun o i => (KBc).root (p 0) o i) (fun o => STRf _ o)
        (fun i => STRf _ i) 0)
      (fun o i => blindM (LFt t) Btc TWc (AT .root refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) :=
  hread_root ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ hFc hinj Btz τz κ crd STRf
    swapU blockU lineIdx refs h t p hBt hτ
    (fun o i hne => hQ.root_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd
      roleOf sec hub Pgt Fam hΨ hFc hinj Btc GK GB hGK hGKt hGKB hroot refs h t p o i hne)
    (fun o i => blindM_mem_range κ hbb hcov _ _ _ o i)

include hΨ hFc hinj hGL hgrPg in
/-- **The letter of the counit at the cut is read off from its sector-blind matrix part of the family at the tags**
(the hypothesis `hread` of `qM₀TableK_counit` with `frL := qKeyFrL κ crd par KBc STRf`), when the configured blocks
keep their grade laws and the grade projectors of the tags have the grades of the tags, the law holds and the bit
matrices and twists at the tags are those at the configuration of the tag. -/
theorem counit_hread_cut (refs : TagRefs) (h : AT .counit refs ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (AT .counit refs) p = some q)
    (hBt : Btc (AT .counit refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList ((CFG t refs).1, (CFG t refs).1, (CFG t refs).1)) (AT .counit refs₀) (p 0) (p (Fin.last _)))
    (hτ : TWc (AT .counit refs) (p 0) (p (Fin.last _)) =
      τz (cfgList ((CFG t refs).1, (CFG t refs).1, (CFG t refs).1)) (AT .counit refs₀) (p 0) (p (Fin.last _)))
    (hbb : BitBlocks (liveCoords (fullCoords PG (someL σ')) LKG) (LFt t) QCQ Btc TWc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ (fun ys xs => tagTr (CFG t refs).1 = 1 ∧ CounitCond crd ys xs) (counitPos crd)
      (fun _ => qKeyFrL κ crd par KBc STRf .counitU (CFG t refs).1 (CFG t refs).2.1 (CFG t refs).2.2 (p 0))
      (fun o i => blindM (LFt t) Btc TWc (AT .counit refs) (p 0) (p (Fin.last _)) o i)
      (fun o => STRf _ o) (fun i => STRf _ i) :=
  hread_counit ρ roleOf tagTr lineR PG σ' Pt Pgt Fam LKG (fun _ => Btc) (fun _ => TWc) hΨ hFc hinj Btz τz κ crd
    STRf swapU blockU lineIdx par refs h t p q hlaw hBt hτ
    (fun o i hne => hQ.counit_pat_cut ρ σ' g₀ m₀ rest hσ hlA2 hlX2 gr hrest hrest_tog hline hgrA hgrX hdet Pt crd
      roleOf sec hub lineR Pgt Fam tagTr hΨ hFc hinj Btc hGL hgrPg refs h t p q hlaw o i hne)
    (fun o i => blindM_mem_range κ hbb hcov _ _ _ o i)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
