module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutReaders
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameBridge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronRange
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The readers of `A` absorb the projectors of their tags at every reference

See Lemma 17.27.

On a word of one letter a label path is its two outer labels, so the Kronecker embedding at the outer labels of a path
spans exactly the tuples fitting it (`kronAt_mul_conjTranspose_one`) and the fibre block of an atom on one-letter words
at a path is its family in Kronecker coordinates at the outer labels (`fibreBlkΨ_one`). A reader reads only the entry
of its first reference, so when the fibre blocks of the readers at the reader references absorb the projectors of the
tags (`ReaderAbsorbs`), every reader of `A` absorbs the projector of the tag of its configuration in Kronecker
coordinates, on both sides (`CutGaugeQ.readerAbs_cfg`: the hypotheses `hRdO`, `hRdI` of `readSecs_of_absorb`).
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

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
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


section One

variable {L : Type} {F : Alphabet L} {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
  {line₁ neutral₁ evenSort₁ : L → Prop} {reader₁ : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₁ line₁ neutral₁ evenSort₁ reader₁) {n : ℕ} (σ : Fin n → L)

/-- **On a word of one letter the Kronecker embedding at the outer labels of a path spans the tuples fitting it.** -/
theorem kronAt_mul_conjTranspose_one {w : List (Fin n)} {x : Fin n} (hw : w = [x]) (q : Path J₁ w) :
    kronAt Φ σ w (q 0) (q (Fin.last _)) * (kronAt Φ σ w (q 0) (q (Fin.last _)))ᴴ = fitDiag Φ σ w q := by
  classical
  subst hw
  rw [kronAt_mul_conjTranspose, fitDiag]
  congr 1
  funext s
  by_cases h : LabelsFit Φ σ [x] q s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨q, rfl, rfl, h⟩)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false]
    refine eq_false fun ⟨p', h0, hl, hf⟩ => h ?_
    have e : p' = q := by
      funext k
      fin_cases k
      · exact h0
      · exact hl
    exact e ▸ hf

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₁), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **The fibre block of an atom on words of one letter at a path is its family in Kronecker coordinates** at the outer
labels of the path. -/
theorem fibreBlkΨ_one (k : A) {x : Fin n} (hi : inp k = [x]) (ho : out k = [x]) (p : Path J₁ (inp k))
    (q : Path J₁ (out k)) (h0 : q 0 = p 0) (hl : q (Fin.last _) = p (Fin.last _)) :
    fibreBlkΨ Φ σ Ψ k p q = kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
      (kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ := by
  rw [fibreBlkΨ_eq_fitDiag, ← kronAt_mul_conjTranspose_one Φ σ ho q, ← kronAt_mul_conjTranspose_one Φ σ hi p, h0, hl]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (kronAt Φ σ (out k) (p 0) (p (Fin.last _)))ᴴ, kronAt_gram, Matrix.one_mul,
    ← Matrix.mul_assoc (kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ, kronAt_gram, Matrix.one_mul]

end One

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

open scoped Notation.PG Notation.K₀_CQ

variable (ρ σ')

variable {D : ℕ} [NeZero D] {Gl : Type} [CommGroup Gl] [MulAction Gl J₀] (tagTr : Fin D → Gl) (tg : Fin D → G')
  (Pt : ∀ x : Fin T.letters, Fin D → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)

open scoped Notation.SA

variable (hPtA : ∀ v (p : J₀ × J₀) (c : R.Idx (.letter LA) p.1 p.2),
    InSupp (Pt (ρ.letter .even) v) (totEquiv PG (someL σ') (ρ.letter .even) ⟨p, c⟩) → famA p.1 p.2 c = tg v)
  (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels PG (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels PG (someL σ') x s).1)


variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) (lineR : LineLetter N → Equiv.Perm J₀)
  (hL : LineDims ρ lineR PG (someL σ'))
  (Fam : List (Fin D) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((PG).Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((PG).Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (rootSec blkSec readSec : Config D → J₀ → J₀ → Fin 2)

open scoped Notation.KF Notation.WOR_WIR_etc

/-- The path of a one-letter word between two labels. -/
def path₁ (w : List (Fin T.letters)) (b c : J₀) : Path J₀ w := fun k => if (k : ℕ) = 0 then b else c

/-- The last label of the path on a one-letter word is the end label `c`. -/
theorem path₁_last {w : List (Fin T.letters)} {x : Fin T.letters} (hw : w = [x]) (b c : J₀) :
    path₁ w b c (Fin.last _) = c := by
  subst hw
  rfl

/-- **The readers of `A` absorb the projector of the tag of their configuration** in Kronecker coordinates, on both
sides, at every reference, when the fibre blocks of the readers at the reader references absorb the projectors of the
tags (`hRA`) and a reader reads only the entry of its first reference (`hFr`). -/
theorem readerAbs_cfg
    (hRA : ∀ z : List (Fin D), ReaderAbsorbs (ptAt PG (someL σ') Pt z) (fibreBlkΨ PG (someL σ') (Fam z)))
    (hFr : ∀ (z : List (Fin D)) (refs : TagRefs), Fam z (AR refs) = Fam z (AR (readerRefs refs.1.2)))
    (z : List (Fin D)) (refs : TagRefs) (b c : J₀) :
    posOp WOR (PosFam.single 0 fun x => Pt x (refConfig (z, z) refs).1) * (KF z) (AR refs) b c =
        (KF z) (AR refs) b c ∧
      (KF z) (AR refs) b c * posOp WIR (PosFam.single 0 fun x => Pt x (refConfig (z, z) refs).1) =
        (KF z) (AR refs) b c := by
  have hτ : (fun x => Pt x (refConfig (z, z) refs).1) = projAt (ptAt PG (someL σ') Pt z) refs.1.2 := by
    funext x
    simp [projAt, ptAt, refConfig, refTag]
  have hi := withReaders_input_reader T.signature (ρ.letter .even)
  have ho := withReaders_output_reader T.signature (ρ.letter .even)
  have hK : (KF z) (AR refs) b c = fibreBlkΨ PG (someL σ') (Fam z)
      (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs refs.1.2) (path₁ _ b c) (path₁ _ b c) := by
    rw [fibreBlkΨ_one PG (someL σ') (Fam z) _ hi ho _ _ rfl (by rw [path₁_last ho, path₁_last hi])]
    rw [path₁_last hi]
    unfold kronFam
    rw [cfgFamily_reader, hFr]
    rfl
  rw [hτ, hK]
  exact hRA z (ρ.letter .even) refs.1.2 (path₁ _ b c) (path₁ _ b c)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
