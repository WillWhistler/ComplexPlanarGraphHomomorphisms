module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The legs of the readers of `A` at the cut

At a fixed fibre label the projectors are $P_g,L_i,R_j$, the product is the identity on the indicated corner and
zero elsewhere, and the readers absorb their projectors, at the blocks of type Q (Lemmas 17.26 and 17.27).

A reader of `A` absorbs the projector of its tag on both sides. So both coordinates of a nonzero entry of its family
lie in the support of the projector of the tag of its configuration, at the outer labels, and the sectors of its two
legs of `A` are the sector of that tag at the outer left label and its step (`CutGaugeQ.readSecs_of_absorb`, the
premise `ReadSecs` with `readSec τ b c := gaugeSgA b (tagSteps τ.1 • b) (tg τ.1)`).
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

include hPtA hshift in
/-- **The legs of a reader of `A` have the sector of the tag of its configuration** at the outer left label and its
step, when the reader absorbs the projector of that tag on both sides (`hRdO`, `hRdI`). -/
theorem readSecs_of_absorb
    (hRdO : ∀ (z : List (Fin D)) (refs : TagRefs) (b c : J₀),
      posOp WOR (PosFam.single 0 fun x => Pt x (refConfig (z, z) refs).1) * (KF z) (AR refs) b c =
        (KF z) (AR refs) b c)
    (hRdI : ∀ (z : List (Fin D)) (refs : TagRefs) (b c : J₀),
      (KF z) (AR refs) b c * posOp WIR (PosFam.single 0 fun x => Pt x (refConfig (z, z) refs).1) =
        (KF z) (AR refs) b c) :
    hQ.ReadSecs ρ σ' Pt roleOf Fam (fun τ b _ => (SA) τ.1 b) := by
  intro z refs b c o i hne
  obtain ⟨⟨q, hq0, -, hqf⟩, ⟨p, hp0, -, hpf⟩, -, -⟩ :=
    cfgFamily_ports ρ roleOf PG (someL σ') Pt Pt Fam z (AR refs) b c o i (by unfold kronFam at hne; exact hne)
  have hO : InSupp (posOp WOR (PosFam.single 0 fun x => Pt x (refConfig (z, z) refs).1)) o := by
    rw [← hRdO z refs b c, Matrix.mul_apply] at hne
    obtain ⟨o', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨o', Or.inl (left_ne_zero_of_mul h)⟩
  have hI : InSupp (posOp WIR (PosFam.single 0 fun x => Pt x (refConfig (z, z) refs).1)) i := by
    rw [← hRdI z refs b c, Matrix.mul_apply] at hne
    obtain ⟨i', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨i', Or.inr (right_ne_zero_of_mul h)⟩
  have conv := hQ.wordIn₀_ASec_of_portA ρ σ' tagTr tg Pt hPtA hshift
  refine ⟨conv _ (fun _ => (refConfig (z, z) refs).1) (fun _ => b) _ o (fun _ => rfl)
      (wordIn_one (withReaders_output_reader T.signature (ρ.letter .even)) _ q o hqf hO _ fun t ht hl => ?_),
    conv _ (fun _ => (refConfig (z, z) refs).1) (fun _ => b) _ i (fun _ => rfl)
      (wordIn_one (withReaders_input_reader T.signature (ρ.letter .even)) _ p i hpf hI _ fun t ht hl => ?_)⟩
  · exact fun _ => ⟨by simpa [PosFam.single] using ht, by rw [hl, lab_zero, hq0]⟩
  · exact fun _ => ⟨by simpa [PosFam.single] using ht, by rw [hl, lab_zero, hp0]⟩

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
