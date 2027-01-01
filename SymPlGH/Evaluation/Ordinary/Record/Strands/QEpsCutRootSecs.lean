module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutReaders
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutRoot
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsGaugeLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The leg of `A` of the root at the cut

See Lemma 17.27.

Every coordinate of `A` is live, and the sector of the matrix part of a live coordinate of `A` is the sector of its tag
at its labels (`CutGaugeQ.qSecA_sp`); the sector of the typed `X` vanishes on `A` (`qSecQ_eq_zero`). So when the port
law of the root holds at the summed sectors `qSecQ + qSecA` on the live coordinates, the output `A` of every nonzero
entry of the family at the root has a tag of sector zero at its labels (`CutGaugeQ.aSec_zero_of_root_law`), the premise
`RootSecs` with `rootSec := 0` (`CutGaugeQ.rootSecs_of_law`).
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

variable (hσ : Function.Injective σ') (rS : Fin T.letters → Bool)

open Classical in
/-- **The output `A` of a nonzero entry of a matrix satisfying the port law of the root** at the summed sectors on the
live coordinates has a tag of sector zero at its labels. -/
theorem aSec_zero_of_root_law (hrSA : rS (ρ.letter .even) = true) {wo wi : List (Fin T.letters)}
    (hwo : wo = [ρ.letter .even]) (hwi : wi = [])
    (X : Matrix (WordIdx (pdim PG (someL σ')) wo) (WordIdx (pdim PG (someL σ')) wi) ℂ)
    (hK : KHolds (CQ) (fun x t => hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t + hQ.qSecA ρ σ' hlA2 hlX2 hσ x t) rS
      (fun j i => X (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) wo j) (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) wi i))
      (.out false true 0 0 0))
    (o : WordIdx (pdim PG (someL σ')) wo) (i : WordIdx (pdim PG (someL σ')) wi) (hne : X o i ≠ 0) :
    WordIn₀ (hQ.ASec ρ σ' (fun _ => 0)) wo o := by
  subst hwo hwi
  obtain ⟨t, u⟩ := o
  refine ⟨?_, trivial⟩
  intro h p c hu₀
  have hu : t = totEquiv PG (someL σ') (ρ.letter .even) ⟨p, c⟩ := hu₀
  have hlive : hQ.LiveKG ρ σ' (ρ.letter .even) t := by
    rw [hu, liveKG_tot]
    exact liveY_of_not_X hσ (ρ.letter .even)
      (fun h => by obtain ⟨b, hb⟩ := h; exact letter_odd_ne_even ρ b hb.symm) _ _ _
  set t' := (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter .even)).symm ⟨t, hlive⟩
  have ht' : liveEmb K₀ (hQ.LiveKG ρ σ') _ t' = t := by simp [t', liveEmb]
  have hval : (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter .even) t').1 = totEquiv PG (someL σ') _ ⟨p, c⟩ := by
    rw [← hu]
    exact ht'
  have hbb : bitBlk (CQ).sp
      (fun j i => X (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) [ρ.letter .even] j)
        (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) [] i)) (((CQ).sp _ t').1, ()) () ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h0 (((CQ).sp _ t').2, ())) ()
    apply hne
    have e2 : (splitW (CQ).sp [ρ.letter .even]).symm ((((CQ).sp _ t').1, ()), (((CQ).sp _ t').2, ())) = (t', ()) := by
      apply (splitW (CQ).sp [ρ.letter .even]).injective
      rw [Equiv.apply_symm_apply, splitW_cons]
    simp only [bitBlk, e2] at e
    rw [← ht']
    exact e
  have hz := sec_zero_of_root_law (CQ) _ rS (ρ.letter .even) hrSA _ hK _ () hbb
  simp only [hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ _ _ (fun ⟨b, hb⟩ => letter_odd_ne_even ρ b hb.symm), zero_add] at hz
  rw [← hQ.qSecA_sp hlA2 hlX2 hσ t' p c hval]
  exact hz

open Classical in
/-- **The premise on the root with the sector zero**, when the port law of the root holds at the summed sectors on the
live coordinates of its family. -/
theorem rootSecs_of_law (hrSA : rS (ρ.letter .even) = true)
    (hXT : ∀ (z : List (Fin D)) (refs : TagRefs) (b c : J₀),
      KHolds (CQ) (fun x t => hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t + hQ.qSecA ρ σ' hlA2 hlX2 hσ x t) rS
        (fun j i => (KF z) (Fin.castAdd T.letters (ρ.coupon .root), refs) b c
          (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) _ j) (embW (liveEmb K₀ (hQ.LiveKG ρ σ')) _ i))
        (.out false true 0 0 0)) :
    hQ.RootSecs ρ σ' Pt roleOf Fam (fun _ _ _ => 0) := fun z refs b c o i hne =>
  hQ.aSec_zero_of_root_law ρ σ' hlA2 hlX2 hσ rS hrSA (root_output ρ) (root_input ρ) _ (hXT z refs b c) o i hne

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
