module

public import SymPlGH.Paper.Section14PlusWrapOwnIH

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r

/-- The child expression read through its actual path in a node of the original text. -/
theorem Record.bandChild_sub {i o a : ℕ} {E : ENode} {p : List Step}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some E) (hch : WrapChild E a p) :
    compressedSub (Record.xAt Cat K r i) p = some (Record.xAt Cat K r a) := by
  have ha := (Record.childAt Cat K r hw he hch).1
  obtain ⟨c, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  obtain ⟨x, hx, hp⟩ := hch.sub hc'
  rw [ite_eq_left ha] at hx
  simpa only [Record.xAt, hc, hx, Option.getD_some] using hp

/-- The common induction step for the child of a node. The right lift in the
induction hypothesis is read directly along the same path as the leaf offset. -/
theorem Record.BandLiftAt.child {i o a : ℕ} {E : ENode} {p : List Step}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some E) (hch : WrapChild E a p)
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → Record.BandLiftAt Cat K r leg cands T j u)
    {iT vbT : ℕ} {l : H} (hp : PosAtL 𝐎 1 𝐓 (Record.xAt Cat K r i) o iT vbT l) :
    a < i ∧ WrapNodeAt Cat K r a (Record.childOff Cat K r i p o) ∧
    BandPartsLift Cat r.program T (𝐅) (Record.partsAt' Cat leg cands K r a)
      (Record.bandRows Cat K r leg cands a (Record.childOff Cat K r i p o))
      (wireLift 𝐎 (Record.xAt Cat K r i) p l) := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he hch
  obtain ⟨i', hp'⟩ := hp.rot_subAt (Record.bandChild_sub Cat K r hw he hch)
  exact ⟨ha, hwa, ih a ha _ hwa i' _ _ hp'⟩

theorem bandLift_compL {n : ℕ} {S : CouponSignature n} (O : CExpr S → H) (c : CExpr S) (l : H) :
    wireLift O c [Step.compL] l = l := by
  cases c <;> simp only [wireLift]

theorem bandLift_compR {n : ℕ} {S : CouponSignature n} (O : CExpr S → H) (c : CExpr S) (l : H) :
    wireLift O c [Step.compR] l = l := by
  cases c <;> simp only [wireLift]

end SymPlGH.Paper.Section14Record
