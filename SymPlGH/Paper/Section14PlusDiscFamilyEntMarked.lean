module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntLayer
public import SymPlGH.Paper.Section14PlusDiscFamilyEntPI

/-! # A single typed image for the source and layer of the two sides -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {α : Type} {R : α → Fin RT.letters → Prop} {pI : ℕ → ℕ → α}
    {c₁ : List Item} {o : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐏" => Cat.ports ws c₁
local notation "𝐃" => dualPorts 𝐏
local notation "𝐥" => permLift (𝐨 (Cat.idPorts ws 𝐏)) l

private theorem entMarked_src_zero (h : EntBankLaws Cat T)
    {s : Option (ℕ × ℕ)} {sI : ℕ → α}
    (hs : ∀ N M, s = some (N,M) → N = Cat.trF ws 𝐃 M ∧ Cat.bank M ∧
      EntCurrMarks Cat ws T R sI 𝐃 M 0 𝐥) :
    ∀ N M, s = some (N,M) → Cat.bank N ∧ R (sI 0) (T.lo l (P.X.letterOf (N,false))) := by
  intro N M he
  obtain ⟨rfl, hM, hm⟩ := hs N M he
  have h0 := hm 0 (Nat.zero_le _)
  rw [List.drop_zero, entLift_all h.dual] at h0
  exact ⟨h.trF 𝐃 hM, h0⟩

/-- The marks at both sets of leaves use the same image, at their respective lifts. -/
theorem entMarks_both (h : EntBankLaws Cat T) (hq : ∀ q ∈ 𝐃, q.1 < Cat.n1 ws) (hne : 𝐃 ≠ [])
    (hd : ∀ y a, R y a → R y (RT.dual a)) {sR sL : Option (ℕ × ℕ)} {sIR sIL : ℕ → α}
    (hp : EntPortMarks Cat ws T R pI 𝐃 0 𝐥)
    (hr : ∀ N M, sR = some (N,M) → N = Cat.trF ws 𝐃 M ∧ Cat.bank M ∧
      EntCurrMarks Cat ws T R sIR 𝐃 M 0 𝐥)
    (hl : ∀ N M, sL = some (N,M) → N = Cat.trF ws 𝐃 M ∧ Cat.bank M ∧
      EntCurrMarks Cat ws T R sIL 𝐃 M 0 𝐥) :
    let oB := o + leafCount (CExpr.tensor (sidesSrcE Cat ws sR sL) (Cat.cupPorts ws 𝐃))
    let img := rotSidesImg Cat ws pI sIR sIL 𝐃 sR sL o oB
    𝐦 img (sidesSrcE Cat ws sR sL) o (permLift (𝐨 (Cat.cupPorts ws 𝐃)) l) ∧
    𝐦 img (layerE Cat ws 𝐃 sR sL) oB 𝐥 := by
  dsimp only
  constructor
  · rw [entOut_cupPorts h.dual, permLift, inv_one, one_mul]
    refine (entMarks_src h hd (entMarked_src_zero h hr) (entMarked_src_zero h hl)).congr ?_
    intro x _ hx
    rw [rotSidesImg, ite_eq_left (by rw [lc_tensor]; omega)]
  · refine (entMarks_layer h hq hne hd hp hr hl).congr ?_
    intro x hx _
    rw [rotSidesImg, ite_eq_right (Nat.not_lt.mpr hx)]


end SymPlGH.Paper.Section14Record
