module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntInclLeaf

/-! # Typed entries at the original addresses of the two adjoints -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {sp : RotSide P} {M oD i v : ℕ} {ρ l : H} {c : CExpr P.R.signature}
    {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    {c₁ c₂ : List Item} {dJ FJ : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐛" => rotPorts Cat ws c₁
local notation "𝐧" => (𝐛).length
local notation "𝐌" => 𝐅 (rotMidDisc Cat ws oR oL ss 𝐛 dJ)
local notation "𝐮" => inclPre oR ++ inclPre oL ++ seamInnerSteps ss 𝐧
local notation "𝐀" f:arg => 𝐅 (adjL Cat oR oL (adjR Cat oR oL f))
local notation "𝐃" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)

private theorem entAdjBase (q : List Step) :
    compressedBase 𝐃 (rotBottomPath oR oL ss 𝐧 ++ q) oD =
      compressedBase (𝐀 dJ) q (compressedBase 𝐌 𝐮 oD) := by
  have hsub : compressedSub 𝐌 𝐮 = some (𝐀 dJ) :=
    compressedSub_flatten (FamDiscAt.sub (rotSync_bottom Cat ws oR oL ss c₁ dJ).fam)
  rw [← compressedBase_append_at q hsub]
  simp only [rotBottomPath, List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- The right adjoint has the original address even if the child has changed.
The identity on the left target has trivial permutation. -/
theorem entAdjReadR (h : EntBankLaws Cat T) (hM : Cat.bank M) (ho : oR = some sp)
    (hf : RotAdjForm Cat ws sp) (hs : sp.adj.tgt = [(M,true)])
    (ha : ∀ u ∈ oL, Cat.bank (sideCur u) ∧ u.adj.tgt = [(sideCur u,true)])
    (hne : 𝐛 ≠ []) (hp : PosAtL 𝐨 ρ c (𝐀 FJ) (compressedBase 𝐌 𝐮 oD) i v l) :
    𝐄 (readTarget 𝐃 oD (rotSideSIR oR oL ss 𝐧 𝐧)) (T.lo l (P.X.letterOf (M,true))) := by
  have hn : 𝐧 ≠ 0 := fun hn => hne (List.length_eq_zero_iff.mp hn)
  have hnil : 𝐨 (𝐈 []) = 1 := rotOut_empty T P.X Cat ws
  have hout : 𝐨 (𝐈 (sideTgt oL)) = 1 := by
    cases oL with
    | none => exact hnil
    | some u =>
      rw [sideTgt, (ha u rfl).2]
      exact entOut_bank ws h (ha u rfl).1
  subst oR
  simp only [rotSideSIR, hn, ite_false, Nat.lt_irrefl, readTarget, List.append_assoc, entAdjBase]
  cases oL with
  | none =>
    simp only [inclPre, List.nil_append, adjL, adjR, Disc.term, Body.term, flatten, compressedBase] at hp ⊢
    have hp' := hp.compL.tens_l
    rw [hout, permLift, inv_one, one_mul] at hp'
    exact entAdjLeaf h hM hf hs hp'
  | some u =>
    simp only [inclPre, List.cons_append, List.nil_append, adjL, adjR, Disc.term, Body.term, flatten,
      compressedBase] at hp ⊢
    have hp' := hp.compR.tens_l.compL.tens_l
    rw [hout, hnil, permLift, permLift, inv_one, one_mul, one_mul] at hp'
    exact entAdjLeaf h hM hf hs hp'

/-- The left adjoint is read directly beside the colour identities. -/
theorem entAdjReadL (h : EntBankLaws Cat T) (hM : Cat.bank M) (ho : oL = some sp)
    (hf : RotAdjForm Cat ws sp) (hs : sp.adj.tgt = [(M,true)])
    (hne : 𝐛 ≠ []) (hp : PosAtL 𝐨 ρ c (𝐀 FJ) (compressedBase 𝐌 𝐮 oD) i v l) :
    𝐄 (readTarget 𝐃 oD (rotSideSIL oR oL ss 𝐧 𝐧)) (T.lo l (P.X.letterOf (M,true))) := by
  have hn : 𝐧 ≠ 0 := fun hn => hne (List.length_eq_zero_iff.mp hn)
  subst oL
  simp only [rotSideSIL, hn, ite_false, Nat.lt_irrefl, readTarget, entAdjBase]
  simp only [adjL, Disc.term, Body.term, flatten, compressedBase] at hp ⊢
  exact entAdjLeaf h hM hf hs hp.compL.tens_r


end SymPlGH.Paper.Section14Record
