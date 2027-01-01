module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntInclLeaf

/-! The original address of an inclusion still reads its typed letter after interior cup insertions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {sp : RotSide P} {M oD i vb : ℕ} {ρ l : H} {c : CExpr P.R.signature}
    {π : Type} {isDisc : π → Bool} {splitAt : ℕ → π → Option (π × π)}
    {cutAt : ℕ → ℕ → π → Option (π × π)} {oR oL : Option (RotSide P)}
    {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item}
    {dJ Gf : Disc Letter (Section14Composite.Piece P)} {R' : Word}
    {E₀ E : List (List Step × List Letter × (List Step × ℕ × π))} {σ : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐃" => rotDisc' Cat ws oR oL ss c₁ c₂ dJ
local notation "𝐏" => Disc.pairing Gf [] (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) R'
  ⟨.pairing, Cat.capPorts ws (Section14Composite.leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁))),
    WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)) ++ Cat.pws ws (Cat.ports ws c₁), []⟩
local notation "𝐧" => (rotPorts Cat ws c₁).length

/-- The right inclusion reads the dual bank letter at the initial right-side image. -/
theorem entInclReadR (h : EntBankLaws Cat T) (hM : Cat.bank M) (ho : oR = some sp)
    (hf : RotInclForm Cat ws sp) (hs : sp.incl.src = [(M,true)])
    (ha : ∀ u ∈ oL, ∃ N, Cat.bank N ∧ u.incl.src = [(N,true)])
    (hinner : DiscInnerE 𝐊 isDisc splitAt cutAt 𝐃 E₀ 𝐏 E σ)
    (hv : (𝐃).Valid 𝐊) (hp : PosAtL 𝐨 ρ c (𝐅 𝐏) oD i vb l) :
    𝐄 (readTarget (𝐅 𝐃) oD (rotSideSIR oR oL ss 𝐧 0)) (T.lo l (P.X.letterOf (M,true))) := by
  have hid : 𝐨 (𝐈 (sideSrc oL)) = 1 := by
    cases oL with
    | none => exact rotOut_empty T P.X Cat ws
    | some u =>
      obtain ⟨N, hN, hu⟩ := ha u rfl
      rw [sideSrc, hu, entOut_bank ws h hN]
  subst oR
  obtain ⟨Δ', rfl⟩ := rotDisc'_actual_inclRL hinner hv
  simp only [inclR, Disc.term, Body.term, flatten] at hp
  have e := entInclLeaf h hM hf hs hp.compL.compL.tens_l
  rw [hid, permLift, inv_one, one_mul] at e
  simp only [rotSideSIR, ite_true, readTarget, rotDisc', inclR, Disc.term, Body.term, flatten, compressedBase, Nat.add_zero]
  exact e

/-- The left inclusion keeps its old address, including the preceding right inclusion when present. -/
theorem entInclReadL (h : EntBankLaws Cat T) (hM : Cat.bank M) (ho : oL = some sp)
    (hf : RotInclForm Cat ws sp) (hs : sp.incl.src = [(M,true)])
    (hinner : DiscInnerE 𝐊 isDisc splitAt cutAt 𝐃 E₀ 𝐏 E σ)
    (hv : (𝐃).Valid 𝐊) (hp : PosAtL 𝐨 ρ c (𝐅 𝐏) oD i vb l) :
    𝐄 (readTarget (𝐅 𝐃) oD (rotSideSIL oR oL ss 𝐧 0)) (T.lo l (P.X.letterOf (M,true))) := by
  subst oL
  obtain ⟨Δ', rfl⟩ := rotDisc'_actual_inclRL hinner hv
  cases oR with
  | none =>
    simp only [inclR, inclL, Disc.term, Body.term, flatten] at hp
    simp only [rotSideSIL, ite_true, readTarget, rotDisc', inclR, inclL, Disc.term, Body.term, flatten,
      compressedBase, inclPre, List.cons_append, List.nil_append, Nat.add_zero]
    exact entInclLeaf h hM hf hs hp.compL.compL.tens_r
  | some r =>
    simp only [inclR, inclL, Disc.term, Body.term, flatten] at hp
    have e := entInclLeaf h hM hf hs hp.compL.compR.tens_l.compL.tens_r
    rw [rotOut_empty T P.X Cat ws, permLift, inv_one, one_mul] at e
    simp only [rotSideSIL, ite_true, readTarget, rotDisc', inclR, inclL, Disc.term, Body.term, flatten,
      compressedBase, inclPre, List.cons_append, List.nil_append, Nat.add_zero]
    exact e


end SymPlGH.Paper.Section14Record
