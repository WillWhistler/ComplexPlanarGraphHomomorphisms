module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntPI
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSeamSpec
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSeamRead
public import SymPlGH.Paper.Section14PlusDiscFamilyEntAdjRead
public import SymPlGH.Paper.Section14PlusDiscFamilyEntInclRead

/-! # The typed current along all segments of a rotated side -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    {α : Type} (R : α → Fin RT.letters → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (𝐯 (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖

def EntAt (c : CExpr P.R.signature) (x : ℕ × ℕ) (a : Fin RT.letters) : Prop :=
  ∃ b, 𝐄 1 c 0 x b ∧ RT.letterSort b = RT.letterSort a

variable {Cat ws T} {c : CExpr P.R.signature} {c₁ : List Item}
    {M : ℕ} {l : H} {sI : ℕ → ℕ × ℕ}
local notation "𝐃" => dualPorts (Cat.ports ws c₁)
local notation "𝐥" => permLift (𝐨 (Cat.idPorts ws (Cat.ports ws c₁))) l
local notation "𝐚" => EntAt Cat ws T c

theorem entCurr_of_reads (h : EntBankLaws Cat T)
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hM : Cat.bank M)
    (h₀ : 𝐄 1 c 0 (sI 0) (T.lo l (P.X.letterOf (Cat.trF ws 𝐃 M, true))))
    (hn : 𝐄 1 c 0 (sI 𝐃.length) (T.lo 𝐥 (P.X.letterOf (M, true))))
    (hm : ∀ m, 0 < m → m < 𝐃.length →
      𝐄 1 c 0 (sI m) (T.lo (permLift ((𝐩𝐞 (𝐃.take m))⁻¹) l)
        (P.X.letterOf (Cat.trF ws (𝐃.drop m) M, true)))) :
    EntCurrMarks Cat ws T 𝐚 sI 𝐃 M 0 𝐥 := by
  intro m hle
  rw [Nat.zero_add]
  refine ⟨T.lo (𝐋 𝐥 (𝐃.drop m)) (P.X.letterOf (Cat.trF ws (𝐃.drop m) M, true)), ?_, ?_⟩
  · by_cases hzero : m = 0
    · subst m
      rw [List.drop_zero, entLift_all h.dual]
      exact h₀
    by_cases he : m = 𝐃.length
    · subst m
      rw [List.drop_length]
      simpa [PlusCatalogue.pws, PlusCatalogue.trF, permLift] using hn
    rw [entLift_drop h.dual]
    exact hm m (by omega) (by omega)
  · rw [h.lo_neg (h.trF _ hM), hds]

theorem entAt_dual (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (x : ℕ × ℕ) (a : Fin RT.letters) (ha : 𝐚 x a) : 𝐚 x (RT.dual a) := by
  obtain ⟨b,hb,he⟩ := ha
  exact ⟨b,hb,he.trans (hds a).symm⟩

end SymPlGH.Paper.Section14Record
