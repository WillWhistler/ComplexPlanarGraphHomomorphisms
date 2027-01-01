module

public import SymPlGH.Paper.Section14PlusCapGroupSeat
public import SymPlGH.Paper.Section14PlusC1CapLettersRun
public import SymPlGH.Paper.Section14PlusDiscRootSimSeated

/-! # At a node of a closing or rotation the actual cap leaves occur in the text -/
@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite


variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {i o a : ℕ} {cands : Bool → List Letter} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
  {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐞" => Record.c1Ext Cat K r leg cands

private theorem c1Cap_sits (hw : WrapNodeAt Cat K r i o) :
    SitsAt Cat r.program (Record.plusD Cat K r) (Record.xAt Cat K r i) o := by
  obtain ⟨c, hc, hs⟩ := hw
  simpa only [Record.xAt, hc, Option.getD_some] using hs

/-- The flat cap of a closing stands at its prescribed child offset. -/
theorem Record.c1Cap_close_leaf {n p : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.close a n p)) :
    (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
      CExpr.cap (Cat.flatAddr r.program p, true)) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
  obtain ⟨-, cd, -, hx⟩ := Record.xAt_close_cd hw he
  have hp : compressedSub (Record.xAt Cat K r i) [Step.compR, Step.tens_r, Step.tens_l] =
      some (.cap (Cat.flatAddr r.program p, true)) := by rw [hx]; rfl
  exact ((c1Cap_sits hw).of_compressedSub hp).2.1 _ List.mem_cons_self

/-- The nested caps of the rotated word are genuine subexpressions of the text. -/
theorem Record.c1Cap_rotate_sits {k : ℕ} {c₁ c₂ : List Item}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotate a k))
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂)) :
    SitsAt Cat r.program (Record.plusD Cat K r) (Cat.capPorts r.program (Cat.ports r.program c₁))
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o) := by
  obtain ⟨-, d₁, d₂, hd, hx⟩ := Record.xAt_rotate_c hw he
  rw [hc] at hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
  apply (c1Cap_sits hw).of_compressedSub (p := [Step.compR, Step.compR, Step.tens_l])
  simp only [hx, compressedSub]

/-- A body seat of a closing locates its disc to the left of the suffix. -/
theorem Record.c1Cap_close_body {n p : ℕ} (he : r.exprs[i]? = some (.close a n p))
    {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hl : Record.DLinkBody Cat K r leg cands 𝐞 Δr i o Pth Bimg Bpost σ E') :
    ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
      Record.DLinkDisc Cat K r leg cands 𝐞 Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  apply Record.hconv_of_parts _ Pth Bimg Bpost σ E' hl
  rw [Record.partsAt'_close Cat K r leg cands he]
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- A body seat of a rotation locates its disc to the left of the suffix. -/
theorem Record.c1Cap_rotate_body {k : ℕ} (he : r.exprs[i]? = some (.rotate a k))
    {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)}
    {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hl : Record.DLinkBody Cat K r leg cands 𝐞 Δr i o Pth Bimg Bpost σ E') :
    ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
      Record.DLinkDisc Cat K r leg cands 𝐞 Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  apply Record.hconv_of_parts _ Pth Bimg Bpost σ E' hl
  rw [Record.partsAt'_rotate Cat K r leg cands he]
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl


end SymPlGH.Paper.Section14Record
