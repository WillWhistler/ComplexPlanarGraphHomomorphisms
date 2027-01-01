module

public import SymPlGH.Paper.Section14PlusCrossEntryIH
public import SymPlGH.Paper.Section14PlusWrapOwnRotate


/-! The lifts at new and carried entries of an ordinary rotation. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))


local notation "𝐎" => outPC T P.X 𝐖



local notation "𝐁" => bandTLift Cat K r T
local notation "𝐃" => Record.CrossEntryLift Cat K r T

/-- Old entries are carried as individual rows. For a newly introduced
wrap, its lift agrees with the lift at its cup in the first tensor. -/
theorem Record.CrossEntryLift.rotate
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program) (c₁ c₂ : List Item)
    {da : Disc Letter 𝐀} {es : List GeomEntry} {l : H} {o i v : ℕ}
    (hall : c₁.all (itemIsNode r.program) = true)
    (hp : PosAtL 𝐎 1 (Record.plusD Cat K r)
      (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c₁))) o i v l)
    (hold : 𝐃 (da.term 𝐊) es (permLift (𝐎 (Cat.idPorts r.program (Cat.ports r.program c₁))) l)) :
    𝐃 ((Disc.pairing (wrapItems Cat r.program da c₁) [] (WordNode.dualWord (discLetters Cat r.program c₁))
        (discLetters Cat r.program c₂ ++ discLetters Cat r.program c₁)
        ⟨.pairing, Cat.capPorts r.program (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program c₁)),
          WordNode.dualWord (discLetters Cat r.program c₁) ++ discLetters Cat r.program c₁, []⟩).term 𝐊)
      (prefE (rotatePath c₁.length) es ++ rotateE Cat r.program c₁ o) l := by
  intro e he hne
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    let row := bandRow a.1 (bandKeyStart Cat K r a.2.2).1 (bandKeyStart Cat K r a.2.2).2
    have hl := BandRowLift.rotate hσ hW c₁ c₂ (F := 𝐁) (da := da) (cs := [row])
      hall (fun h => bandTLift.zero h) hp (by
        intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact hold a ha hne)
    exact hl (rotatePath c₁.length ++ row.1, row.2) (List.mem_append_left _ List.mem_cons_self)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have hl := BandRowLift.rotate hσ hW c₁ c₂ (F := 𝐁) (da := da) (cs := [])
      hall (fun h => bandTLift.zero h) hp (.nil _)
    have hn := hl _ (List.mem_append_right _ (List.mem_map_of_mem ht))
    dsimp only at hn ⊢
    rw [bandKeyStart_ownKey]
    obtain ⟨X,d,hd⟩ := wrapItems_famDisc Cat r.program da c₁ (List.mem_range.mp ht)
    change 𝐁 (o + 2*t) 0 (tLift 𝐨 ((wrapItems Cat r.program da c₁).term 𝐊)
      (p36WrapSteps t ++ [Step.compL,Step.tens_r]) l) at hn
    change 𝐁 (o + 2*t) 0 (tLift 𝐨 ((wrapItems Cat r.program da c₁).term 𝐊) (p36WrapSteps t) l)
    rw [bandRow_tLift_sub (hd.sub (K := 𝐊))] at hn
    rw [← List.append_nil (p36WrapSteps t), bandRow_tLift_sub (hd.sub (K := 𝐊)), tLift_nil]
    exact hn


end SymPlGH.Paper.Section14Record
