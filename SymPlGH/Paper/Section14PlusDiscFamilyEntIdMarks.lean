module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDiscFamilyEntId
public import SymPlGH.Paper.Section14RecordPlusEntryValuesSorts

/-! # The typed marks of identity leaves of a side -/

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
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (𝐯 (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l

theorem entOut_idPorts (D : List (ℕ × Bool)) :
    𝐨 (Cat.idPorts ws D) = 𝐩𝐞 D := by
  rw [outPC, (rot_idPorts_letters Cat ws D).2]

variable {Cat ws T R} {pI : ℕ → ℕ → α} {D : List (ℕ × Bool)}
    {o t : ℕ} {l : H} {q : ℕ × Bool}
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐩𝐦" => EntPortMarks Cat ws T R pI

theorem entMarks_identity
    (hp : ∀ j a, (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) l))[j]? = some a → R (pI t j) a) :
    𝐦 (fun x => pI t x.2) (.identity q) o l := by
  intro x a h
  obtain ⟨j, hx, ha⟩ := idPorts_entry Cat ws (ps := [q]) h
  change ((lettersAt o (𝐩 q).length false)[j]?).map Prod.fst = some x at hx
  obtain ⟨-, rfl⟩ := lettersAt_place hx
  apply hp j a
  simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil] using ha

theorem entMarks_idPorts (hp : 𝐩𝐦 D t l) :
    𝐦 (sideIdImg pI t o) (Cat.idPorts ws D) o l := by
  induction D generalizing o t with
  | nil =>
    intro x a hx
    obtain ⟨j, -, ha⟩ := idPorts_entry Cat ws hx
    have hj := (List.getElem?_eq_some_iff.mp ha).1
    simp [LiftedLetters.length_word, PlusCatalogue.pws] at hj
  | cons p ps ih =>
    have hh : 𝐦 (sideIdImg pI t o) (.identity p) o (𝐋 l ps) := by
      have hm := entMarks_identity (o := o) (t := t) (pI := pI) (hp [] p ps rfl)
      refine hm.congr ?_
      intro x hx hy
      simp only [sideIdImg, leafCount] at *
      rw [show x.1 = o by omega, Nat.sub_self, Nat.add_zero]
    cases ps with
    | nil =>
      simpa only [PlusCatalogue.pws, List.flatMap_nil, List.map_nil, wordPerm_nil, permLift,
        inv_one, one_mul, PlusCatalogue.idPorts] using hh
    | cons q ps =>
      have ht : 𝐩𝐦 (q :: ps) (t + 1) l := by
        intro pre b suf he j a ha
        have h := hp (p :: pre) b suf (by rw [he]; rfl) j a ha
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h
      rw [← entOut_idPorts Cat ws T] at hh
      refine EntMarks.tensor hh ((ih (o := o+1) ht).congr ?_)
      intro x hx _
      simp only [sideIdImg]
      congr 1
      omega


end SymPlGH.Paper.Section14Record
