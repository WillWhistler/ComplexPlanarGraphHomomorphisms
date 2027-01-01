module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCup
public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront

/-!
# Typed letters at the cup and the three port identities of a rotation

Both identities on the original ports read the reversed dual slots of the
cup. The identity on the dual ports uses its own right lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
  (U : ℕ × ℕ → Prop)
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃


open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {Cat K r leg cands ext extMap T U Δr}
    {ps : List (ℕ × Bool)} {l : H} {o : ℕ} {f g : ℕ → ℕ × ℕ}

local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐭" w:arg => T.word (List.map P.X.letterOf w) (leftLift T.σ (List.map P.X.letterOf w) l)
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 1 𝐜𝐃 0
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐢 𝐨 P.X U Δr

local notation "𝐏" => Cat.pws r.program ps
local notation "𝐐" => Cat.pws r.program (dualPorts ps)
local notation "𝐧" => (portLens 𝐖 ps).sum
local notation "𝐥" => cupGroupLens 𝐖 (dualPorts ps)

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds in
theorem Record.entSim_wingCup
    (hm : ∀ x j, cupGroupIndex 𝐥 o x = some j → U x → 𝐌 x = f j)
    (hf : ∀ (j : ℕ) (b : Fin RT.letters), (T.word (List.map P.X.letterOf 𝐐) l)[j]? = some b →
      ∃ a', 𝐄 (f j) a' ∧ RT.letterSort a' = RT.letterSort b) :
    𝐄𝐒 (Cat.cupPorts r.program (dualPorts ps)) o l := by
  intro x a hx ha
  obtain ⟨j, b, hj, hb, hs⟩ := cupPorts_entry Cat r.program hσ hdualL hds ha
  obtain ⟨a', he, hsort⟩ := hf j b hb
  rw [hm x j hj hx]
  exact ⟨a', he, hsort.trans hs⟩

include hσ hdualL hds in
theorem Record.entSim_wingP
    (hm : ∀ (x : ℕ × ℕ) j, o ≤ x.1 → identsLetter (portLens 𝐖 ps) (x.1 - o) x.2 = some j →
      U x → 𝐌 x = f (𝐧 - 1 - j))
    (hf : ∀ (j : ℕ) (b : Fin RT.letters), (T.word (List.map P.X.letterOf 𝐐) l)[j]? = some b →
      ∃ a', 𝐄 (f j) a' ∧ RT.letterSort a' = RT.letterSort b) :
    𝐄𝐒 (Cat.idPorts r.program ps) o l := by
  intro x a hx ha
  obtain ⟨j, hrun, hw⟩ := idPorts_entry Cat r.program ha
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hrun
  obtain ⟨ho, hi⟩ := identsLetter_tgt Cat r.program ps o j z hz
  have hn : 𝐧 = (𝐏).length := by
    rw [PlusCatalogue.pws, List.length_flatMap]
    rfl
  have hlen : (𝐭 𝐏).length = 𝐧 := by
    rw [LiftedLetters.length_word, List.length_map, hn]
  have hj := (List.getElem?_eq_some_iff.mp hw).1
  have hd := LiftedLetters.word_dualWord T P.X.letterOf (fun y => by rw [hσ, inv_mul_cancel])
    hdualL 𝐏 (leftLift T.σ (List.map P.X.letterOf 𝐏) l)
  have hshift : wordPerm T.σ (List.map P.X.letterOf 𝐏) * leftLift T.σ (List.map P.X.letterOf 𝐏) l = l := by
    rw [leftLift, mul_inv_cancel_left]
  rw [hshift] at hd
  have hb : (T.word (List.map P.X.letterOf 𝐐) l)[𝐧 - 1 - j]? = some (RT.dual a) := by
    rw [pws_dualPorts, hd, RecordDatum.revDual]
    rw [List.getElem?_reverse (by rw [List.length_map, hlen]; omega), List.length_map, hlen,
      List.getElem?_map, show 𝐧 - 1 - (𝐧 - 1 - j) = j by omega, hw]
    rfl
  obtain ⟨a', he, hsort⟩ := hf _ _ hb
  rw [hm z.1 j ho hi hx]
  exact ⟨a', he, hsort.trans (hds a)⟩

/-- Use this at the right lift past the tensor of the child and the final identity. -/
theorem Record.entSim_wingQ
    (hm : ∀ (x : ℕ × ℕ) j, o ≤ x.1 → identsLetter 𝐥 (x.1 - o) x.2 = some j → U x → 𝐌 x = g j)
    (hg : ∀ (j : ℕ) (b : Fin RT.letters), (𝐭 𝐐)[j]? = some b →
      ∃ a', 𝐄 (g j) a' ∧ RT.letterSort a' = RT.letterSort b) :
    𝐄𝐒 (Cat.idPorts r.program (dualPorts ps)) o l := by
  intro x a hx ha
  obtain ⟨j, hrun, hw⟩ := idPorts_entry Cat r.program ha
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hrun
  obtain ⟨ho, hi⟩ := identsLetter_tgt Cat r.program (dualPorts ps) o j z hz
  rw [hm z.1 j ho hi hx]
  exact hg j a hw


end SymPlGH.Paper.Section14Record
