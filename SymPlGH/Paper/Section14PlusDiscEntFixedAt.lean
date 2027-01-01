module

public import SymPlGH.Paper.Section14PlusDiscEntLoc
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14PlusDiscFamilyInsPlain
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscReaderRun

/-!
# The typed letters of the images at a fixed node, at the disc of the root (Section 14.10, Lemma 14.47)

With the output permutations of the words of the letters (`outPC`), a cup and the empty identity have output
permutation `1`, the output permutations of a tensor product compose, the identity of a string with a cup of a listed
string placed in it has the output permutation of the string, and a cup of a listed string placed in a construction
(C1) whose bends are listed keeps its output permutation (`InsAgree.bodyInsert`). In a disc of the root whose parts
denote their values every bend is listed, so the step of a fixed node (`Record.entInv_fixedShape`) needs only its parts
and its letter entries (`Record.entInv_fixedShape_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Words

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐨" => outPC T P.X (𝐖)

/-- The output permutation of the identity of a concatenation. -/
theorem out_id_append (u v : Word) : 𝐨 (𝐈 (u ++ v)) = 𝐨 (𝐈 v) * 𝐨 (𝐈 u) := by
  have h := ins_id_output_split Cat ws T (u ++ v) u.length
  simpa using h

/-- **The identity of a string with a cup of a listed string placed in it** has the output permutation of the string. -/
theorem out_id_insert (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (L X : Word) (n : ℕ) (hX : Cat.Listed (X ++ WordNode.dualWord X)) :
    𝐨 (𝐈 (L.take n ++ (X ++ dualStr (plusKinds Cat ws) X) ++ L.drop n)) = 𝐨 (𝐈 L) := by
  have hY : 𝐨 (𝐈 (X ++ dualStr (plusKinds Cat ws) X)) = 1 := by
    rw [dualStr_eq]
    unfold outPC
    rw [(rot_idPorts_letters Cat ws _).2, pws_leafPorts _ hX]
    exact wordPerm_append_dualWord_one hσ X
  rw [out_id_append, out_id_append, hY, one_mul, ← out_id_append, List.take_append_drop]

end Words

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)

/-- **The step of a fixed node at the disc of the root**: its parts those of its local tensor `xAt i` with the legs
`U'`, `V'`, and its letter entries those of the local tensor in its three parts. -/
theorem Record.entInv_fixedShape_at {i o : ℕ} {U' V' : Word} (code : RT.Perms ↪ Fin d)
    {act : H → RT.Perms → RT.Perms} (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hparts : Record.partsAt' Cat leg cands K r i = localParts (Record.xAt Cat K r i) U' V')
    (hE : Record.letterEs' Cat K r leg cands ext i o =
      ([partL [Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
        [partL [Step.tens_l, Step.compL] o (.loc (leafCount (Record.xAt Cat K r i)))],
        [partL [] o (.loc (leafCount (Record.xAt Cat K r i)))])) :
    Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  refine Record.entInv_fixedShape (okA := fun a => a.kind = .bend → Cat.Listed a.tgt)
    (okW := fun X => Cat.Listed (X ++ WordNode.dualWord X)) hext hap hparts hE
    (ins_id_empty Cat r.program T).2 (fun X => (ins_cup_plain Cat r.program T hσ X).2.1)
    (fun f g => outPC_tensor _ _) ?_ ?_ ?_ ?_
  · intro b n X hX hb
    have hX' : Cat.Listed X := fun a ha => hX a (List.mem_append_left _ ha)
    exact (InsAgree.bodyInsert (code := code) Cat r.program hact hone hσ hX' b n hb).output.symm
  · intro L n X hX
    exact out_id_insert Cat r.program T hσ L X n hX
  · intro X h
    exact h rfl
  · intro Pth F hfam a ha
    exact fun _ => ((FamDiscAt.partsDen hfam hdR).1 a ha).2.2

/-- **The step of a fixed node or a fixed map standing in `D⁺`, at the disc of the root** with the legs of the disc
(`Record.discLeg`). -/
theorem Record.entInv_fixed_at {i o t : ℕ} {sr tg : List ℕ} (code : RT.Perms ↪ Fin d)
    {act : H → RT.Perms → RT.Perms} (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : ((Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext r.rootNode 0).1).Pairwise
      (CoverApart extCov))
    (hfx : r.exprs[i]? = some (.fixed t sr tg) ∨ r.exprs[i]? = some (.fixedMap t sr tg))
    (hw : WrapNodeAt Cat K r i o) :
    Record.EntInv Cat K r (Record.discLeg Cat K r) cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  obtain ⟨c, hc, -⟩ := hw
  have hxi : Record.xAt Cat K r i = c := Record.xAt_of_plusAt hc
  have he : ∃ e, r.exprs[i]? = some e ∧ (e = .fixed t sr tg ∨ e = .fixedMap t sr tg) := by
    rcases hfx with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨e, he, hfe⟩ := he
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have he' : r.exprs[i] = e := (List.getElem?_eq_some_iff.mp he).2
  have hne : ∀ tR tL j k, e ≠ .rotMap tR tL j k := by
    rcases hfe with rfl | rfl <;> intro _ _ _ _ h <;> cases h
  have hleg : ∀ j o a, Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
      Record.discLeg Cat K r i j o a := runLeg_eq_discLeg_of_ne he hne
  have hpl := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hpl
  have hocc : Cat.occSelAt r.program (Record.discLeg Cat K r) i 0
      (Cat.fixed t (legWord r.program sr) (legWord r.program tg))
      (Cat.flatW (legWord r.program sr)) (Cat.flatW (legWord r.program tg)) = some c := by
    rcases hfe with rfl | rfl <;> simp only [PlusCatalogue.nodePlus] at hpl <;>
      (rw [← hpl]; unfold PlusCatalogue.occSelAt; exact (occAt_congr_leg Cat r.program i hleg 0 _ _ _).symm)
  refine Record.entInv_fixedShape_at (U' := Cat.flatW (legWord r.program sr)) (V' := Cat.flatW (legWord r.program tg))
    code hact hone hσ hdR hext hap ?_ ?_
  · rw [partsAt'_eq_env Cat (Record.discLeg Cat K r) cands K r i hi, he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ hne]
    rcases hfe with rfl | rfl <;> simp only [nodeParts, hocc, hxi]
  · rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    rcases hfe with rfl | rfl <;> simp [he']

end SymPlGH.Paper.Section14Record
