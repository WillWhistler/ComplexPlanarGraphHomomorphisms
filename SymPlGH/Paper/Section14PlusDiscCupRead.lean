module

public import SymPlGH.Paper.Section14PlusDiscCupEntries
public import SymPlGH.Paper.Section14PlusDiscNodeStepKinds
public import SymPlGH.Paper.Section14PlusDiscLetterMapCover
public import SymPlGH.Paper.Section14PlusDiscFamilyWireCup
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotSidePair
public import SymPlGH.Paper.Section14PlusDiscPathLeaves

/-!
# The letters of the cup placed at a node, read at the target of its disc (Section 14.10, Lemma 14.47)

At a cup placed in a front, the expansion of the node is `x_a ; (1 ⊗ (cup ⊗ 1))`. A letter of the target of the cup is
the letter `t'` of the string of the cup; it lies in one block `X_j` of the cups placed in the disc (the letter
`t = t' - s_j` of it). The map of letters sends it, through the entry of the cup of that block (moved by the cups
placed later, a root entry), to the leaf of the nested cup of the letter in the written-out final disc, and that leaf
reaches the place of the letter in the target of the disc with the move `1` (`Record.placedCups_chain`). This is the
part of the target letters of the trailing part `g` at the cup in the step of the node (`Record.placeCup_cupLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

/-- The block of a list of blocks holding a letter of their concatenation. -/
theorem blocks_locate {W : Type} : ∀ (Xs : List (List W)) (t : ℕ), t < Xs.flatten.length →
    ∃ j < Xs.length, ((Xs.take j).map List.length).sum ≤ t ∧
      t < ((Xs.take j).map List.length).sum + (Xs.getD j []).length
  | [], t, h => by simp at h
  | X :: Xs, t, h => by
    by_cases ht : t < X.length
    · exact ⟨0, by simp, by simp, by simpa using ht⟩
    · have h' : t - X.length < Xs.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at h; omega
      obtain ⟨j, hj, h1, h2⟩ := blocks_locate Xs (t - X.length) h'
      refine ⟨j + 1, by simpa using hj, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]; omega

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

/-- The identities of a list of ports read as many letters as the string of the ports. -/
theorem runTgt_idPorts_length_pws {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (L : List (ℕ × Bool)) (o : ℕ) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws L) o).length = (Cat.pws ws L).length := by
  rw [← rotPos_ends Cat ws, length_runSrc, ← length_runSrc _ _ 0, rotPos_ends Cat ws, length_runTgt_idPorts']
  simp [PlusCatalogue.portsLen, PlusCatalogue.pws, List.length_flatMap]

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T X (𝐖)
local notation "𝐎" => outPC T X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐰" => WireMove T code act 𝐈 𝐎 X (𝐖) passes 1 (𝐜𝐃) yD
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

/-- **The letters of the cup placed at a node, at the target of the disc**: at a cup placed in a front (expansion
`x_a ; g`, `g = 1 ⊗ (cup ⊗ 1)`), for every place of the disc of the node in the disc of the root (`Record.DLinkDisc`),
a letter at the place `k` of the target of `g` in the range of the cup is sent by the map of letters to a letter
reaching the place `σ k` of the target of the written-out disc with the move `1`. The disc of the earlier node is valid
with the cups at an allowed place of its front (`hpl`, as for `Record.dLink_child_placeCup_exact`), the root disc has
its parts denoting their values with their shapes, the root entries are apart, and the string of the cup has the
letters of its blocks (`hlen`). -/
theorem Record.placeCup_cupLetters {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n))
    (hw : WrapNodeAt Cat K r i o)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (hdR : PartsDen Cat r.program (Δr.term 𝐊)) (hAS : Section14Composite.AtomShapes Cat r.program (Δr.term 𝐊))
    (hpl : ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat leg cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ Y ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hlen : (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length =
      (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).flatten.length)
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
      (runTgt (𝐖) (.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
        (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2))))
        (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
      (discLetters Cat r.program c.1).length ≤ k →
      k < (discLetters Cat r.program c.1).length + 2 * (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length →
      ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧ 𝐰 (𝐌 x.1) z 1 := by
  intro k x hk hk1 hk2
  obtain ⟨-, c', hc', hx⟩ := Record.xAt_placeCup hw he
  rw [hc] at hc'; cases hc'
  -- the disc of the node
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := partsAt'_eq_env Cat leg cands K r i hi
  rw [he', nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hP
  rw [hP] at hΔi
  simp only [nodeParts, hc] at hΔi
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | da <;>
    simp only [hA, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hΔi
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hA
  subst hΔi
  obtain ⟨hva, hpa, hna, hX⟩ := hpl c da hc hda'
  set Xs := cupBlocks Cat r.program p (Record.gapPlan Cat K r) with hXs
  set nD := (discLetters Cat r.program c.1).length with hnD
  have hsub : ∀ e ∈ insCupsEL (𝐊) isDiscL splitAtL cutAtL da nD Xs
      (fun j => ([], Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
        .cup (Xs.getD j []).length (((Xs.take j).map List.length).sum)))
      (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1,
      e ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := fun e he => by
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', ha, dite_true, hc, hA, List.mem_cons]
    exact Or.inr (Or.inr he)
  -- the written-out final disc
  have hsubF : compressedSub (𝐜𝐃) Pth = some (𝐅 F) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (FamDiscAt.sub hF)
  obtain ⟨iD, vbD, lD, hpos⟩ := posAtL_of_compressedSub 𝐎 (1 : H) hsubF
  have hwb := hpos.wireBands (T := T) (code := code) (act := act) (inProgram := 𝐈) (X := X) (ws := 𝐖)
    (passes := passes) (y := yD)
  have hdF := FamDiscAt.partsDen hF hdR
  have hpF := (pairsFree_of_atomShapes hAS).famDiscAt hF
  have hch := Record.placedCups_chain hact hva hpa hna hX (fun j => ⟨rfl, rfl, fun m => rfl⟩) hsub hh hdF hpF hwb
  -- the letter of the cup
  have hl1 := runTgt_idPorts_length_pws Cat r.program (Cat.ports r.program c.1)
    (o + leafCount (Record.xAt Cat K r a))
  rw [show Cat.pws r.program (Cat.ports r.program c.1) = discLetters Cat r.program c.1 from rfl] at hl1
  simp only [runTgt] at hk
  rw [List.getElem?_append_right (by omega), hl1] at hk
  have hcl : (runTgt (𝐖) (.cup (Cat.flatAddr r.program p, false) : CExpr P.R.signature)
      (o + leafCount (Record.xAt Cat K r a) + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)))).length =
      2 * (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length := by
    simp [runTgt, lettersAt]; omega
  rw [List.getElem?_append_left (by simp [lettersAt]; omega)] at hk
  obtain ⟨t', ht', hxe, hkk⟩ := wireCupIndex (S := P.R.signature) rfl hk
  obtain ⟨j, hj, hs1, hs2⟩ := blocks_locate Xs t' (by omega)
  obtain ⟨pp, qq, hmem, hcj⟩ := hch j hj
  obtain ⟨⟨z1, hz1, hm1⟩, ⟨z2, hz2, hm2⟩⟩ := hcj (t' - ((Xs.take j).map List.length).sum) (by omega)
  -- the root entry and the map of letters
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, he0, hpath, -, hk0⟩ := hroot _ hmem
  simp only at hpath hk0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk0
  have hoC : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
      o + leafCount (Record.xAt Cat K r a) + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) := by
    simp [Record.childOff, hx, compressedBase]
  have hlet : letterAtEntry (𝐖) (𝐜𝐃) extMap (e1, e2, e3,
      Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o,
      LetterPart.cup (Xs.getD j []).length (((Xs.take j).map List.length).sum)) x.1 =
      some (compressedBase (𝐜𝐃) (Pth ++ (pp ++ qq)) 0 + 2 * (t' - ((Xs.take j).map List.length).sum), 0) := by
    rw [hxe]
    simp only [letterAtEntry, hpath, hoC]
    simp only [true_and, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    constructor
    · simpa [List.map_take] using hs1
    · simpa [List.map_take] using hs2
  have hM := letterMapD'_eq_of_apart (extCov := extCov) Cat K r leg cands ext extMap hext (𝐜𝐃) hap he0 hlet
  rw [hM, compressedBase_append_of _ _ _ _ _ hsubF]
  rcases hkk with e | e
  · refine ⟨z1, ?_, hm1⟩
    rwa [show k = nD + ((Xs.take j).map List.length).sum + (t' - ((Xs.take j).map List.length).sum) by omega]
  · refine ⟨z2, ?_, hm2⟩
    rwa [show k = nD + 2 * Xs.flatten.length - 1 - (((Xs.take j).map List.length).sum +
      (t' - ((Xs.take j).map List.length).sum)) by omega]

end SymPlGH.Paper.Section14Record
