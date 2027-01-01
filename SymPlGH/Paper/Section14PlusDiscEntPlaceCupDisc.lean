module

public import SymPlGH.Paper.Section14PlusDiscEntPlaceCupPort
public import SymPlGH.Paper.Section14PlusDiscPlaceCupChild
public import SymPlGH.Paper.Section14PlusDiscPlaceCupAllowed
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRead

/-!
# The typed letters of the images at the disc of a cup placed in a front (Section 14.10, Lemma 14.47)

The disc of a cup placed in a front is the disc of its node with the nested cups of the blocks of the string placed at
the end of the first part of the split. Its expansion is that of its node followed by the identities of the two parts
beside the cup. The node keeps its invariant at the same disc, the map of places moved past the cups of the blocks
(`Record.dLink_child_placeCup_exact`). The letters of the identities are read at the target of the disc
(`LetterPart.front`, `letterMapD'_front_ins`), where the target of the expansion is the front of the disc in the typed
letters and the cups placed later keep the lifted letters of the old front at their moved places
(`DiscInsAt.typed_slot`; `Record.entSim_placeCupFront`). With the letters of the cup at the nested cups of its
blocks, this is the invariant of the disc (`Record.entInvDisc_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐋" => outLettersC P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐄𝐈" => Record.EntInv Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐧𝐃" => (discLetters Cat r.program c.1).length
local notation "𝐗𝐬" => cupBlocks Cat r.program p (Record.gapPlan Cat K r)
local notation "𝐠𝟏" => Cat.idPorts r.program (Cat.ports r.program c.1)
local notation "𝐠𝟐" => Cat.idPorts r.program (Cat.ports r.program c.2)
local notation "𝐜𝐮" => (CExpr.cup (Cat.flatAddr r.program p, false) : CExpr P.R.signature)

/-- **A letter of the target of an expansion read at a moved place of the front of a disc**: the target of the
expansion being the front of the disc in the letters, the typed letter at a place of the target is the typed letter of
the disc after the cups placed later at the moved place. -/
theorem typedTgt_discInsAt (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hpiece : PieceHyps Cat r.program dimE) {d F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ}
    (hi : DiscInsAt 𝐊 d F σ) (hvF : F.Valid 𝐊) (hdF : PartsDen Cat r.program (F.term 𝐊))
    {x : CExpr P.R.signature} (hout : 𝐋 x = (d.front 𝐊).map P.X.letterOf) (l : H) {j : ℕ} {a : Fin RT.letters}
    (ha : (T.word (𝐋 x) (permLift (𝐎 x) l))[j]? = some a) :
    (T.word (𝐋 (𝐅 F)) (permLift (𝐎 (𝐅 F)) l))[σ j]? = some a := by
  have hj : j < (d.front 𝐊).length := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    rw [LiftedLetters.length_word, hout, List.length_map] at this
    exact this
  obtain ⟨ht, -, hf⟩ := Disc.term_typed 𝐊 F hvF
  have ho := (flatten_letters hpiece ht hdF).2
  rw [hf] at ho
  have hs := hi.typed_slot T P.X.letterOf hσ l hj
  unfold outPC at ha ⊢
  rw [hout] at ha
  rw [ho]
  exact hs.trans ha

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
include hσ

/-- **The identities of the two parts beside a cup placed in a front, at a place of its disc**: their letters are read
at the target of the disc after the cups placed later, with the typed letters of the target of the expansion. -/
theorem Record.entSim_placeCupFront (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (hw : WrapNodeAt Cat K r i o)
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    (hx : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐)))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') {lT : H} {iD vbD : ℕ}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lT) :
    𝐄𝐒 𝐠𝟏 (o + leafCount (Record.xAt Cat K r a)) (permLift (𝐎 (.tensor 𝐜𝐮 𝐠𝟐)) lT) ∧
      𝐄𝐒 𝐠𝟐 (o + leafCount (Record.xAt Cat K r a) + leafCount 𝐠𝟏 + 1) lT := by
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hp : p < r.program.length := HD.below _ (List.mem_of_getElem? he)
  have hwd := portWordAt_flatAddr_false Cat r.program hp
  have ha := (Record.childAt Cat K r hw he WrapChild.placeCup).1
  have hpl := Record.placeCup_allowed HD hnc hS i p a n he
  obtain ⟨c', da, Ea, hc', hda, -⟩ := Record.dLink_child_placeCup_exact he hlink hpl
  rw [hc] at hc'; cases hc'
  obtain ⟨hA, hΔi⟩ := Record.partsAt'_placeCup_disc (Cat := Cat) (leg := leg) (cands := cands) he ha hc hda
  have hoR1 : Record.childOff Cat K r i [Step.compR, Step.tens_l] o = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  have hoR3 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o =
      o + leafCount (Record.xAt Cat K r a) + leafCount 𝐠𝟏 + 1 := by
    simp [Record.childOff, hx, compressedBase, leafCount]
  have hmem : ∀ e ∈ [partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
        (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 0 none),
      partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
        (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2))
          (𝐧𝐃 + 2 * (Cat.flatW (r.program.word p)).length) 0 none)],
      e ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
    intro e he0
    have he' := (List.getElem?_eq_some_iff.mp he).2
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', hc, hA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> simp
  have he1 : (([] : List Step), ([] : Word), ([] : List Step), o + leafCount (Record.xAt Cat K r a),
      LetterPart.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 0 none) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    have := hmem _ (List.mem_cons_self ..); rwa [hoR1] at this
  have he2 : (([] : List Step), ([] : Word), ([] : List Step),
      o + leafCount (Record.xAt Cat K r a) + leafCount 𝐠𝟏 + 1,
      LetterPart.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2))
        (𝐧𝐃 + 2 * (Cat.flatW (r.program.word p)).length) 0 none) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    have := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); rwa [hoR3] at this
  obtain ⟨Δi', hΔi', hF, hins, hL⟩ := hlink
  rw [hΔi] at hΔi'; cases hΔi'
  have hvF : F.Valid 𝐊 := FamDiscAt.valid hF hvR
  have hdF : PartsDen Cat r.program (F.term 𝐊) := FamDiscAt.partsDen hF hdR
  obtain ⟨ci, hci, -⟩ := id hw
  obtain ⟨-, xo⟩ := Record.xAt_letters HD hi hci
  obtain ⟨-, -, -, hfr, -, -⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).1 _ hΔi
  have hout : 𝐋 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐)) = ((da.insertCups 𝐊 𝐧𝐃 𝐗𝐬).front 𝐊).map P.X.letterOf := by
    rw [hfr, ← xo, hx]; rfl
  have hOut : ∀ l : H, permLift (𝐎 (Record.xAt Cat K r i)) l = permLift (𝐎 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) l := by
    intro l; rw [hx]; rfl
  have hread : ∀ {j : ℕ} {a : Fin RT.letters},
      (T.word (𝐋 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) (permLift (𝐎 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) lT))[j]? = some a →
      (T.word (𝐋 (𝐅 F)) (permLift (𝐎 (𝐅 F)) lT))[σ j]? = some a :=
    fun ha => typedTgt_discInsAt hσ HD.pieces hins.toAt hvF hdF hout lT ha
  have hlenI : (𝐋 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))).length = ((da.insertCups 𝐊 𝐧𝐃 𝐗𝐬).front 𝐊).length := by
    rw [hout, List.length_map]
  have hL1 : (𝐋 𝐠𝟏).length = 𝐧𝐃 := by
    rw [(rot_idPorts_letters Cat r.program _).2, List.length_map]; rfl
  have hLc : (𝐋 𝐜𝐮).length = 2 * (Cat.flatW (r.program.word p)).length := by
    simp [outLettersC, hwd, WordNode.dualWord]; omega
  constructor
  · refine Record.entSim_of_tgtRead (IsIdTree.idPorts Cat r.program _) hD ?_
    intro j x a _ hj ha
    have hjl : j < (𝐋 𝐠𝟏).length := by
      simpa [LiftedLetters.length_word] using (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨h1, h2⟩ := identsLetter_tgt Cat r.program _ _ j z hz
    have hjg : (T.word (𝐋 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) (permLift (𝐎 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) lT))[j]? =
        some a := by
      rw [typedTgt_tensor_left _ _ _ hjl]; exact ha
    have hjb : j < ((da.insertCups 𝐊 𝐧𝐃 𝐗𝐬).front 𝐊).length := by
      have := (List.getElem?_eq_some_iff.mp hjg).1
      rw [LiftedLetters.length_word, hlenI] at this; exact this
    have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hins hL he1 h1 h2 (by simp [winOK])
      (by simpa using hjb)
    refine ⟨σ j, by simpa using hr, hread hjg⟩
  · refine Record.entSim_of_tgtRead (IsIdTree.idPorts Cat r.program _) hD ?_
    intro j x a _ hj ha
    have hjl : j < (𝐋 𝐠𝟐).length := by
      simpa [LiftedLetters.length_word] using (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨h1, h2⟩ := identsLetter_tgt Cat r.program _ _ j z hz
    have hjg : (T.word (𝐋 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) (permLift (𝐎 (.tensor 𝐠𝟏 (.tensor 𝐜𝐮 𝐠𝟐))) lT))[
        (𝐋 𝐠𝟏).length + ((𝐋 𝐜𝐮).length + j)]? = some a := by
      rw [typedTgt_tensor_right _ _ _ (by
          have := hjl; simp only [outLettersC, List.length_append] at this ⊢; omega),
        typedTgt_tensor_right _ _ _ hjl]
      exact ha
    have hjb : (𝐋 𝐠𝟏).length + ((𝐋 𝐜𝐮).length + j) < ((da.insertCups 𝐊 𝐧𝐃 𝐗𝐬).front 𝐊).length := by
      have := (List.getElem?_eq_some_iff.mp hjg).1
      rw [LiftedLetters.length_word, hlenI] at this; exact this
    rw [hL1, hLc] at hjg hjb
    have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hins hL he2 h1 h2 (by simp [winOK])
      (by omega)
    refine ⟨σ (𝐧𝐃 + (2 * (Cat.flatW (r.program.word p)).length + j)), ?_, hread hjg⟩
    rw [← Nat.add_assoc]; simpa using hr

end SymPlGH.Paper.Section14Record
