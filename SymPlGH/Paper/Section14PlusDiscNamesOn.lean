module

public import SymPlGH.Paper.Section14DecorationsRecordNames

/-!
# The names of Lemma 14.47 read along the chains of another text (Section 14.10)

The names of the letters of `D⁺` are compared along the chains of letters of the text of the record
(`Record.namesJ`, `Record.namesSt`). The same comparisons can be read along the chains of letters of any other closed
text `c` of the same word program, through a map `lm` of the letters of the text of the record to the letters of `c`:
`Record.namesJOn` says that every letter of the node `Y` at the occurrence `x` is carried by `lm` to a letter of `c`
joined to the image of the letter at its place at `x'` by a chain of `c` whose transport follows the list of `g`, and
`Record.namesStOn` that the reader of a variable `v` of `c` with `SV Y v` (the start of the run of `Y` in `c`) is joined
in this way to the image of the letter of the leaf `Y` at `x`.

The facts of Lemma 14.45 that Lemma 14.47 reads (`RibbonDiagram.Names`) hold for these comparisons, with the lists of
the leaves of `D⁺` at a text tuple `yT` of the record and the chains of `c` at a text tuple `y`, as soon as every image of
a letter of an occurrence has a typed letter in `c` (`Record.EntriesOn`) and the two facts on the runs hold: the names
change by the value of the joint at a joint of a ribbon, and the label at the start is moved by the value of the chain
from the start (`Record.StrandsOn`). Then Lemma 14.47 gives the names at every occurrence, and the name of the letter
of a labelled leaf at an occurrence is the label at the start moved by `a_x ∘ w_Y` (`leaf_name_pairChain_on`).

* `Record.occOn`: the occurrence of a labelled leaf whose image carries a given turn coordinate of `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {RT : RecordDatum P.L} {G : Type}
  [Group G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (Lab : ℕ → ℕ → Prop) (c : CExpr P.R.signature) (lm : ℕ × ℕ → ℕ × ℕ)
  (SV : ℕ → ℕ → Prop) (y yT : List (Fin d))

/-- **The comparison of the names at two occurrences of a node of `D⁺`, along the chains of the text `c`**, at the
places `p` of the node with `Lab Y p`: both occurrences lie on the path of `Y` (when `Y` is not empty), and the image
under `lm` of the letter of `Y` at `x` at such a place is joined in `c` to the image of the letter at its place at `x'`
by a chain whose transport follows the list of `g`. -/
def Record.namesJOn (Y : ℕ) (x x' : Occ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] G) : Prop :=
  (0 < ((Record.tws Cat K r).word Y).length →
    x ∈ (Record.ribbonDiagram Cat K r).path Y ∧ x' ∈ (Record.ribbonDiagram Cat K r).path Y) ∧
  ∀ p < ((Record.tws Cat K r).word Y).length, Lab Y p →
    PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 c y
      (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p))
      (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x') p)) (listHom hτ.act hτ.mul g)

/-- **The comparison of the label at the start of the run of a leaf `Y` with the name of its letter at the occurrence
`x`, along the chains of the text `c`**, for a labelled leaf of positive length: the reader of a variable `v` of `c`
with `SV Y v` is joined in `c` to the image under `lm` of the letter of `Y` at `x`. -/
def Record.namesStOn (Y : ℕ) (x : Occ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] G) : Prop :=
  0 < Record.flen Cat K r Y → Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y →
    ∃ x₀ v, (x₀, v) ∈ varLetters c 0 0 ∧ SV Y v ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 c y x₀
        (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) 0)) (listHom hτ.act hτ.mul g)

/-- **Every image of a letter of an occurrence at a place with `Lab` has a typed letter in `c`.** -/
def Record.EntriesOn : Prop :=
  ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length, Lab Y p →
    ∃ a, LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X (Record.tws Cat K r)
      1 c 0 (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p)) a

/-- **The two facts on the runs along the chains of `c`** (Lemma 14.45, (NR2), and the runs of Lemma 14.40), with the
lists of the leaves of `D⁺` at the text tuple `yT` of the record and the chains of `c` at the text tuple `y`: at a joint
of the ribbon of a node the names change by the value of the joint; at the end of the path of a leaf of the program the
name is the label at the start moved by the value of the chain from the start. -/
structure Record.StrandsOn : Prop where
  junction : ∀ Y k, k + 1 < ((Record.ribbonDiagram Cat K r).descOf Y).length → ∀ x x',
    (RibbonDiagram.segPath ((Record.ribbonDiagram Cat K r).gp Y) ((Record.ribbonDiagram Cat K r).segOf Y k)).getLast? = some x →
    (RibbonDiagram.segPath ((Record.ribbonDiagram Cat K r).gp Y) ((Record.ribbonDiagram Cat K r).segOf Y (k + 1))).head? = some x' →
    Record.namesJOn Cat K r TL hτ code Lab c lm y Y x x'
      ((Record.ribbonDiagram Cat K r).trV (Record.leafVals Cat K r TL hτ code yT) Y k)
  start : ∀ Y, (Record.ribbonDiagram Cat K r).progNode Y = .leaf → ∀ x,
    (if (Record.ribbonDiagram Cat K r).startEndOf Y then ((Record.ribbonDiagram Cat K r).path Y).getLast?
      else ((Record.ribbonDiagram Cat K r).path Y).head?) = some x →
    Record.namesStOn Cat K r TL hτ code c lm SV y Y x
      ((Record.ribbonDiagram Cat K r).stTrV (Record.leafVals Cat K r TL hτ code yT) Y)

/-- **The occurrence of a labelled leaf whose image carries the turn coordinate `m` of `c`**: a labelled leaf `Y` of
the program and an occurrence `x` on its path such that the image under `lm` of the letter of `Y` at `x` is a letter of `c`
carrying `m`, where there is one. -/
def Record.occOn (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    (m : ℕ) : Option (ℕ × Occ) :=
  open Classical in
  if h : ∃ Yx : ℕ × Occ, (Record.ribbonDiagram Cat K r).progNode Yx.1 = .leaf ∧
      Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Yx.1 ∧ Yx.2 ∈ (Record.ribbonDiagram Cat K r).path Yx.1 ∧
      (lm (blockLetter (Record.tws Cat K r) Yx.1 (Record.occOf Cat K r Yx.2) 0), m) ∈
        turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns c 0 0
  then some h.choose else none

variable {Cat K r TL hτ code Lab c lm SV y yT}

theorem occOn_spec {letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)]}
    {m Y : ℕ} {x : Occ} (h : Record.occOn Cat K r c lm letterCup m = some (Y, x)) :
    (Record.ribbonDiagram Cat K r).progNode Y = .leaf ∧ Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y ∧
      x ∈ (Record.ribbonDiagram Cat K r).path Y ∧
      (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) 0), m) ∈
        turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns c 0 0 := by
  unfold Record.occOn at h
  split_ifs at h with hex
  have e := Option.some.inj h
  have hs := hex.choose_spec
  rw [e] at hs
  exact hs

theorem occOn_isSome {letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)]}
    {m Y : ℕ} {x : Occ} (hY : (Record.ribbonDiagram Cat K r).progNode Y = .leaf)
    (hlab : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y)
    (hx : x ∈ (Record.ribbonDiagram Cat K r).path Y)
    (ht : (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) 0), m) ∈
        turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns c 0 0) :
    (Record.occOn Cat K r c lm letterCup m).isSome := by
  unfold Record.occOn
  split_ifs with hex
  · rfl
  · exact absurd ⟨(Y, x), hY, hlab, hx, ht⟩ hex

variable (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
  (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds in
/-- **The names along the chains of `c` satisfy the facts that Lemma 14.47 reads**, when the paths are well formed,
the places with `Lab` pass from a child to its parent and include the place of the letter of a labelled leaf, the images
of the letters of the occurrences at these places have typed letters in `c` and the two facts on the runs hold. -/
theorem names_ribbonDiagram_on (hD : (Record.ribbonDiagram Cat K r).PathsWF)
    (hLab : ∀ P c' ch d b, Record.slotOf Cat K r P c' = some (ch, d, b) → ch < P →
      ∀ p < ((Record.tws Cat K r).word ch).length, Lab ch p →
        Lab P (d + if b then ((Record.tws Cat K r).word ch).length - 1 - p else p))
    (hLeaf : ∀ Y, Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y → Lab Y 0)
    (hent : Record.EntriesOn Cat K r TL Lab c lm)
    (hS : Record.StrandsOn Cat K r TL hτ code Lab c lm SV y yT) :
    (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code yT)
      (Record.namesJOn Cat K r TL hτ code Lab c lm y) (Record.namesStOn Cat K r TL hτ code c lm SV y) := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  refine ⟨fun Y x hx => ?_, fun Y x x' g h => ?_, fun Y x x' x'' g h hJ hJ' => ?_, hS.junction,
    fun Q c' ch hsl x hx x' hx' g hJ => ?_, fun Y hY x hx => hS.start Y hY x hx, fun Y x x' g h hSt hJ => ?_⟩
  · -- refl
    refine ⟨fun _ => ⟨hx, hx⟩, fun p hp hl => ?_⟩
    rw [map_one]
    obtain ⟨a, ha⟩ := hent Y x hx p hp hl
    exact PairChainOK.refl code act _ 1 c y ha
  · -- symm
    refine ⟨fun hl => ⟨(h.1 hl).2, (h.1 hl).1⟩, fun p hp hl => ?_⟩
    rw [map_inv]
    exact (h.2 p hp hl).symm
  · -- trans
    refine ⟨fun hl => ⟨(hJ.1 hl).1, (hJ'.1 hl).2⟩, fun p hp hl => ?_⟩
    rw [map_mul]
    exact PairChainOK.trans code act _ hin hout hσ hdualL hds (hJ.2 p hp hl) (hJ'.2 p hp hl)
  · -- part
    have hQ := lt_of_slotChild_rd hsl
    obtain ⟨dd, b, hsO⟩ := slotOf_of_slotChild hQ hsl
    have hch := RibbonDiagram.slotChild_lt hsl
    obtain ⟨-, hlen⟩ := slotAt_len _ (slotAt_of_slotOf Cat K r hsO hch)
    refine ⟨fun hl => ?_, fun p hp hl => ?_⟩
    · have hl' : 0 < (Record.ribbonDiagram Cat K r).len ch := by
        rw [len_rd ch (by omega)]; exact hl
      have hQn : Q < (Record.ribbonDiagram Cat K r).nNodes := by rw [nNodes_rd]; exact hQ
      exact ⟨RibbonDiagram.mem_path_part hD hQn hsl hl' hx, RibbonDiagram.mem_path_part hD hQn hsl hl' hx'⟩
    · rw [occOf_partOcc hsO, occOf_partOcc hsO]
      change p < ((Record.tws Cat K r).word ch).length at hp
      have e1 := blockLetter_subBlockV (ws := Record.tws Cat K r) dd b (Record.occOf Cat K r x) hp hlen
      have e2 := blockLetter_subBlockV (ws := Record.tws Cat K r) dd b (Record.occOf Cat K r x') hp hlen
      change PairChainOK _ _ _ _ _ _ _ _ _ _ _
        (lm (blockLetter (Record.tws Cat K r) ch (subBlock ((Record.tws Cat K r).word Q).length dd
          ((Record.tws Cat K r).word ch).length b (Record.occOf Cat K r x)) p))
        (lm (blockLetter (Record.tws Cat K r) ch (subBlock ((Record.tws Cat K r).word Q).length dd
          ((Record.tws Cat K r).word ch).length b (Record.occOf Cat K r x')) p)) _
      rw [e1, e2]
      exact hJ.2 _ (by split <;> omega) (hLab Q c' ch dd b hsO hch p hp hl)
  · -- startJ
    intro hL hF
    obtain ⟨x₀, v, hm, hv, hp⟩ := hSt hL hF
    refine ⟨x₀, v, hm, hv, ?_⟩
    rw [map_mul]
    exact PairChainOK.trans code act _ hin hout hσ hdualL hds hp (hJ.2 0 hL (hLeaf Y hF))

include hσ hdualL hds in
/-- **The name of the letter of a labelled leaf at an occurrence, along the chains of `c`** (Lemma 14.47): under the
hypotheses of `names_ribbonDiagram_on`, for a labelled leaf `Y` of positive length with the reference occurrence `x0`
and an occurrence `x`, the reader of a variable `v` of `c` with `SV Y v` is joined in `c` to the image of the letter of
`Y` at `x` by a chain whose transport follows `a_x ∘ w_Y`, the lists of the leaves taken at `yT`. -/
theorem leaf_name_pairChain_on (hD : (Record.ribbonDiagram Cat K r).PathsWF)
    (hLab : ∀ P c' ch d b, Record.slotOf Cat K r P c' = some (ch, d, b) → ch < P →
      ∀ p < ((Record.tws Cat K r).word ch).length, Lab ch p →
        Lab P (d + if b then ((Record.tws Cat K r).word ch).length - 1 - p else p))
    (hLeaf : ∀ Y, Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y → Lab Y 0)
    (hent : Record.EntriesOn Cat K r TL Lab c lm) (hS : Record.StrandsOn Cat K r TL hτ code Lab c lm SV y yT)
    {Y : ℕ} (hleaf : (Record.ribbonDiagram Cat K r).progNode Y = .leaf)
    {x0 : Occ} (hx0 : ((Record.ribbonDiagram Cat K r).path Y).head? = some x0)
    {x : Occ} (hx : x ∈ (Record.ribbonDiagram Cat K r).path Y)
    (hfl : 0 < Record.flen Cat K r Y) (hlab : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y) :
    ∃ x₀ v, (x₀, v) ∈ varLetters c 0 0 ∧ SV Y v ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 c y x₀
        (lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) 0))
        (listHom hτ.act hτ.mul
          ((Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code yT) Y x.1 x.2 *
            (Record.ribbonDiagram Cat K r).wLeaf (Record.leafVals Cat K r TL hτ code yT) Y)) := by
  have hN := names_ribbonDiagram_on hσ hdualL hds hD hLab hLeaf hent hS
  obtain ⟨-, h⟩ := lemma_14_47_core _ hD
  obtain ⟨h1, h2, -⟩ := h _ _ _ hN
  exact hN.startJ Y x0 x _ _ (h2 Y hleaf x0 hx0) (h1 Y x0 hx0 x hx) hfl hlab

end SymPlGH.Paper.Decorations
