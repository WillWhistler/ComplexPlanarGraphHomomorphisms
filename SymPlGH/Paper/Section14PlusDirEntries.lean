module

public import SymPlGH.Paper.Section14PlusDirFinTables
public import SymPlGH.Paper.Section14DecorationsProgramPoly

/-!
# The entries of the nodes read off the codes of the diagram and the labels of the fold (proof of Lemma 14.36)

The entry of a node of the program (`nodeEntry`: its kind, its children, the codes of the bijections of its slots, the
code of its name and the factor of its letter) is read at an input by a program (`dirNodeEntP`): the kind and the children
from the codes of the nodes of the diagram, the code of the name of a leaf from the label of the fold at the place of
its name key, the codes of the bijections of the slots from the labels at the places of the slot keys, and the factor
from the letter of the leaf. When the codes of the nodes are those of the diagram and the labels at these places are
the codes of the names and of the bijections (the facts `hnu`, `hbv` of the layout of the fold), the program prints the
entries (`dirEntP_run_eq`, `dirEntriesP_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run ltP ltP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => natBitEncoding
local notation "𝐋" => listBitEncoding natBitEncoding
local notation "𝐂𝐝" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

section Program

variable {I : Type} {eI : BitEncoding I}
  (nodesP : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding 𝐂𝐝))
  (labP : Program (I × ℕ) ℕ (prodBitEncoding eI 𝐍) 𝐍)
  (posNameP : Program (I × ℕ) ℕ (prodBitEncoding eI 𝐍) 𝐍)
  (posBP : Program (I × ((ℕ × ℕ) × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding (prodBitEncoding 𝐍 𝐍) 𝐍)) 𝐍)
  (facP : Program (I × ℕ) ℕ (prodBitEncoding eI 𝐍) 𝐍)

/-- The node, in the body of the program of an entry. -/
def dirEY : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍 := entProgram 𝐍

/-- The input, in the body of the program of an entry. -/
def dirEI : Program (ℕ × I) I (prodBitEncoding 𝐍 eI) eI := projectSecond 𝐍 eI

/-- The code of the node. -/
def dirECode : Program (ℕ × I) (ℕ × ℕ × ℕ) (prodBitEncoding 𝐍 eI) 𝐂𝐝 :=
  getDP dirEY (nodesP.comp dirEI) (0, 0, 0)

/-- The kind of the node. -/
def dirEKind : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍 := (projectFirst _ _).comp (dirECode nodesP)

/-- The first child of the node. -/
def dirEC1 : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍 :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (dirECode nodesP))

/-- The second child of the node. -/
def dirEC2 : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍 :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (dirECode nodesP))

/-- The label at the place of the key of the bijection of the slot `c` with the child `ch`. -/
def dirEB (c : ℕ) (ch : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍) : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍 :=
  labP.comp (dirEI.fanout (posBP.comp (dirEI.fanout ((dirEY.fanout (natProgram c)).fanout ch))))

/-- **The entry of a node as a program** (`nodeEntry`). -/
def dirNodeEntP : Program (ℕ × I) (List ℕ) (prodBitEncoding 𝐍 eI) 𝐋 :=
  let z := natProgram (I := ℕ × I) (eI := prodBitEncoding 𝐍 eI) 0
  let zeros : Program (ℕ × I) (List ℕ) (prodBitEncoding 𝐍 eI) 𝐋 :=
    consP z (consP z (consP z (consP z (consP z (singleProgram z)))))
  ifProgram (isNatProgram (dirEKind nodesP) 1)
    (consP (natProgram 1) (consP (facP.comp (dirEI.fanout dirEY)) (consP z (consP z (consP z
      (singleProgram (labP.comp (dirEI.fanout (posNameP.comp (dirEI.fanout dirEY))))))))))
    (ifProgram (isNatProgram (dirEKind nodesP) 2)
      (ifProgram (ltP (dirEC1 nodesP) dirEY)
        (ifProgram (ltP (dirEC2 nodesP) dirEY)
          (consP (natProgram 2) (consP (dirEC1 nodesP) (consP (dirEC2 nodesP) (consP (dirEB labP posBP 0 (dirEC1 nodesP))
            (consP (dirEB labP posBP 1 (dirEC2 nodesP)) (singleProgram z))))))
          zeros)
        zeros)
      (ifProgram (isNatProgram (dirEKind nodesP) 3)
        (ifProgram (ltP (dirEC1 nodesP) dirEY)
          (consP (natProgram 3) (consP (dirEC1 nodesP) (consP z (consP (dirEB labP posBP 0 (dirEC1 nodesP))
            (consP z (singleProgram z))))))
          zeros)
        zeros))

end Program

section Spec

variable {I : Type} {eI : BitEncoding I}
  {nodesP : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding 𝐂𝐝)}
  {labP : Program (I × ℕ) ℕ (prodBitEncoding eI 𝐍) 𝐍}
  {posNameP : Program (I × ℕ) ℕ (prodBitEncoding eI 𝐍) 𝐍}
  {posBP : Program (I × ((ℕ × ℕ) × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding (prodBitEncoding 𝐍 𝐍) 𝐍)) 𝐍}
  {facP : Program (I × ℕ) ℕ (prodBitEncoding eI 𝐍) 𝐍}
  {Dg : RibbonDiagram} {Z G Nm : Type*} [Group G] [SMul G Nm] {lv : Z → ℕ → G} {nu : ℕ → Z → Nm}
  {nG nN : ℕ} {codeG : G → Fin nG} {codeN : Nm → Fin nN} {fac : ℕ → ℕ}

set_option maxHeartbeats 1600000 in
/-- **The program of an entry prints the entry of the node** when the codes of the nodes are those of the diagram, the
places of the keys are given by `posName` and `posB`, the labels at the places of the names of the leaves are the codes
of their names, those at the places of the slots with a child are the codes of their bijections, and the factors are
read. -/
theorem dirEntP_run_eq (i : I) (z : Z) (posName : ℕ → ℕ) (posB : ℕ → ℕ → ℕ → ℕ)
    (hnodes : nodesP.run i = Dg.nodes.map PNode.code)
    (hname : ∀ Y, posNameP.run (i, Y) = posName Y) (hb : ∀ Y c ch, posBP.run (i, ((Y, c), ch)) = posB Y c ch)
    (hnu : ∀ Y, Dg.progNode Y = .leaf → labP.run (i, posName Y) = codeN (nu Y z))
    (hbv : ∀ Y c ch, Dg.slotChild Y c = some ch → labP.run (i, posB Y c ch) = codeG (Dg.bSlot (lv z) Y c ch))
    (hfac : ∀ Y, facP.run (i, Y) = fac Y) (Y : ℕ) :
    (dirNodeEntP nodesP labP posNameP posBP facP).run (Y, i) = nodeEntry Dg lv nu codeG codeN fac z Y := by
  have hcode : (dirECode nodesP).run (Y, i) = (Dg.progNode Y).code := by
    simp only [dirECode, getDP_run, dirEY, dirEI, entProgram_run, Program.comp_run, projectSecond_run, hnodes]
    have e := RibbonDiagram.nodes_code_getD Dg Y
    rw [RibbonDiagram.nodesL_code] at e
    exact e
  have hk : (dirEKind nodesP).run (Y, i) = ((Dg.progNode Y).code).1 := by
    simp only [dirEKind, Program.comp_run, projectFirst_run, hcode]
  have h1 : (dirEC1 nodesP).run (Y, i) = ((Dg.progNode Y).code).2.1 := by
    simp only [dirEC1, Program.comp_run, projectFirst_run, projectSecond_run, hcode]
  have h2 : (dirEC2 nodesP).run (Y, i) = ((Dg.progNode Y).code).2.2 := by
    simp only [dirEC2, Program.comp_run, projectSecond_run, hcode]
  have hB : ∀ c (ch : Program (ℕ × I) ℕ (prodBitEncoding 𝐍 eI) 𝐍),
      (dirEB labP posBP c ch).run (Y, i) = labP.run (i, posB Y c (ch.run (Y, i))) := by
    intro c ch
    simp only [dirEB, Program.comp_run, Program.fanout_run, dirEI, dirEY, projectSecond_run, entProgram_run,
      natProgram_run, hb]
  unfold dirNodeEntP
  simp only [ifProgram_run, isNatProgram_run, ltP_run, consP_run, singleProgram_run, natProgram_run, hk, h1, h2,
    hB, Program.comp_run, Program.fanout_run, dirEI, dirEY, projectSecond_run, entProgram_run, hname, hfac]
  cases hY : Dg.progNode Y with
  | empty => simp [PNode.code, nodeEntry, hY]
  | leaf => simp [PNode.code, nodeEntry, hY, hnu Y hY]
  | cat Y₁ Y₂ =>
      by_cases hc1 : Y₁ < Y
      · by_cases hc2 : Y₂ < Y
        · have s0 : Dg.slotChild Y 0 = some Y₁ := by simp [RibbonDiagram.slotChild, hY, hc1]
          have s1 : Dg.slotChild Y 1 = some Y₂ := by simp [RibbonDiagram.slotChild, hY, hc2]
          simp [PNode.code, nodeEntry, hY, hc1, hc2, hbv Y 0 Y₁ s0, hbv Y 1 Y₂ s1]
        · simp [PNode.code, nodeEntry, hY, hc1, hc2]
      · simp [PNode.code, nodeEntry, hY, hc1]
  | dual Y₁ =>
      by_cases hc1 : Y₁ < Y
      · have s0 : Dg.slotChild Y 0 = some Y₁ := by simp [RibbonDiagram.slotChild, hY, hc1]
        simp [PNode.code, nodeEntry, hY, hc1, hbv Y 0 Y₁ s0]
      · simp [PNode.code, nodeEntry, hY, hc1]

/-- **The program of the entries prints the entries of the nodes of the diagram** (the fact `hent` of
`dirQueryP_run_eq`, with `N` the number of the nodes). -/
theorem dirEntriesP_eq (i : I) (z : Z) (posName : ℕ → ℕ) (posB : ℕ → ℕ → ℕ → ℕ)
    (hnodes : nodesP.run i = Dg.nodes.map PNode.code)
    (hname : ∀ Y, posNameP.run (i, Y) = posName Y) (hb : ∀ Y c ch, posBP.run (i, ((Y, c), ch)) = posB Y c ch)
    (hnu : ∀ Y, Dg.progNode Y = .leaf → labP.run (i, posName Y) = codeN (nu Y z))
    (hbv : ∀ Y c ch, Dg.slotChild Y c = some ch → labP.run (i, posB Y c ch) = codeG (Dg.bSlot (lv z) Y c ch))
    (hfac : ∀ Y, facP.run (i, Y) = fac Y) :
    (dirEntriesP nodesP (dirNodeEntP nodesP labP posNameP posBP facP)).run i =
      (List.range Dg.nodes.length).map (nodeEntry Dg lv nu codeG codeN fac z) := by
  rw [dirEntriesP_run, hnodes, List.length_map]
  exact List.map_congr_left fun Y _ => dirEntP_run_eq i z posName posB hnodes hname hb hnu hbv hfac Y

end Spec

end SymPlGH.Paper.Section14Record
