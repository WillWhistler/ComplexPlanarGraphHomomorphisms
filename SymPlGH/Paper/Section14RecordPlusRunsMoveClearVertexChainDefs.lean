module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexFaceTokens

/-!
# The occurrences in the contents after the clearing (Theorem 14.10, Lemma 14.23)

Two statements on the contents of the faces after the clearing, on the occurrences of a node of the program:

* `ClearContentChains`: every occurrence in a placed cup of a content, or in an identity of a placed cup, lies on a
  chain of steps that ends at an occurrence in an item read by the face, or at an occurrence in the content before the
  clearing, when the items read at the places of the occurrence carry it (`Record.ClearSideHalves`,
  `Record.ClearSideOlds`);
* `ClearCupChains`: at a gap of the cleared tree, an occurrence in the node of its cup, at the first half of the cup
  at the end of the item before the gap, and the same occurrence at the second half at the start of the item after
  the gap lie on one chain of steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The first half of every cup at a gap carries the occurrences of `q` in the node of the cup**: in the item before
the gap, after the letters of its atoms `A`. -/
def Record.ClearSideHalves (r : Record) (x : ℕ) (ws : WordProgram) (q : ℕ) : Prop :=
  ∀ (pre post : List (CTok × List PAtom)) (itA itB : RItem) (A B : List PAtom) (P : ℕ) (S : List CAtom),
    r.hubTok x = pre ++ (CTok.item itA, A ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: post →
    ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, false),
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itA.key itA.sideCode (patomsFlen Cat ws A + kd.1) kd.2)

/-- **The items of the face `f` after the clearing carry the occurrences of `q` in their old atoms**: an occurrence
in the old item of an atom, read before the clearing, is an occurrence in the item after the letters of the atoms
before it. -/
def Record.ClearSideOlds (r : Record) (x : ℕ) (ws : WordProgram) (q f : ℕ) : Prop :=
  ∀ (itN it : RItem) (inv : Bool) (Cp Cs : List PAtom),
    (CTok.item itN, Cp ++ PAtom.old it inv :: Cs) ∈ r.faceTok x (r.hubSecTok x).length (r.faces.getD f ([], [], 0)) →
    ∀ sd, Record.SideOcc Cat (r.clearGrown x) q (it.unren r.freshKey).key (it.unren r.freshKey).sideCode sd →
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode (patomsFlen Cat ws Cp + sd.1) sd.2)

/-- **Every occurrence in a placed cup of a content of the cleared record, or in an identity of a placed cup, is on
a chain of steps to an occurrence in an item, or to an occurrence in the content before the clearing**, when the
items of the face carry the occurrences of their atoms. -/
def ClearContentChains (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  ∀ f < r.faces.length, ∀ q < (r.clearVertex x).program.length,
    (q < r.program.length → 0 < Record.itemLen Cat (r.clearVertex x) q) →
    Record.ClearSideHalves Cat K r x ws q → Record.ClearSideOlds Cat K r x ws q f →
    ∀ B : OccBlock, Record.WBlockAt Cat K (r.clearVertex x) q (.content f B) →
    leafCount (r.cvE₀ Cat K x f) ≤ B.leaf →
    ∃ B', Record.WBlockAt Cat K (r.clearVertex x) q B' ∧
      Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) B' ∧
      ((∃ κ c off rev, B' = .side κ c off rev) ∨
        ∃ X : OccBlock, B' = .content f X ∧ X.leaf < leafCount (r.cvE₀ Cat K x f))

/-- **The two halves of the cup at a gap carry each occurrence in the node of the cup on one chain of steps**: the
occurrence `kd` of `q` in the node `P` of the cup, in the first half at the end of the item before the gap (after the
letters of its atoms `A`), and in the second half at the start of the item after the gap, read as the dual. -/
def ClearCupChains (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  ∀ (pre post : List (CTok × List PAtom)) (itA itB : RItem) (A B : List PAtom) (P : ℕ) (S : List CAtom),
    r.hubTok x = pre ++ (CTok.item itA, A ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: post →
    ∀ q < (r.clearVertex x).program.length,
    ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, false),
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itA.key itA.sideCode (patomsFlen Cat ws A + kd.1) kd.2) →
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itB.key itB.sideCode
        (((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length - kd.1 -
          ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length) (!kd.2)) →
      Record.WChainLinked Cat K (r.clearVertex x) q
        (.side itA.key itA.sideCode (patomsFlen Cat ws A + kd.1) kd.2)
        (.side itB.key itB.sideCode (((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length - kd.1 -
          ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length) (!kd.2))

end SymPlGH.Paper.Section14Record
