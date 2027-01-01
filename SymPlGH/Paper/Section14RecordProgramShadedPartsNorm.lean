module

public import SymPlGH.Paper.Section14RecordProgramShadedParts

/-!
# The parts of the shaded bigon by machines: strings, grafts and normal forms (proof of Lemma 14.23)

Machines for every part of the shaded bigon (`Record.sbParts`) on records of the shape of the run: the re-rooted
trees of the two ends, the stretches `I` and `J`, the strings written into the program, the two grafts and the
normal forms of the two new trees with their steps (`sbNxP_run`, `sbNyP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run)

/-- The encoding of the result of a normal form. -/
abbrev normOutBits : BitEncoding (RTree × NormS × List NormStep) :=
  prodBitEncoding rtreeBits (prodBitEncoding normSBits (listBitEncoding normStepBits))

theorem filterMap_id_map_eq (l : List (Option ℕ)) :
    (l.filterMap id).map (fun p => (p, false)) = l.flatMap fun o => match o with
      | some p => [(p, false)]
      | none => [] := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simpa [List.filterMap_cons] using ih
    | some p => simpa [List.filterMap_cons] using ih

theorem range_map_eq_mapIdx {α : Type} (l : List α) (f : ℕ → ℕ) :
    (List.range l.length).map f = l.mapIdx fun i _ => f i := by
  apply List.ext_getElem <;> simp

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- The re-rooted tree of the left end. -/
def sbVxP : Program I ((ℕ × RTree) × List ℕ) eI rvBits := sbEndP r (sbE₁P r d) (sbPP r d)
/-- The re-rooted tree of the right end. -/
def sbVyP : Program I ((ℕ × RTree) × List ℕ) eI rvBits := sbEndP r (sbE₂P r d) (sbQP r d)
/-- The stretch `I`. -/
def sbIP : Program I (List (Bool × RTree)) eI (listBitEncoding hangBits) := stretchOfP r (sbE₁P r d)
/-- The stretch `J`. -/
def sbJP : Program I (List (Bool × RTree)) eI (listBitEncoding hangBits) := stretchOfP r (sbE₂P r d)

/-- The node of the string of `I`. -/
def sbSI1P : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  strNodeP (lengthProgram (programP r)) (stretchContourP (sbIP r d))
/-- The program with the string of `I`. -/
def sbSI2P : Program I WordProgram eI programBits :=
  appP (programP r) (strNodesAllP (lengthProgram (programP r)) (stretchContourP (sbIP r d)))

/-- The trees of `J I`. -/
def sbJIP : Program I (List (Bool × RTree)) eI (listBitEncoding hangBits) := appP (sbJP r d) (sbIP r d)

/-- The nodes of the strings of the trees of the left side. -/
def sbSL1P : Program I (List (Option ℕ)) eI (listBitEncoding (optionBitEncoding NB)) :=
  leftOutP (lengthProgram (sbSI2P r d)) (leftContoursP (sbJIP r d))
/-- The program with the strings of the trees of the left side. -/
def sbSL2P : Program I WordProgram eI programBits :=
  leftProgP (lengthProgram (sbSI2P r d)) (leftContoursP (sbJIP r d)) (sbSI2P r d)

/-- The items of the string of all the trees of the left side. -/
def sbLLItemsP : Program I (List (ℕ × Bool)) eI itemsBits :=
  flatMapWithProgram (sbSL1P r d) (ifProgram ((optionIsSome NB).comp (entProgram _))
    (singleProgram (((optionGetD NB 0).comp (entProgram _)).fanout (constant _ BB false))) (constant _ itemsBits []))

/-- The node of the string of all the trees of the left side. -/
def sbSLL1P : Program I (Option ℕ) eI (optionBitEncoding NB) := strNodeP (lengthProgram (sbSL2P r d)) (sbLLItemsP r d)
/-- The program with the string of all the trees of the left side. -/
def sbSLL2P : Program I WordProgram eI programBits :=
  appP (sbSL2P r d) (strNodesAllP (lengthProgram (sbSL2P r d)) (sbLLItemsP r d))

/-- Twice the bound of the keys. -/
def sb2bP : Program I ℕ eI NB := addP (keyBoundP r) (keyBoundP r)

/-- The graft at `P_x`. -/
def sbXgP : Program I RTree eI rtreeBits := xgRP (sb2bP r) (sbSI1P r d) (sbJIP r d)

/-- The keys of the graft at `Q_y`. -/
def sbYgKeysP : Program I (List ℕ) eI LNB :=
  mapWithProgram (enumProgram (sbSL1P r d)) (addP (addP (inProgram (sb2bP r)) (natProgram 1))
    ((projectFirst NB (optionBitEncoding NB)).comp (entProgram _)))

/-- The graft at `Q_y`. -/
def sbYgP : Program I RTree eI rtreeBits := ygRP (sbJIP r d) (sbYgKeysP r d) (sbSL1P r d)

/-- The normal form of the tree of the left end with the graft at `P_x` in place of its corner. -/
def sbNxP : Program I (RTree × NormS × List NormStep) eI normOutBits :=
  normTreeP.comp ((substCornerP.comp ((((projectSecond NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp
    (sbVxP r d))).fanout (sbCnameP r (sbPP r d))).fanout (sbXgP r d))).fanout
    ((sbSLL2P r d).fanout (addP (addP (sb2bP r) (natProgram 1)) (lengthProgram (sbSL1P r d)))))

/-- The normal form of the tree of the right end with the graft at `Q_y` in place of its corner. -/
def sbNyP : Program I (RTree × NormS × List NormStep) eI normOutBits :=
  normTreeP.comp ((substCornerP.comp ((((projectSecond NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp
    (sbVyP r d))).fanout (sbCnameP r (sbQP r d))).fanout (sbYgP r d))).fanout
    ((projectFirst normSBits _).comp ((projectSecond rtreeBits _).comp (sbNxP r d))))

/-! ## The machines compute the parts -/

variable (i : I) (hs : (r.run i).graph.count ≤ (r.run i).graph.left.length + 1)
include hs

theorem sbVxP_run : (sbVxP r d).run i = ((r.run i).sbParts (d.run i)).vx := by
  rw [sbVxP, sbEndP_run r _ _ i hs]
  simp [Record.sbParts]

theorem sbVyP_run : (sbVyP r d).run i = ((r.run i).sbParts (d.run i)).vy := by
  rw [sbVyP, sbEndP_run r _ _ i hs]
  simp [Record.sbParts]

omit hs in
theorem sbIP_run : (sbIP r d).run i = ((r.run i).sbParts (d.run i)).I := by
  simp [sbIP, Record.sbParts, Record.stretchOf]

omit hs in
theorem sbJP_run : (sbJP r d).run i = ((r.run i).sbParts (d.run i)).J := by
  simp [sbJP, Record.sbParts, Record.stretchOf]

omit hs in
theorem sbSI_run : ((sbSI1P r d).run i, (sbSI2P r d).run i) = ((r.run i).sbParts (d.run i)).sI := by
  have e : ((r.run i).sbParts (d.run i)).sI =
      stringNode (r.run i).program (stretchContour ((r.run i).sbParts (d.run i)).I) := rfl
  rw [e, stringNode, pushAll_eq, ← sbIP_run]
  simp [sbSI1P, sbSI2P, strNodeP_run, strNodesAllP_run]

omit hs in
theorem sbSL_run : ((sbSL1P r d).run i, (sbSL2P r d).run i) = ((r.run i).sbParts (d.run i)).sL := by
  have e : ((r.run i).sbParts (d.run i)).sL =
      leftNodes ((r.run i).sbParts (d.run i)).sI.2
        (((r.run i).sbParts (d.run i)).J ++ ((r.run i).sbParts (d.run i)).I) := rfl
  rw [e, leftNodes_eq, ← sbSI_run, ← sbIP_run, ← sbJP_run]
  simp [sbSL1P, sbSL2P, leftOutP_run, leftProgP_run, sbJIP]

omit hs in
theorem sbSLL_run : ((sbSLL1P r d).run i, (sbSLL2P r d).run i) = ((r.run i).sbParts (d.run i)).sLL := by
  have e : ((r.run i).sbParts (d.run i)).sLL =
      stringNode ((r.run i).sbParts (d.run i)).sL.2
        (((r.run i).sbParts (d.run i)).sL.1.filterMap id |>.map fun p => (p, false)) := rfl
  have hit : (sbLLItemsP r d).run i = (((sbSL1P r d).run i).filterMap id).map fun p => (p, false) := by
    rw [filterMap_id_map_eq]
    simp only [sbLLItemsP, flatMapWithProgram_run, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run,
      entProgram_run, singleProgram_run, Program.fanout_run, optionGetD_run, constant_run]
    congr 1; funext o; cases o <;> rfl
  rw [e, stringNode, pushAll_eq, ← sbSL_run]
  simp only [sbSLL1P, sbSLL2P, strNodeP_run, strNodesAllP_run, appP_run, lengthProgram_run, hit]

omit hs in
theorem sbXgP_run : (sbXgP r d).run i = ((r.run i).sbParts (d.run i)).xg := by
  have e : ((r.run i).sbParts (d.run i)).xg = xgR (2 * (r.run i).sbKeyBound) ((r.run i).sbParts (d.run i)).sI.1
      (((r.run i).sbParts (d.run i)).J ++ ((r.run i).sbParts (d.run i)).I) := rfl
  rw [e, ← sbSI_run, ← sbIP_run, ← sbJP_run]
  simp only [sbXgP, xgRP_run, sb2bP, addP_run, keyBoundP_run, sbKeyBound_eq_keyBound, sbJIP, appP_run]
  congr 1; omega

omit hs in
theorem sbYgP_run : (sbYgP r d).run i = ((r.run i).sbParts (d.run i)).yg := by
  have e : ((r.run i).sbParts (d.run i)).yg = ygR (((r.run i).sbParts (d.run i)).J ++ ((r.run i).sbParts (d.run i)).I)
      ((List.range ((r.run i).sbParts (d.run i)).sL.1.length).map fun j => 2 * (r.run i).sbKeyBound + 1 + j)
      ((r.run i).sbParts (d.run i)).sL.1 := rfl
  rw [e, ← sbSL_run, ← sbIP_run, ← sbJP_run, range_map_eq_mapIdx]
  simp only [sbYgP, ygRP_run, sbJIP, appP_run, sbYgKeysP, mapWithProgram_run, enumProgram_run, addP_run, inProgram_run, sb2bP,
    keyBoundP_run, natProgram_run, Program.comp_run, Function.comp_apply, entProgram_run, projectFirst_run,
    sbKeyBound_eq_keyBound]
  congr 1
  rw [mapIdx_eq_map_enum' (fun j (_ : Option ℕ) => 2 * (r.run i).keyBound + 1 + j)]
  apply List.map_congr_left
  intro x _
  omega

theorem sbNxP_run : (sbNxP r d).run i = ((r.run i).sbParts (d.run i)).nx := by
  have e : ((r.run i).sbParts (d.run i)).nx =
      (RTree.sbSubstCorner ((r.run i).graph.sbCname ((r.run i).graph.sbP (d.run i))) ((r.run i).sbParts (d.run i)).xg
        ((r.run i).sbParts (d.run i)).vx.1.2).norm
        (((r.run i).sbParts (d.run i)).sLL.2, 2 * (r.run i).sbKeyBound + 1 + ((r.run i).sbParts (d.run i)).sL.1.length) :=
    rfl
  rw [e, ← sbXgP_run, ← sbVxP_run r d i hs, ← sbSLL_run, ← sbSL_run]
  simp only [sbNxP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectSecond_run, projectFirst_run,
    sbCnameP_run, sbPP_run, substCornerP_run, normTreeP_run, addP_run, sb2bP, keyBoundP_run, natProgram_run, lengthProgram_run,
    sbKeyBound_eq_keyBound]
  congr 3
  omega

theorem sbNyP_run : (sbNyP r d).run i = ((r.run i).sbParts (d.run i)).ny := by
  have e : ((r.run i).sbParts (d.run i)).ny =
      (RTree.sbSubstCorner ((r.run i).graph.sbCname ((r.run i).graph.sbQ (d.run i))) ((r.run i).sbParts (d.run i)).yg
        ((r.run i).sbParts (d.run i)).vy.1.2).norm ((r.run i).sbParts (d.run i)).nx.2.1 := rfl
  rw [e, ← sbYgP_run, ← sbVyP_run r d i hs, ← sbNxP_run r d i hs]
  simp only [sbNyP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectSecond_run, projectFirst_run,
    sbCnameP_run, sbQP_run, substCornerP_run, normTreeP_run]

end Parts

end SymPlGH.Paper.Section14Record
