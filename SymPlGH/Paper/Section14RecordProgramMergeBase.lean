module

public import SymPlGH.Paper.Section14RecordProgramMergeTreesP
public import SymPlGH.Paper.Section14RecordProgramLeafOpParts

/-!
# The record after the merge, contents kept, by a machine (proof of Theorem 14.10, `The diagram`)

`mgBaseP` computes `Record.mgBase` on every record of the shape of the run (`mgBaseP_run`): the dart code `wbCode`
(`wbCodeP`), the trees of the two vertices without the chains of the deleted corners (`mgVertexP`), the stretches and
faces on the surviving darts renumbered, the disk removed and the entry beyond merged (`mgFaceBP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run memP memP_run idxOfProgram idxOfProgram_run enumProgram enumProgram_run takeP takeP_run dropP dropP_run lookupDP
  lookupDP_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run subP subP_run notP notP_run)

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)

/-- The dart of the deleted `P`: `L⁻¹ (L⁻¹ i)`. -/
def mgKzP : Program I ℕ eI NB := lpreP r (lpreP r i)
/-- The dart of the deleted `Q`: `L⁻¹ (R i)`. -/
def mgKbP : Program I ℕ eI NB := lpreP r (RP (graphP r) i)

theorem mgKzP_run (j : I) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (mgKzP r i).run j = (r.run j).graph.mgKz (i.run j) := by
  simp only [mgKzP, lpreP_run r _ j h, DartCode.mgKz]; rfl

theorem mgKbP_run (j : I) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (mgKbP r i).run j = (r.run j).graph.mgKb (i.run j) := by
  simp only [mgKbP, lpreP_run r _ j h, RP_run, graphP_run, DartCode.mgKb]; rfl

/-- The tree of the vertex of `i`. -/
def mgTreeXP : Program I RTree eI rtreeBits := lookupDP i (vertexTreesP r) (constant _ rtreeBits (.equality .nil))

theorem lookup_eq_find? (l : List (ℕ × RTree)) (x : ℕ) :
    ((l.find? fun v => decide (v.1 = x)).map Prod.snd) = l.lookup x := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨a, b⟩ := v
    by_cases h : a = x
    · subst h
      rw [List.find?_cons]
      simp only [decide_true]
      rw [List.lookup, beq_self_eq_true]
      rfl
    · have hb : (x == a) = false := beq_false_of_ne (Ne.symm h)
      rw [List.find?_cons, List.lookup, hb]
      simp only [h, decide_false]
      exact ih

@[simp] theorem mgTreeXP_run (j : I) : (mgTreeXP r i).run j = (r.run j).mgTreeX (i.run j) := by
  simp [mgTreeXP, Record.mgTreeX, lookup_eq_find?]

/-- The face of a dart. -/
def faceIdxP (x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  idxOfProgram (natProgram 1) (mapWithProgram (facesP r) (ifProgram (memP (inProgram x) (faceDartsP (entProgram faceBits))) (natProgram 1) (natProgram 0)))

@[simp] theorem faceIdxP_run (x : Program I ℕ eI NB) (j : I) : (faceIdxP r x).run j = (r.run j).faceIdx (x.run j) := by
  rw [Record.faceIdx, findIdx_eq_idxOf_ones]
  simp only [faceIdxP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, memP_run, inProgram_run, entProgram_run, faceDartsP_run]
  congr 1

end Parts

section Lists

variable {J : Type} {eJ : BitEncoding J}

/-- A list with one entry replaced. -/
def mbSetAtP {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA)) (n : Program J ℕ eJ NB)
    (a : Program J A eJ eA) : Program J (List A) eJ (listBitEncoding eA) :=
  mapWithProgram (enumProgram l) (ifProgram (eqP ((projectFirst NB eA).comp (entProgram _)) (inProgram n)) (inProgram a)
    ((projectSecond NB eA).comp (entProgram _)))

theorem mbSetAtP_run {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA))
    (n : Program J ℕ eJ NB) (a : Program J A eJ eA) (j : J) :
    (mbSetAtP l n a).run j = (l.run j).set (n.run j) (a.run j) := by
  apply List.ext_getElem (by simp [mbSetAtP])
  intro k h₁ h₂
  simp only [mbSetAtP, mapWithProgram_run, enumProgram_run, List.getElem_map, List.getElem_mapIdx, ifProgram_run, eqP_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, entProgram_run, inProgram_run, projectSecond_run,
    List.getElem_set]
  by_cases hk : k = n.run j
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- A list with one entry changed by a machine. -/
def mbModifyAtP {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA)) (n : Program J ℕ eJ NB)
    (g : Program (A × J) A (prodBitEncoding eA eJ) eA) : Program J (List A) eJ (listBitEncoding eA) :=
  mapWithProgram (enumProgram l) (ifProgram (eqP ((projectFirst NB eA).comp (entProgram _)) (inProgram n))
    (g.comp (((projectSecond NB eA).comp (entProgram _)).fanout (projectSecond _ eJ))) ((projectSecond NB eA).comp (entProgram _)))

theorem mbModifyAtP_run {A : Type} {eA : BitEncoding A} (l : Program J (List A) eJ (listBitEncoding eA))
    (n : Program J ℕ eJ NB) (g : Program (A × J) A (prodBitEncoding eA eJ) eA) (j : J) :
    (mbModifyAtP l n g).run j = (l.run j).modify (n.run j) fun a => g.run (a, j) := by
  apply List.ext_getElem (by simp [mbModifyAtP])
  intro k h₁ h₂
  simp only [mbModifyAtP, mapWithProgram_run, enumProgram_run, List.getElem_map, List.getElem_mapIdx, ifProgram_run, eqP_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, entProgram_run, inProgram_run, projectSecond_run,
    Program.fanout_run, List.getElem_modify]
  by_cases hk : k = n.run j
  · subst hk; simp
  · simp [hk, Ne.symm hk]

end Lists

/-! ## The parts of the merge -/

section Base

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (ρ : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding chainEntryBits))

/-- The items of the stretch on the edge of a dart (`Record.stretchItems`). -/
def mbStretchItemsP (x : Program I ℕ eI NB) : Program I (List RItem) eI (listBitEncoding ritemBits) :=
  flatMapWithProgram (stretchOfP r x) (ritemsP.comp (hgTreeP (entProgram hangBits)))

@[simp] theorem mbStretchItemsP_run (x : Program I ℕ eI NB) (j : I) :
    (mbStretchItemsP r x).run j = (r.run j).stretchItems (x.run j) := by
  simp [mbStretchItemsP, Record.stretchItems, Record.stretchOf, ritemsP_run, hgTreeP_run]

/-- The name of the corner at a dart. -/
def mbCnameP (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP x (cornerNamesListP r) 0

@[simp] theorem mbCnameP_run (x : Program I ℕ eI NB) (j : I) :
    (mbCnameP r x).run j = (r.run j).graph.cornerNames.getD (x.run j) 0 := by simp [mbCnameP]

/-- **The tree of a vertex after the merge** (`Record.mgVertex`), roots not yet renumbered. -/
def mgVertexP {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (i : Program K ℕ eK NB)
    (ρ : Program K (Option (ℕ × ℕ × Bool)) eK (optionBitEncoding chainEntryBits))
    (v : Program K (ℕ × RTree) eK vtreeBits) : Program K (ℕ × RTree) eK vtreeBits :=
  let v1 := (projectFirst NB rtreeBits).comp v
  let v2 := (projectSecond NB rtreeBits).comp v
  ifProgram (eqP v1 i) ((mgKzP r i).fanout (dropAtP ((optionIsSome _).comp ρ) (mbCnameP r (mgKzP r i)) v2))
    (ifProgram (eqP v1 (FP (graphP r) i)) ((mgKbP r i).fanout (dropAtP (constant _ BB false) (mbCnameP r (mgKbP r i)) v2))
      v)

theorem mgVertexP_run {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (i : Program K ℕ eK NB)
    (ρ : Program K (Option (ℕ × ℕ × Bool)) eK (optionBitEncoding chainEntryBits))
    (v : Program K (ℕ × RTree) eK vtreeBits) (k : K)
    (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (mgVertexP r i ρ v).run k = (r.run k).mgVertex (i.run k) (ρ.run k) (v.run k) := by
  unfold Record.mgVertex
  simp only [mgVertexP, ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply, projectFirst_run, FP_run,
    graphP_run, Program.fanout_run, mgKzP_run r i k h, mgKbP_run r i k h, dropAtP_run, optionIsSome_run,
    mbCnameP_run, projectSecond_run, constant_run, Record.mgKzN, Record.mgKbN]
  by_cases h1 : (v.run k).1 = i.run k <;> by_cases h2 : (v.run k).1 = (r.run k).graph.F (i.run k) <;> simp [h1, h2]

/-- **The entry beyond the stem after the merge** (`mergeEntry`). -/
def mergeEntryP {K : Type} {eK : BitEncoding K} (n₀ : Program K ℕ eK NB)
    (ρ : Program K (Option (ℕ × ℕ × Bool)) eK (optionBitEncoding chainEntryBits)) (hasP : Program K Bool eK BB)
    (en : Program K (List RItem) eK (listBitEncoding ritemBits)) : Program K (List RItem) eK (listBitEncoding ritemBits) :=
  let x := (optionGetD chainEntryBits (0, 0, false)).comp ρ
  appP (appP (takeP n₀ en)
      (ifProgram ((optionIsSome _).comp ρ) (singleProgram (ritemP ((projectFirst NB _).comp x) (constant _ _ (some false))
        ((projectFirst NB BB).comp ((projectSecond NB _).comp x)))) (constant _ _ [])))
    (dropP (ifProgram hasP (natProgram 1) (natProgram 0)) (dropP n₀ en))

theorem mergeEntryP_run {K : Type} {eK : BitEncoding K} (n₀ : Program K ℕ eK NB)
    (ρ : Program K (Option (ℕ × ℕ × Bool)) eK (optionBitEncoding chainEntryBits)) (hasP : Program K Bool eK BB)
    (en : Program K (List RItem) eK (listBitEncoding ritemBits)) (k : K) :
    (mergeEntryP n₀ ρ hasP en).run k = mergeEntry (n₀.run k) (ρ.run k) (hasP.run k) (en.run k) := by
  unfold mergeEntry rootItems
  simp only [mergeEntryP, appP_run, takeP_run, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run,
    singleProgram_run, ritemP_run, projectFirst_run, optionGetD_run, constant_run, projectSecond_run, dropP_run, natProgram_run]
  rcases ρ.run k with _ | ⟨a, b, c⟩ <;> cases hasP.run k <;> simp

/-- **The face beyond the stem after the merge** (`Record.mgFaceB`). -/
def mgFaceBP {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (i : Program K ℕ eK NB)
    (ρ : Program K (Option (ℕ × ℕ × Bool)) eK (optionBitEncoding chainEntryBits))
    (f : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits) : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits :=
  (faceDartsP f).fanout ((mbModifyAtP (faceEntriesP f) (idxOfProgram (mgKzP r i) (faceDartsP f))
      (mergeEntryP (lengthProgram (inProgram (mbStretchItemsP r (RP (graphP r) (mgKzP r i))))) (inProgram ρ)
        ((optionIsSome NB).comp (inProgram (pKeyP ((optionIsSome _).comp ρ) (mbCnameP r (mgKzP r i)) (mgTreeXP r i))))
        (entProgram _))).fanout (faceContentP f))

theorem mgFaceBP_run {K : Type} {eK : BitEncoding K} (r : Program K Record eK recordData) (i : Program K ℕ eK NB)
    (ρ : Program K (Option (ℕ × ℕ × Bool)) eK (optionBitEncoding chainEntryBits))
    (f : Program K (List ℕ × List (List RItem) × ℕ) eK faceBits) (k : K)
    (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (mgFaceBP r i ρ f).run k = (r.run k).mgFaceB (i.run k) (ρ.run k) (f.run k) := by
  unfold Record.mgFaceB
  simp only [mgFaceBP, Program.fanout_run, faceDartsP_run, mbModifyAtP_run, faceEntriesP_run, idxOfProgram_run,
    mgKzP_run r i k h, faceContentP_run]
  congr 2
  refine congrArg _ (funext fun en => ?_)
  rw [mergeEntryP_run]
  simp only [lengthProgram_run, inProgram_run, mbStretchItemsP_run, RP_run, graphP_run, mgKzP_run r i k h, entProgram_run,
    Program.comp_run, Function.comp_apply, optionIsSome_run, pKeyP_run, mbCnameP_run, mgTreeXP_run, Record.mgKzN]

/-- The lists of a dart code. -/
def dcRightP {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) : Program K (List ℕ) eK LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP g)))
def dcShoreP {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) :
    Program K (List Bool) eK (listBitEncoding BB) :=
  (projectFirst (listBitEncoding BB) _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond NB _).comp (dartFieldsP g))))
def dcShadedP {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) :
    Program K (List Bool) eK (listBitEncoding BB) :=
  (projectFirst (listBitEncoding BB) LNB).comp ((projectSecond (listBitEncoding BB) _).comp
    ((projectSecond LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP g)))))
def dcCornersP {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) : Program K (List ℕ) eK LNB :=
  (projectSecond (listBitEncoding BB) LNB).comp ((projectSecond (listBitEncoding BB) _).comp
    ((projectSecond LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP g)))))

@[simp] theorem dcRightP_run {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) (k : K) :
    (dcRightP g).run k = (g.run k).right := rfl
@[simp] theorem dcShoreP_run {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) (k : K) :
    (dcShoreP g).run k = (g.run k).shore := rfl
@[simp] theorem dcShadedP_run {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) (k : K) :
    (dcShadedP g).run k = (g.run k).shaded := rfl
@[simp] theorem dcCornersP_run {K : Type} {eK : BitEncoding K} (g : Program K DartCode eK dartBits) (k : K) :
    (dcCornersP g).run k = (g.run k).cornerNames := rfl

/-- **The dart code after the merge** (`wbCode`). -/
def wbCodeP : Program I DartCode eI dartBits :=
  let u := ubCodeP r i
  dartP (countP u) (leftP u) (dcRightP u) (dcShoreP u) (dcShadedP u)
    (mbSetAtP (mbSetAtP (dcCornersP u) (ubRankP r i (mgKbP r i)) (mbCnameP r (FP (graphP r) i)))
      (ubRankP r i (mgKzP r i)) (mbCnameP r i))

theorem wbCodeP_run (k : I) (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (wbCodeP r i).run k = wbCode (r.run k).graph (i.run k) := by
  simp only [wbCodeP, dartP_run, countP_run, leftP_run, dcRightP_run, dcShoreP_run, dcShadedP_run, mbSetAtP_run,
    dcCornersP_run, ubRankP_run, mgKbP_run r i k h, mbCnameP_run, FP_run, graphP_run, mgKzP_run r i k h,
    ubCodeP_run r i k h, wbCode, DartCode.mgKb, DartCode.mgKz]

/-- **The record after the merge, contents kept** (`Record.mgBase`). -/
def mgBaseP : Program I Record eI recordData :=
  let v : Program ((ℕ × RTree) × I) (ℕ × RTree) (prodBitEncoding vtreeBits eI) vtreeBits := entProgram _
  let mv := mgVertexP (inProgram r) (inProgram i) (inProgram ρ) v
  let st : Program ((ℕ × List (Bool × RTree)) × I) (ℕ × List (Bool × RTree)) (prodBitEncoding stretchBits eI)
    stretchBits := entProgram _
  let fc : Program ((List ℕ × List (List RItem) × ℕ) × I) (List ℕ × List (List RItem) × ℕ)
    (prodBitEncoding faceBits eI) faceBits := entProgram _
  recordP (wbCodeP r i)
    (mapWithProgram (vertexTreesP r) ((ubRankP (inProgram r) (inProgram i) ((projectFirst NB rtreeBits).comp mv)).fanout
      ((projectSecond NB rtreeBits).comp mv)))
    (mapWithProgram (SymPlGH.Record.Direct.CoreProg.filterWithProgram (stretchesP r)
        (ubKeepP (inProgram r) (inProgram i) ((projectFirst NB _).comp st)))
      ((ubRankP (inProgram r) (inProgram i) ((projectFirst NB _).comp st)).fanout ((projectSecond NB _).comp st)))
    (mapWithProgram (appP (takeP (faceIdxP r i) (mbModifyAtP (facesP r) (faceIdxP r (mgKzP r i)) (mgFaceBP (inProgram r) (inProgram i)
        (inProgram ρ) (entProgram faceBits))))
        (dropP (addP (faceIdxP r i) (natProgram 1)) (mbModifyAtP (facesP r) (faceIdxP r (mgKzP r i)) (mgFaceBP (inProgram r)
          (inProgram i) (inProgram ρ) (entProgram faceBits)))))
      ((mapWithProgram (faceDartsP fc) (ubRankP (inProgram (inProgram r)) (inProgram (inProgram i)) (entProgram NB))).fanout
        ((faceEntriesP fc).fanout (faceContentP fc))))
    (programP r) (exprsP r) (formsP r) (subP (qP r) (natProgram 1))

theorem mgBaseP_run (k : I) (h : (r.run k).graph.count ≤ (r.run k).graph.left.length + 1) :
    (mgBaseP r i ρ).run k = (r.run k).mgBase (i.run k) (ρ.run k) := by
  unfold Record.mgBase
  simp only [mgBaseP, recordP_run, wbCodeP_run r i k h, programP_run, exprsP_run, formsP_run, qProgram_run, subP_run,
    natProgram_run]
  congr 1
  · simp only [mapWithProgram_run, vertexTreesP_run]
    apply List.map_congr_left; intro v _
    simp only [Program.fanout_run, ubRankP_run, inProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      projectSecond_run, mgVertexP_run (inProgram r) (inProgram i) (inProgram ρ) (entProgram vtreeBits) (v, k) h, entProgram_run]
  · simp only [mapWithProgram_run, SymPlGH.Record.Direct.CoreProg.filterWithProgram_run, stretchesP_run, ubKeepP_run,
      inProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run, entProgram_run, Program.fanout_run, ubRankP_run,
      projectSecond_run]
  · rw [List.eraseIdx_eq_take_drop_succ]
    simp only [mapWithProgram_run, appP_run, takeP_run, dropP_run, addP_run, natProgram_run, faceIdxP_run, mbModifyAtP_run,
      facesP_run, mgKzP_run r i k h]
    have hf : (fun a => (mgFaceBP (inProgram r) (inProgram i) (inProgram ρ) (entProgram faceBits)).run (a, k)) =
        (r.run k).mgFaceB (i.run k) (ρ.run k) := by
      funext a; rw [mgFaceBP_run _ _ _ _ (a, k) h]; rfl
    rw [hf]
    apply List.map_congr_left; intro f _
    simp [renumberFace, faceDartsP_run, faceEntriesP_run, faceContentP_run]

end Base

end SymPlGH.Paper.Section14Record
