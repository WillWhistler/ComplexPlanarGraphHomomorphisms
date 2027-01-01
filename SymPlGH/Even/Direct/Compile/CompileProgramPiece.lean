module

public import SymPlGH.Even.Direct.Compile.CompileProgramDescentFold

/-!
# A cut of a decorated word program as a program

See Lemma 14.34. `pieceProgram` computes `DecoProgram.piece`: the lengths by one pass,
the descent by a fold over `|ps| + 1` copies of the program and its lengths, and the pushes in closed
form (`newNodes`, `finAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The code of the node pushed by a wrap. -/
def wrapCode (w : Wrap) (a : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  if w.1 = 0 then (2,w.2,a,0,false) else if w.1 = 1 then (2,a,w.2,0,false) else if w.1 = 2 then (3,a,0,0,false)
  else (4,w.2,a,0,false)

/-- The wrap code is the code of the wrap node. -/
theorem wrapCode_eq (w : Wrap) (a : ℕ) : wrapCode w a = decoNodeCode (wrapNode w a) := by
  unfold wrapCode wrapNode
  split_ifs <;> rfl

/-- The bit encoding of a piece result. -/
abbrev pRB : BitEncoding PRes := prodBitEncoding BB (prodBitEncoding NB (listBitEncoding WrapB))
/-- The bit encoding of a cut context. -/
abbrev FCtxB : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- `((j, w), (L, nb, base)) ↦` the code of the `j`-th pushed wrap node. -/
def wrapEntryProgram : Program ((ℕ × Wrap) × (ℕ × ℕ × ℕ)) (ℕ × ℕ × ℕ × ℕ × Bool)
    (prodBitEncoding (prodBitEncoding NB WrapB) FCtxB) dCB :=
  let I := prodBitEncoding (prodBitEncoding NB WrapB) FCtxB
  let j : Program _ ℕ I NB := (projectFirst NB WrapB).comp (projectFirst _ _)
  let t : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB WrapB).comp (projectFirst _ _))
  let b : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB WrapB).comp (projectFirst _ _))
  let L : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let nb : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let base : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let a : Program _ ℕ I NB := ifProgram (eqP j (constant I NB 0)) base
    (subtract.comp ((add.comp ((add.comp (L.fanout nb)).fanout j)).fanout (constant I NB 1)))
  let code (x y z : Program _ ℕ I NB) : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    x.fanout (y.fanout (z.fanout ((constant I NB 0).fanout (constant I BB false))))
  ifProgram (eqP t (constant I NB 0)) (code (constant I NB 2) b a)
    (ifProgram (eqP t (constant I NB 1)) (code (constant I NB 2) a b)
      (ifProgram (eqP t (constant I NB 2)) (code (constant I NB 3) a (constant I NB 0))
        (code (constant I NB 4) b a)))

/-- Running the program `wrapEntryProgram` on `((j,w),(L,nb,base))` returns `wrapCode w (if j = 0
then base else L + nb + j - 1)`. -/
theorem wrapEntryProgram_run (j : ℕ) (w : Wrap) (L nb base : ℕ) :
    wrapEntryProgram.run ((j,w),(L,nb,base)) = wrapCode w (if j = 0 then base else L + nb + j - 1) := by
  simp only [wrapEntryProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    eqP_run, constant_run, subtract_run, add_run]
  unfold wrapCode
  by_cases hj : j = 0 <;> by_cases h0 : w.1 = 0 <;> by_cases h1 : w.1 = 1 <;> by_cases h2 : w.1 = 2 <;>
    simp [h0, h1, h2, hj]

/-- The codes of the nodes pushed by a cut, input `(ps, r)`. -/
def newCodesProgram : Program (DecoProgram × PRes) (List (ℕ × ℕ × ℕ × ℕ × Bool)) (prodBitEncoding decoProgramBits pRB)
    (listBitEncoding dCB) :=
  let I := prodBitEncoding decoProgramBits pRB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let e : Program _ Bool I BB := (projectFirst BB _).comp (projectSecond _ _)
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond BB _).comp (projectSecond _ _))
  let ws : Program _ (List Wrap) I (listBitEncoding WrapB) :=
    (projectSecond NB _).comp ((projectSecond BB _).comp (projectSecond _ _))
  let L : Program _ ℕ I NB := (lengthFramedList decoNodeBits).comp ps
  let nb : Program _ ℕ I NB := ifProgram e (constant I NB 1) (constant I NB 0)
  let base : Program _ ℕ I NB := ifProgram e L a
  let bottom : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    ifProgram e (constant I _ [(0,0,0,0,false)]) (constant I _ [])
  let wraps : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    (mapFramedList wrapEntryProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB WrapB) FCtxB).comp
      (((enumerateFramedList WrapB).comp ((reverseFramedList WrapB).comp ws)).fanout (L.fanout (nb.fanout base))))
  (appendFramedList dCB).comp (bottom.fanout wraps)

/-- Running the program `newCodesProgram` on `(ps,r)` returns `(newNodes ps r).map decoNodeCode`. -/
theorem newCodesProgram_run (ps : DecoProgram) (r : PRes) :
    newCodesProgram.run (ps,r) = (newNodes ps r).map decoNodeCode := by
  obtain ⟨e,a,ws⟩ := r
  simp only [newCodesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, ifProgram_run, constant_run, lengthFramedList_run, mapFramedList_run, enumerateFramedList_run,
    attachRetainedToFramedList_run, reverseFramedList_run, List.map_map, Function.comp_def]
  unfold newNodes nbot baseAddr
  rw [List.map_append]
  congr 1
  · cases e <;> rfl
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_reverse]
      rw [wrapEntryProgram_run, wrapCode_eq]
      rfl

/-- The pushed nodes of a cut (the same bits as their codes). -/
def newNodesProgram : Program (DecoProgram × PRes) (List DecoNode) (prodBitEncoding decoProgramBits pRB) decoProgramBits :=
  Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp newCodesProgram)
    (fun x => newNodes x.1 x.2) fun ⟨ps,r⟩ => by
      simp only [Program.comp_run, encodeAsBits_run, newCodesProgram_run]
      exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _

/-- **The pushes of a cut**, input `(ps, r)`. -/
def finishProgram : Program (DecoProgram × PRes) (DecoProgram × ℕ) (prodBitEncoding decoProgramBits pRB)
    (prodBitEncoding decoProgramBits NB) :=
  let I := prodBitEncoding decoProgramBits pRB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let e : Program _ Bool I BB := (projectFirst BB _).comp (projectSecond _ _)
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond BB _).comp (projectSecond _ _))
  let ws : Program _ (List Wrap) I (listBitEncoding WrapB) :=
    (projectSecond NB _).comp ((projectSecond BB _).comp (projectSecond _ _))
  let L : Program _ ℕ I NB := (lengthFramedList decoNodeBits).comp ps
  let nb : Program _ ℕ I NB := ifProgram e (constant I NB 1) (constant I NB 0)
  let base : Program _ ℕ I NB := ifProgram e L a
  let m : Program _ ℕ I NB := (lengthFramedList WrapB).comp ws
  ((appendFramedList decoNodeBits).comp (ps.fanout newNodesProgram)).fanout
    (ifProgram (eqP m (constant I NB 0)) base (subtract.comp ((add.comp ((add.comp (L.fanout nb)).fanout m)).fanout
      (constant I NB 1))))

/-- Running the program `finishProgram` on `(ps,r)` returns `finish ps r`. -/
theorem finishProgram_run (ps : DecoProgram) (r : PRes) : finishProgram.run (ps,r) = finish ps r := by
  obtain ⟨e,a,ws⟩ := r
  rw [finish_eq]
  simp only [finishProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, ifProgram_run, eqP_run, constant_run, lengthFramedList_run, subtract_run, add_run]
  unfold finAddr nbot baseAddr
  refine Prod.ext rfl ?_
  cases ws <;> cases e <;> simp

/-- The outcome of a descent state. -/
def dresultProgram : Program DState PRes DSB pRB :=
  let done : Program _ Bool DSB BB := projectFirst BB _
  let sr : Program _ (Bool × ℕ) DSB (prodBitEncoding BB NB) := (projectFirst _ _).comp (projectSecond BB _)
  let cur : Program _ (ℕ × ℕ × Bool) DSB curB := (projectFirst curB _).comp ((projectSecond _ _).comp (projectSecond BB _))
  let acc : Program _ (List Wrap) DSB (listBitEncoding WrapB) :=
    (projectSecond curB _).comp ((projectSecond _ _).comp (projectSecond BB _))
  ifProgram done (((projectFirst BB NB).comp sr).fanout (((projectSecond BB NB).comp sr).fanout acc))
    ((constant DSB BB false).fanout (((projectFirst NB _).comp cur).fanout acc))

/-- Running the program `dresultProgram` on `st` returns `dresult st`. -/
theorem dresultProgram_run (st : DState) : dresultProgram.run st = dresult st := by
  obtain ⟨d,⟨e,a⟩,⟨i,k,fr⟩,acc⟩ := st
  cases d <;> simp [dresultProgram, dresult, constant_run, projectFirst_run, projectSecond_run]

/-- The bit encoding of the input of the piece writer. -/
abbrev pInB : BitEncoding (DecoProgram × (ℕ × ℕ × Bool)) := prodBitEncoding decoProgramBits curB

/-- **A cut of a decorated program** (`DecoProgram.piece`), input `(ps, (i, k, front))`. -/
def pieceProgram : Program (DecoProgram × (ℕ × ℕ × Bool)) (DecoProgram × ℕ) pInB (prodBitEncoding decoProgramBits NB) :=
  let I := pInB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let cur : Program _ (ℕ × ℕ × Bool) I curB := projectSecond _ _
  let lens : Program _ (List ℕ) I LNB := lensProgram.comp ps
  let markers : Program _ (List Unit) I (listBitEncoding unitBitEncoding) :=
    (mapFramedList (constant decoNodeBits unitBitEncoding ())).comp
      ((appendFramedList decoNodeBits).comp (ps.fanout (constant I decoProgramBits [DecoNode.empty])))
  let entries : Program _ (List (DecoProgram × List ℕ)) I (listBitEncoding PLB) :=
    (repeatFramedListByMarkers PLB).comp (((singletonFramedList PLB).comp (ps.fanout lens)).fanout markers)
  let init : Program _ DState I DSB :=
    (constant I BB false).fanout ((constant I (prodBitEncoding BB NB) (false,0)).fanout
      (cur.fanout (constant I (listBitEncoding WrapB) [])))
  finishProgram.comp (ps.fanout (dresultProgram.comp (descentFold.comp (init.fanout entries))))

/-- Running the program `pieceProgram` on `(ps,(i,k,front))` returns `piece ps i k front`. -/
theorem pieceProgram_run (ps : DecoProgram) (i k : ℕ) (front : Bool) :
    pieceProgram.run (ps,(i,k,front)) = piece ps i k front := by
  have rep : (List.replicate ((ps ++ [DecoNode.empty]).map fun _ => ()).length [(ps,lensOf ps)]).flatten =
      List.replicate (ps.length + 1) (ps,lensOf ps) := by simp
  have hl : (fun j => (lensOf ps).getD j 0) = len ps := funext (lensOf_getD ps)
  simp only [pieceProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lensProgram_run, appendFramedList_run, mapFramedList_run, constant_run_fun, constant_run, singletonFramedList_run,
    repeatFramedListByMarkers_run, List.map_const', List.length_replicate]
  rw [List.length_map] at rep
  rw [rep, descentFold_run, dresultProgram_run, hl, dresult_dfold, finishProgram_run,
    piece_eq_finish ps (ps.length + 1) i k front (by omega) (by omega)]
  simp

end SymPlGH.Record.Direct.CompileProg
