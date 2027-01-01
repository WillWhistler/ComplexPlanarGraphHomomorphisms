module

public import SymPlGH.Even.Direct.Compile.CompileProgramCutStart

/-!
# The program of the cuts at the strand starts

See Lemma 14.34. The cuts at all strand starts (`cutStarts`) are a threaded fold of the
cut at one start (`cutStepProgram`). After `j` starts the depth bound has grown by at most `3j` and
the program by at most `j (4 (H + 3j) + 12)` nodes, every number having at most `16 n² + 40 n + 40` bits,
so the state is bounded by a polynomial of degree four in the size `n` of the input
(`cuts_prefixBound`). `cutsProgram` is the program the compilation takes for the cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The bit encoding of the cut state. -/
abbrev cStB : BitEncoding (DecoProgram × List (ℕ × ℕ × ℕ)) := cutOutB
/-- The bit encoding of a cut entry. -/
abbrev cEntB : BitEncoding (StrandStart × (ℕ × List (ℕ × ℕ))) := prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB tableB)

/-- `((ps, a), z) ↦ pushCopy ps z a`. -/
def pushCopyProgram : Program ((DecoProgram × ℕ) × ℕ) (DecoProgram × ℕ)
    (prodBitEncoding (prodBitEncoding decoProgramBits NB) NB) (prodBitEncoding decoProgramBits NB) :=
  let I := prodBitEncoding (prodBitEncoding decoProgramBits NB) NB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := (projectSecond decoProgramBits NB).comp (projectFirst _ _)
  let z : Program _ ℕ I NB := projectSecond _ _
  let codes : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    (singletonFramedList dCB).comp ((constant I NB 2).fanout (a.fanout (z.fanout ((constant I NB 0).fanout (constant I BB false)))))
  let node : Program _ DecoProgram I decoProgramBits :=
    Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
      (fun x => [DecoNode.cat x.1.2 x.2]) fun x => by
        simp only [Program.comp_run, encodeAsBits_run]
        have : codes.run x = [DecoNode.cat x.1.2 x.2].map decoNodeCode := by
          simp [codes, constant_run, projectFirst_run, projectSecond_run, decoNodeCode, a, z]
        rw [this]
        exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _
  ((appendFramedList decoNodeBits).comp (ps.fanout node)).fanout ((lengthFramedList decoNodeBits).comp ps)

/-- Running the program `pushCopyProgram` on `((ps,a),z)` returns `pushCopy ps z a`. -/
theorem pushCopyProgram_run (ps : DecoProgram) (a z : ℕ) : pushCopyProgram.run ((ps,a),z) = pushCopy ps z a := by
  simp [pushCopyProgram, pushCopy, push, projectFirst_run, appendFramedList_run, lengthFramedList_run]

/-- **The cut at one strand start**, input `(ps, (z, A, k))`. -/
def cutStartProgram : Program (DecoProgram × (ℕ × ℕ × ℕ)) (DecoProgram × (ℕ × ℕ × ℕ))
    (prodBitEncoding decoProgramBits CodeB) (prodBitEncoding decoProgramBits CodeB) :=
  let I := prodBitEncoding decoProgramBits CodeB
  let pNB := prodBitEncoding decoProgramBits NB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let z : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let A : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let k : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let k1 : Program _ ℕ I NB := add.comp (k.fanout (constant I NB 1))
  let cutP (q : Program _ DecoProgram I decoProgramBits) (i kk : Program _ ℕ I NB) (fr : Bool) :
      Program _ (DecoProgram × ℕ) I pNB :=
    pieceProgram.comp (q.fanout (i.fanout (kk.fanout (constant I BB fr))))
  let copyP (r : Program _ (DecoProgram × ℕ) I pNB) : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp (r.fanout z)
  let p1 := cutP ps A k true
  let c1 := copyP p1
  let p2 := cutP ((projectFirst _ NB).comp c1) A k1 false
  let c2 := copyP p2
  let p3 := cutP ((projectFirst _ NB).comp c2) A k1 true
  let p4 := cutP ((projectFirst _ NB).comp p3) ((projectSecond _ NB).comp p3) k false
  let c3 := copyP p4
  ((projectFirst _ NB).comp c3).fanout (((projectSecond _ NB).comp c1).fanout
    (((projectSecond _ NB).comp c3).fanout ((projectSecond _ NB).comp c2)))

/-- Running the program `cutStartProgram` on `(ps,(z,A,k))` returns `cutStart z ps A k`. -/
theorem cutStartProgram_run (ps : DecoProgram) (z A k : ℕ) :
    cutStartProgram.run (ps,(z,A,k)) = cutStart z ps A k := by
  simp only [cutStartProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, add_run,
    constant_run, pieceProgram_run]
  rfl

/-- One step of the cuts. -/
def cutStepT (st : DecoProgram × List (ℕ × ℕ × ℕ)) (e : StrandStart × (ℕ × List (ℕ × ℕ))) :
    DecoProgram × List (ℕ × ℕ × ℕ) :=
  ((cutStart e.2.1 st.1 (tableAddr e.2.2 e.1.1) e.1.2).1,st.2 ++ [(cutStart e.2.1 st.1 (tableAddr e.2.2 e.1.1) e.1.2).2])

/-- **The cut at one strand start**, input `((ps, triples), (s, (z, table)))`. -/
def cutStepProgram : Program ((DecoProgram × List (ℕ × ℕ × ℕ)) × (StrandStart × (ℕ × List (ℕ × ℕ))))
    (DecoProgram × List (ℕ × ℕ × ℕ)) (prodBitEncoding cStB cEntB) cStB :=
  let I := prodBitEncoding cStB cEntB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp (projectFirst _ _)
  let acc : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CodeB) := (projectSecond _ _).comp (projectFirst _ _)
  let s : Program _ StrandStart I (prodBitEncoding NB NB) := (projectFirst _ _).comp (projectSecond _ _)
  let z : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond NB _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let A : Program _ ℕ I NB := tableAddrProgram.comp (((projectFirst NB NB).comp s).fanout tbl)
  let c : Program _ (DecoProgram × (ℕ × ℕ × ℕ)) I (prodBitEncoding decoProgramBits CodeB) :=
    cutStartProgram.comp (ps.fanout (z.fanout (A.fanout ((projectSecond NB NB).comp s))))
  ((projectFirst _ _).comp c).fanout ((appendFramedList CodeB).comp (acc.fanout
    ((singletonFramedList CodeB).comp ((projectSecond _ _).comp c))))

/-- Running the program `cutStepProgram` on `(st,e)` returns `cutStepT st e`. -/
theorem cutStepProgram_run (st : DecoProgram × List (ℕ × ℕ × ℕ)) (e : StrandStart × (ℕ × List (ℕ × ℕ))) :
    cutStepProgram.run (st,e) = cutStepT st e := by
  simp only [cutStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    tableAddrProgram_run, cutStartProgram_run, appendFramedList_run, singletonFramedList_run]
  rfl

/-- Folding the cut step over the strand starts gives the cut starts. -/
theorem cutStepT_fold (z : ℕ) (tbl : List (ℕ × ℕ)) : ∀ (sts : List StrandStart) (ps : DecoProgram) (acc : List (ℕ × ℕ × ℕ)),
    (sts.map fun s => (s,(z,tbl))).foldl cutStepT (ps,acc) =
      ((cutStarts z (tableAddr tbl) ps sts).1,acc ++ (cutStarts z (tableAddr tbl) ps sts).2)
  | [], ps, acc => by simp [cutStarts]
  | s :: sts, ps, acc => by
    rw [List.map_cons, List.foldl_cons]
    have e : cutStepT (ps,acc) (s,(z,tbl)) = ((cutStart z ps (tableAddr tbl s.1) s.2).1,
        acc ++ [(cutStart z ps (tableAddr tbl s.1) s.2).2]) := rfl
    rw [e]
    rw [cutStepT_fold z tbl sts]
    simp [cutStarts]

end SymPlGH.Record.Direct.CompileProg
