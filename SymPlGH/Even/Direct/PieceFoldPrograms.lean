module

public import SymPlGH.Algorithm.Bands.PieceFolds
public import SymPlGH.Even.Direct.CodedPiecePrograms
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Folds of piece operations as programs

See Lemma 14.34. The intervals removed from
coded pieces (`cutAllIv`), the codes set at points (`overrideAll`) and the refinement at points (`refineAll`) are
structured programs (`cutAllIvProgram`, `overrideAllProgram`, `refineAllProgram`): each piece is folded alone (`foldl_flatMap_eq`) by a
capped fold of the operation from the piece (`pieceFoldProgram`) with the cap `100 (n + 1)²`, `n` the bits of the piece with
the points. From one piece the parts stay inside it and at most two are added per point (`PieceFolds`), so every state
stays below the cap and the run is the fold, for every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands

section Folds

variable {B : Type} (eB : BitEncoding B) {Z : Type} {eZ : BitEncoding Z}

/-- **One step of a fold of a piece operation**, on a list of pieces: each piece replaced by its parts. -/
def flatStepProgram (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB)) :
    Program (List (CPiece B) × Z) (List (CPiece B)) (prodBitEncoding (cPsB eB) eZ) (cPsB eB) :=
  (flattenFramedList (CPB eB)).comp ((mapFramedList op).comp (attachRetainedToFramedList (CPB eB) eZ))

/-- Running the program `flatStepProgram eB op` on `(acc, z)` returns `acc.flatMap fun q => op.run (q,
z)`. -/
theorem flatStepProgram_run (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB))
    (acc : List (CPiece B)) (z : Z) : (flatStepProgram eB op).run (acc, z) = acc.flatMap fun q => op.run (q, z) := by
  simp only [flatStepProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map, List.flatMap_def]
  rfl

/-- The input of the fold from one piece: the cap `100 (n + 1)²`, the piece alone and the points. -/
def pieceFoldInput : Program (CPiece B × List Z) ((ℕ × List (CPiece B)) × List Z)
    (prodBitEncoding (CPB eB) (listBitEncoding eZ))
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (cPsB eB)) eZ) :=
  let I := prodBitEncoding (CPB eB) (listBitEncoding eZ)
  let cap : Program _ ℕ I unaryNatBitEncoding := physicalMonomialBudget I 100 2
  let init : Program _ (List (CPiece B)) I (cPsB eB) := (singletonFramedList (CPB eB)).comp (projectFirst _ _)
  (cap.fanout init).fanout (projectSecond _ _)

/-- Running the piece fold input program returns the fuel bound, the piece and the points. -/
theorem pieceFoldInput_run (q : CPiece B) (zs : List Z) :
    (pieceFoldInput eB (eZ := eZ)).run (q, zs) =
      ((100 * ((prodBitEncoding (CPB eB) (listBitEncoding eZ)).size (q, zs) + 1) ^ 2, [q]), zs) := by
  simp only [pieceFoldInput, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    singletonFramedList_run, physicalMonomialBudget_run]

/-- The state of a capped fold of pieces without its cap. -/
def capPiecesP : Program (ℕ × List (CPiece B)) (List (CPiece B)) (cappedThreadStateEncoding (cPsB eB)) (cPsB eB) :=
  projectSecond unaryNatBitEncoding (cPsB eB)

/-- Running the program `capPiecesP eB` on `x` returns `x.2`. -/
@[simp] theorem capPiecesP_run (x : ℕ × List (CPiece B)) : (capPiecesP eB).run x = x.2 := rfl

/-- **The fold of a piece operation from one piece**: a capped fold of its step. -/
def pieceFoldProgram (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB)) :
    Program (CPiece B × List Z) (List (CPiece B)) (prodBitEncoding (CPB eB) (listBitEncoding eZ)) (cPsB eB) :=
  (capPiecesP eB).comp ((cappedThreadFold (cPsB eB) eZ (flatStepProgram eB op) []).comp (pieceFoldInput eB))

/-- Folding the flat step program is folding the operation. -/
theorem foldl_flatStep (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB))
    (f : Z → CPiece B → List (CPiece B)) (hop : ∀ q z, op.run (q, z) = f z q) :
    ∀ (zs : List Z) (acc : List (CPiece B)),
      zs.foldl (fun s e => (flatStepProgram eB op).run (s, e)) acc = zs.foldl (fun acc z => acc.flatMap (f z)) acc
  | [], _ => rfl
  | z :: zs, acc => by
      rw [List.foldl_cons, List.foldl_cons, flatStepProgram_run]
      simp only [hop]
      exact foldl_flatStep op f hop zs _

/-- **Below its cap the fold from one piece is the fold of the operation.** -/
theorem pieceFoldProgram_run (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB))
    (f : Z → CPiece B → List (CPiece B)) (hop : ∀ q z, op.run (q, z) = f z q) (q : CPiece B) (zs : List Z)
    (hbound : ∀ consumed remaining, zs = consumed ++ remaining →
      (cPsB eB).size (consumed.foldl (fun acc z => acc.flatMap (f z)) [q]) ≤
        100 * ((prodBitEncoding (CPB eB) (listBitEncoding eZ)).size (q, zs) + 1) ^ 2) :
    (pieceFoldProgram eB op).run (q, zs) = zs.foldl (fun acc z => acc.flatMap (f z)) [q] := by
  simp only [pieceFoldProgram, Program.comp_run, pieceFoldInput_run]
  rw [cappedThreadFold_run_of_prefixBound (cPsB eB) eZ (flatStepProgram eB op) [] [q] _ zs (fun consumed remaining hc => by
    show (cPsB eB).size (consumed.foldl (fun s e => (flatStepProgram eB op).run (s, e)) [q]) ≤ _
    rw [foldl_flatStep eB op f hop]
    exact hbound consumed remaining hc)]
  simp only [capPiecesP_run]
  exact foldl_flatStep eB op f hop zs [q]

/-- **The fold of a piece operation on a list of pieces**, each piece folded alone. -/
def listFoldProgram (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB)) :
    Program (List (CPiece B) × List Z) (List (CPiece B)) (prodBitEncoding (cPsB eB) (listBitEncoding eZ)) (cPsB eB) :=
  (flattenFramedList (CPB eB)).comp ((mapFramedList (pieceFoldProgram eB op)).comp
    (attachRetainedToFramedList (CPB eB) (listBitEncoding eZ)))

/-- **When every fold from one piece stays below its cap, the program is the fold of the operation.** -/
theorem listFoldProgram_run (op : Program (CPiece B × Z) (List (CPiece B)) (prodBitEncoding (CPB eB) eZ) (cPsB eB))
    (f : Z → CPiece B → List (CPiece B)) (hop : ∀ q z, op.run (q, z) = f z q)
    (hbound : ∀ (q : CPiece B) (zs : List Z) consumed remaining, zs = consumed ++ remaining →
      (cPsB eB).size (consumed.foldl (fun acc z => acc.flatMap (f z)) [q]) ≤
        100 * ((prodBitEncoding (CPB eB) (listBitEncoding eZ)).size (q, zs) + 1) ^ 2)
    (ps : List (CPiece B)) (zs : List Z) :
    (listFoldProgram eB op).run (ps, zs) = zs.foldl (fun acc z => acc.flatMap (f z)) ps := by
  simp only [listFoldProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map]
  rw [foldl_flatMap_eq f zs ps, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  exact pieceFoldProgram_run eB op f hop q zs (hbound q zs)

/-! ## The bound of the states -/

/-- The bit size of a coded piece is the sum of the sizes of its fields with framing bits. -/
theorem cpb_size_eq (q : CPiece B) : (CPB eB).size q = 2 * (2 * natBitEncoding.size q.1.1 + 1 +
    (2 * natBitEncoding.size q.1.2.1 + 1 + (2 * natBitEncoding.size q.1.2.2.1 + 1 + 1))) + 1 + eB.size q.2 := by
  simp only [prodBitEncoding_size, boolBitEncoding_size]

/-- **A part inside a piece** has at most `20 s + 17 + M` bits, `s` the bits of the piece and `M` those of its code. -/
theorem cpb_size_le_of_sub {b q : CPiece B} (hd : DomSub b q) (hi : ImgSub b q) {M : ℕ} (hc : eB.size b.2 ≤ M) :
    (CPB eB).size b ≤ 20 * (CPB eB).size q + 17 + M := by
  obtain ⟨d1, d2⟩ := hd
  obtain ⟨i1, i2⟩ := hi
  have e1 := cpb_size_eq eB b
  have e2 := cpb_size_eq eB q
  have s1 := natBitEncoding_size_mono (show b.1.1 ≤ q.1.1 + q.1.2.2.1 by omega)
  have s2 := natBitEncoding_size_mono (show b.1.2.1 ≤ q.1.2.1 + q.1.2.2.1 by omega)
  have s3 := natBitEncoding_size_mono (show b.1.2.2.1 ≤ q.1.2.2.1 by omega)
  have a1 := natBitEncoding_size_add_le q.1.1 q.1.2.2.1
  have a2 := natBitEncoding_size_add_le q.1.2.1 q.1.2.2.1
  omega

/-- **The bound of the states of a fold from one piece**: at most `1 + 2 j` parts, each inside the piece with a code
of at most `n` bits. -/
theorem foldState_size_le {q : CPiece B} {ps : List (CPiece B)} {n j : ℕ} (hq : (CPB eB).size q ≤ n)
    (hj : j ≤ n) (hlen : ps.length ≤ 1 + 2 * j)
    (hparts : ∀ b ∈ ps, DomSub b q ∧ ImgSub b q ∧ eB.size b.2 ≤ n) :
    (cPsB eB).size ps ≤ 100 * (n + 1) ^ 2 := by
  have h1 := listBitEncoding_size_le (CPB eB) ps (21 * n + 17) fun b hb => by
    obtain ⟨d, i, c⟩ := hparts b hb
    have := cpb_size_le_of_sub eB d i c
    omega
  have h2 : ps.length * (21 * n + 17 + 1) ≤ (1 + 2 * n) * (21 * n + 18) := Nat.mul_le_mul (by omega) le_rfl
  have h3 : 2 * ((1 + 2 * n) * (21 * n + 18) + 1) ≤ 100 * (n + 1) ^ 2 := by nlinarith
  show (listBitEncoding (CPB eB)).size ps ≤ _
  omega


/-! ## The three folds -/

/-- The bit size of the code is at most that of the coded piece. -/
theorem code_size_le (q : CPiece B) : eB.size q.2 ≤ (CPB eB).size q := by
  have := cpb_size_eq eB q
  omega

/-- An interval removed from a piece, input `(q, dv)`. -/
def cutOutIvClient : Program (CPiece B × (ℕ × ℕ)) (List (CPiece B)) (prodBitEncoding (CPB eB) (prodBitEncoding NB NB))
    (cPsB eB) :=
  cutOutIvProgram (projectSecond _ _) (projectFirst _ _)

/-- Running the program `cutOutIvClient eB` on `(q, dv)` returns `cutOutIv dv q`. -/
theorem cutOutIvClient_run (q : CPiece B) (dv : ℕ × ℕ) : (cutOutIvClient eB).run (q, dv) = cutOutIv dv q := by
  simp only [cutOutIvClient, cutOutIvProgram_run, projectFirst_run, projectSecond_run]

/-- **Intervals removed from coded pieces** (`cutAllIv`), input `(pieces, intervals)`. -/
def cutAllIvProgram : Program (List (CPiece B) × List (ℕ × ℕ)) (List (CPiece B))
    (prodBitEncoding (cPsB eB) (listBitEncoding (prodBitEncoding NB NB))) (cPsB eB) :=
  listFoldProgram eB (cutOutIvClient eB)

/-- Running the program `cutAllIvProgram eB` on `(ps, ds)` returns `cutAllIv ds ps`. -/
theorem cutAllIvProgram_run (ps : List (CPiece B)) (ds : List (ℕ × ℕ)) : (cutAllIvProgram eB).run (ps, ds) = cutAllIv ds ps := by
  unfold cutAllIvProgram cutAllIv
  refine listFoldProgram_run eB (cutOutIvClient eB) cutOutIv (cutOutIvClient_run eB) (fun q zs consumed remaining hc => ?_)
    ps ds
  obtain ⟨⟨h1, -⟩, h2⟩ := foldl_cutOutIv_facts q consumed
  have hin : (prodBitEncoding (CPB eB) (listBitEncoding (prodBitEncoding NB NB))).size (q, zs) =
      2 * (CPB eB).size q + 1 + (listBitEncoding (prodBitEncoding NB NB)).size zs := prodBitEncoding_size _ _ _
  have hc' : consumed.length ≤ (listBitEncoding (prodBitEncoding NB NB)).size zs := by
    have := length_le_listBitEncodingSize (prodBitEncoding NB NB) zs
    have : consumed.length ≤ zs.length := by rw [hc]; simp
    omega
  have hq := code_size_le eB q
  refine foldState_size_le eB (q := q) (j := consumed.length) (by omega) (by omega) (by omega) fun b hb => ?_
  obtain ⟨d, i, c⟩ := h1 b hb
  refine ⟨d, i, ?_⟩
  rcases c with c | c
  · rw [c]
    omega
  · exact absurd c List.not_mem_nil

/-- A code set at a point of a piece, input `(q, (z, c))`. -/
def splitAtClient : Program (CPiece B × (ℕ × B)) (List (CPiece B)) (prodBitEncoding (CPB eB) (prodBitEncoding NB eB))
    (cPsB eB) :=
  splitAtP ((projectFirst NB eB).comp (projectSecond _ _)) ((projectSecond NB eB).comp (projectSecond _ _))
    (projectFirst _ _)

/-- Running the program `splitAtClient eB` on `(q, zc)` returns `splitAt zc.1 zc.2 q`. -/
theorem splitAtClient_run (q : CPiece B) (zc : ℕ × B) : (splitAtClient eB).run (q, zc) = splitAt zc.1 zc.2 q := by
  simp only [splitAtClient, splitAtP_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- **Codes set at points of coded pieces** (`overrideAll`), input `(pieces, points with codes)`. -/
def overrideAllProgram : Program (List (CPiece B) × List (ℕ × B)) (List (CPiece B))
    (prodBitEncoding (cPsB eB) (listBitEncoding (prodBitEncoding NB eB))) (cPsB eB) :=
  listFoldProgram eB (splitAtClient eB)

/-- Running the program `overrideAllProgram eB` on `(ps, zs)` returns `overrideAll zs ps`. -/
theorem overrideAllProgram_run (ps : List (CPiece B)) (zs : List (ℕ × B)) :
    (overrideAllProgram eB).run (ps, zs) = overrideAll zs ps := by
  unfold overrideAllProgram overrideAll
  refine listFoldProgram_run eB (splitAtClient eB) (fun zc => splitAt zc.1 zc.2) (splitAtClient_run eB)
    (fun q ws consumed remaining hc => ?_) ps zs
  obtain ⟨⟨h1, -⟩, h2⟩ := foldl_splitAt_facts q consumed
  have hin : (prodBitEncoding (CPB eB) (listBitEncoding (prodBitEncoding NB eB))).size (q, ws) =
      2 * (CPB eB).size q + 1 + (listBitEncoding (prodBitEncoding NB eB)).size ws := prodBitEncoding_size _ _ _
  have hc' : consumed.length ≤ (listBitEncoding (prodBitEncoding NB eB)).size ws := by
    have := length_le_listBitEncodingSize (prodBitEncoding NB eB) ws
    have : consumed.length ≤ ws.length := by rw [hc]; simp
    omega
  have hq := code_size_le eB q
  refine foldState_size_le eB (q := q) (j := consumed.length) (by omega) (by omega) (by omega) fun b hb => ?_
  obtain ⟨d, i, c⟩ := h1 b hb
  refine ⟨d, i, ?_⟩
  rcases c with c | c
  · rw [c]
    omega
  · obtain ⟨zc, hzc, e⟩ := List.mem_map.mp c
    have hzc' : zc ∈ ws := by rw [hc]; exact List.mem_append_left _ hzc
    have h3 := elementSize_le_listBitEncodingSize (prodBitEncoding NB eB) hzc'
    have h4 : (prodBitEncoding NB eB).size zc = 2 * natBitEncoding.size zc.1 + 1 + eB.size zc.2 :=
      prodBitEncoding_size _ _ _
    rw [← e]
    omega

/-- A piece cut where its image crosses a point, input `(q, z)`. -/
def cutImgClient : Program (CPiece B × ℕ) (List (CPiece B)) (prodBitEncoding (CPB eB) NB) (cPsB eB) :=
  cutImgAtProgram (projectSecond _ _) (projectFirst _ _)

/-- One step of the refinement on a piece, input `(q, z)`. -/
def refStepClient : Program (CPiece B × ℕ) (List (CPiece B)) (prodBitEncoding (CPB eB) NB) (cPsB eB) :=
  (flattenFramedList (CPB eB)).comp ((mapFramedList (cutImgClient eB)).comp
    ((attachRetainedToFramedList (CPB eB) NB).comp ((cutDomAtProgram (projectSecond _ _) (projectFirst _ _)).fanout
      (projectSecond _ _))))

/-- Running the program `refStepClient eB` on `(q, z)` returns `refStep z q`. -/
theorem refStepClient_run (q : CPiece B) (z : ℕ) : (refStepClient eB).run (q, z) = refStep z q := by
  simp only [refStepClient, cutImgClient, Program.comp_run, Program.fanout_run, cutDomAtProgram_run, projectFirst_run,
    projectSecond_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run, List.map_map,
    refStep, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun q' _ => ?_
  simp only [Function.comp_apply, cutImgAtProgram_run, projectFirst_run, projectSecond_run]

/-- **The refinement of coded pieces at points** (`refineAll`), input `(pieces, points)`. -/
def refineAllProgram : Program (List (CPiece B) × List ℕ) (List (CPiece B)) (prodBitEncoding (cPsB eB) (listBitEncoding NB))
    (cPsB eB) :=
  listFoldProgram eB (refStepClient eB)

/-- Running the program `refineAllProgram eB` on `(ps, zs)` returns `refineAll zs ps`. -/
theorem refineAllProgram_run (ps : List (CPiece B)) (zs : List ℕ) : (refineAllProgram eB).run (ps, zs) = refineAll zs ps := by
  rw [refineAll_eq]
  refine listFoldProgram_run eB (refStepClient eB) refStep (refStepClient_run eB) (fun q ws consumed remaining hc => ?_) ps
    zs
  obtain ⟨⟨h1, -⟩, h2⟩ := foldl_refStep_facts q consumed
  have hin : (prodBitEncoding (CPB eB) (listBitEncoding NB)).size (q, ws) =
      2 * (CPB eB).size q + 1 + (listBitEncoding NB).size ws := prodBitEncoding_size _ _ _
  have hc' : consumed.length ≤ (listBitEncoding NB).size ws := by
    have := length_le_listBitEncodingSize NB ws
    have : consumed.length ≤ ws.length := by rw [hc]; simp
    omega
  have hq := code_size_le eB q
  refine foldState_size_le eB (q := q) (j := consumed.length) (by omega) (by omega) (by omega) fun b hb => ?_
  obtain ⟨d, i, c⟩ := h1 b hb
  exact ⟨d, i, by rw [c]; omega⟩

end Folds

end SymPlGH.Record.Direct.CompileProg
