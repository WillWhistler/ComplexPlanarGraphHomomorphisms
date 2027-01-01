module

public import SymPlGH.Paper.Section14RecordProgramEntranceTrees

/-!
# The contents of the faces of the entrance as machines (Lemma 14.21)

The sector of an unshaded dart (`sectorPT`, `sectorTreeN`) and the content of a pair of sectors at the ends of an
edge (`pairPT`, `pairTreeN`) are expression trees read by machines from the tables. The juxtaposition of a list of
trees read by machines is written in closed form (`juxtAllD_emit_nodes`) by one machine (`juxtEmitP`); so is the
content of a face, the juxtaposition of its pairs of sectors against the walk (`faceEmitP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP
  takeP_run dropP dropP_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run idxOfProgram idxOfProgram_run eqP eqP_run natMulProgram
  natMulProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run addP addP_run subP subP_run ltP ltP_run leP leP_run)

/-! ## Juxtapositions of lists of trees in closed form -/

/-- The juxtaposition of a list of trees, each juxtaposed with the content so far, and the node `e₀` for no tree. -/
def juxtAllD (e₀ : ENode) : List ETree → ETree
  | [] => .node e₀
  | t :: ts => ts.foldl ETree.juxt t

theorem juxtAll_eq_juxtAllD (C : EntranceCodes) (ts : List ETree) :
    juxtAll C ts = juxtAllD (.fixed C.edgeBox [] []) ts := by
  cases ts <;> rfl

/-- The nodes of the `k`-th tree `u` of a juxtaposition chain from `base`, after trees of `A` nodes and joins. -/
def juxtPiece (base A : ℕ) (u : ETree) (k : ℕ) : List ENode :=
  (u.emit (base + (A - 1))).1 ++
    (if k = 0 then [] else [.juxt (base + (A - 1) - 1) (base + (A - 1) + u.size - 1)])

/-- **The nodes of a juxtaposition of a list of trees, in closed form.** -/
theorem juxtAllD_emit_nodes (e₀ : ENode) (us : List ETree) (hus : us ≠ []) (base : ℕ) :
    ((juxtAllD e₀ us).emit base).1 = ((List.range us.length).map fun k =>
      juxtPiece base ((us.take k).map fun u => u.size + 1).sum (us.getD k (.node (.cup 0))) k).flatten := by
  obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_ne_nil hus
  rw [juxtAllD, foldl_juxt_emit, juxtChain_eq, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.flatten_cons, List.map_map]
  congr 1
  · simp [juxtPiece]
  · congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, juxtPiece, List.take_succ_cons, List.map_cons, List.sum_cons,
      List.getD_cons_succ, Nat.succ_ne_zero, ite_false]
    have h : t.size + 1 + ((ts.take k).map fun u => u.size + 1).sum - 1 =
        t.size + ((ts.take k).map fun u => u.size + 1).sum := by omega
    rw [h]

theorem juxtAllD_size (e₀ : ENode) (us : List ETree) (hus : us ≠ []) :
    (juxtAllD e₀ us).size + 1 = (us.map fun u => u.size + 1).sum := by
  obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_ne_nil hus
  rw [juxtAllD, foldl_juxt_size, List.map_cons, List.sum_cons]
  omega

/-! ## The machine of a juxtaposition -/

section Juxt

variable {J X : Type} {eJ : BitEncoding J} {eX : BitEncoding X}

/-- The number of nodes of a tree read by machines. -/
def sizeOfP (pt : PTree (X × J) (prodBitEncoding eX eJ)) : Program (X × J) ℕ (prodBitEncoding eX eJ) NB :=
  lengthProgram ((projectFirst (listBitEncoding enodeBits) NB).comp
    ((PTree.emitP pt).comp ((Program.identity _).fanout (natProgram 0))))

@[simp] theorem sizeOfP_run (pt : PTree (X × J) (prodBitEncoding eX eJ)) (a : X × J) :
    (sizeOfP pt).run a = (pt.eval a).size := by
  simp [sizeOfP, PTree.emitP_run, ETree.length_emit]

/-- **The machine of the juxtaposition** of the trees `pt` read at the entries of a list `L` read off the input, from
an address, and the node `e₀` for no entry. -/
def juxtEmitP (L : Program J (List X) eJ (listBitEncoding eX)) (x₀ : X) (pt : PTree (X × J) (prodBitEncoding eX eJ))
    (e₀ : ENode) : Program (J × ℕ) (List ENode × ℕ) (PTree.inBits eJ) PTree.outBits :=
  let eK := prodBitEncoding NB (PTree.inBits eJ)
  let Lk : Program (ℕ × (J × ℕ)) (List X) eK (listBitEncoding eX) :=
    L.comp ((projectFirst eJ NB).comp (projectSecond NB _))
  let jk : Program (ℕ × (J × ℕ)) J eK eJ := (projectFirst eJ NB).comp (projectSecond NB _)
  let bk : Program (ℕ × (J × ℕ)) ℕ eK NB := (projectSecond eJ NB).comp (projectSecond NB _)
  let kk : Program (ℕ × (J × ℕ)) ℕ eK NB := projectFirst NB _
  let A : Program (ℕ × (J × ℕ)) ℕ eK NB := sumP (mapWithProgram (takeP kk Lk)
    (addP ((sizeOfP pt).comp ((projectFirst eX eK).fanout (jk.comp (projectSecond eX eK)))) (natProgram 1)))
  let x : Program (ℕ × (J × ℕ)) X eK eX := getDP kk Lk x₀
  let a : Program (ℕ × (J × ℕ)) ℕ eK NB := addP bk (subP A (natProgram 1))
  let em := (PTree.emitP pt).comp ((x.fanout jk).fanout a)
  let piece : Program (ℕ × (J × ℕ)) (List ENode) eK (listBitEncoding enodeBits) :=
    appP ((projectFirst _ NB).comp em) (ifProgram (isNatProgram kk 0) (constant _ _ [])
      (singleProgram (juxtP (subP a (natProgram 1)) (subP (addP a ((sizeOfP pt).comp (x.fanout jk))) (natProgram 1)))))
  let L0 : Program (J × ℕ) (List X) (PTree.inBits eJ) (listBitEncoding eX) := L.comp (projectFirst eJ NB)
  let total : Program (J × ℕ) ℕ (PTree.inBits eJ) NB := sumP (mapWithProgram L0
    (addP ((sizeOfP pt).comp ((projectFirst eX _).fanout ((projectFirst eJ NB).comp (projectSecond eX _))))
      (natProgram 1)))
  ifProgram (isNatProgram (lengthProgram L0) 0) ((singleProgram (constant _ enodeBits e₀)).fanout PTree.BaseP)
    ((flatMapWithProgram (indicesP L0) piece).fanout (subP (addP PTree.BaseP total) (natProgram 2)))

/-- **The machine of a juxtaposition writes it.** -/
theorem juxtEmitP_run (L : Program J (List X) eJ (listBitEncoding eX)) (x₀ : X)
    (pt : PTree (X × J) (prodBitEncoding eX eJ)) (e₀ : ENode) (j : J) (base : ℕ) :
    (juxtEmitP L x₀ pt e₀).run (j, base) = (juxtAllD e₀ ((L.run j).map fun x => pt.eval (x, j))).emit base := by
  by_cases hn : L.run j = []
  · simp [juxtEmitP, hn, juxtAllD, ETree.emit, PTree.BaseP]
  have hus : (L.run j).map (fun x => pt.eval (x, j)) ≠ [] := by simpa using hn
  have hlen : (L.run j).length ≠ 0 := by simpa using hn
  refine Prod.ext ?_ ?_
  · rw [juxtAllD_emit_nodes e₀ _ hus base]
    simp only [juxtEmitP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, hlen, decide_false, Bool.false_eq_true, ite_false, Program.fanout_run, flatMapWithProgram_run,
      indicesP_run, List.length_map, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    have hx : (List.map (fun x => pt.eval (x, j)) (L.run j)).getD k (.node (.cup 0)) =
        pt.eval ((L.run j).getD k x₀, j) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hA : (((L.run j).map fun x => pt.eval (x, j)).take k).map (fun u => u.size + 1) =
        ((L.run j).take k).map fun x => (pt.eval (x, j)).size + 1 := by
      rw [← List.map_take, List.map_map]; rfl
    rw [hx, hA]
    simp only [juxtPiece, appP_run, Program.comp_run, Function.comp_apply, Program.fanout_run, PTree.emitP_run,
      getDP_run, projectFirst_run, projectSecond_run, addP_run, subP_run, sumP_run, mapWithProgram_run, takeP_run,
      sizeOfP_run, natProgram_run, ifProgram_run, isNatProgram_run, constant_run, singleProgram_run, juxtP_run]
    by_cases hk0 : k = 0 <;> simp [hk0]
  · have hs := juxtAllD_size e₀ _ hus
    rw [ETree.emit_root]
    simp only [juxtEmitP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, hlen, decide_false, Bool.false_eq_true, ite_false, Program.fanout_run, subP_run, addP_run,
      PTree.BaseP, projectSecond_run, sumP_run, mapWithProgram_run, sizeOfP_run, natProgram_run]
    rw [List.map_map] at hs
    have := ETree.size_pos (juxtAllD e₀ ((L.run j).map fun x => pt.eval (x, j)))
    simp only [Function.comp_def] at hs
    omega

end Juxt

/-! ## The sector of a dart -/

section Sectors

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} (M : EntranceMachines C w)

/-- The node `cup p`. -/
def cupP {J : Type} {eJ : BitEncoding J} (p : Program J ℕ eJ NB) : Program J ENode eJ enodeBits :=
  plainNodeP 1 (singleProgram p) (fun j => .cup (p.run j)) fun _ => by simp [ENode.fields]

@[simp] theorem cupP_run {J : Type} {eJ : BitEncoding J} (p : Program J ℕ eJ NB) (j : J) :
    (cupP p).run j = .cup (p.run j) := rfl

/-- The weight code of the site of a dart. -/
def dartKeyP : Program DartIn ℕ dartInBits NB := weightP M.weight M.weight_run siteP

/-- A list of two numbers. -/
def twoP {J : Type} {eJ : BitEncoding J} (a c : Program J ℕ eJ NB) : Program J (List ℕ) eJ LNB :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (singleProgram c)

@[simp] theorem twoP_run {J : Type} {eJ : BitEncoding J} (a c : Program J ℕ eJ NB) (j : J) :
    (twoP a c).run j = [a.run j, c.run j] := by simp [twoP]

/-- A list of three numbers. -/
def threeP {J : Type} {eJ : BitEncoding J} (a c e : Program J ℕ eJ NB) : Program J (List ℕ) eJ LNB :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP a (SymPlGH.Evaluation.Odd.Record.EvenProg.consP c (singleProgram e))

@[simp] theorem threeP_run {J : Type} {eJ : BitEncoding J} (a c e : Program J ℕ eJ NB) (j : J) :
    (threeP a c e).run j = [a.run j, c.run j, e.run j] := by simp [threeP]

/-- **The sector of an unshaded dart, read by machines** (`sectorTreeN`). -/
def sectorPT : PTree DartIn dartInBits :=
  let s := shoreOfP siteP
  let m := dartHalfP
  let o := dartOffsetP
  let k := sectorP
  let kd := keepDualP m o k
  let nil : Program DartIn (List ℕ) dartInBits LNB := constant _ _ []
  let wb : Program DartIn ENode dartInBits enodeBits :=
    fixedP (M.wbox.comp (dartKeyP M)) nil (twoP (addP o (natMulProgram (natProgram 2) m)) o)
  .ite (isNatProgram m 1) (.node (fixedP (M.wbox.comp (dartKeyP M)) nil (twoP (addP o (natProgram 2)) o)))
    (.ite (isNatProgram k 0) (.node (cupP kd))
      (.ite (ltP (addP k (natProgram 1)) m)
        (.rot (.node (fixedP (M.split.comp (s.fanout (addP k (natProgram 1)))) nil
          (threeP (addP (addP o k) (natProgram 1)) kd (addP (addP o m) k)))) (natProgram 1))
        (.close (.juxt (.rot (.node (fixedP (M.split.comp (s.fanout m)) nil
            (threeP (addP o m) kd (subP (addP o (natMulProgram (natProgram 2) m)) (natProgram 1))))) (natProgram 1)) (.node wb))
          (natProgram 2) (addP o m))))

theorem sectorPT_eval (j : DartIn) : (sectorPT M).eval j = tDartTree C w j.2 j.1 := by
  rcases j with ⟨d, b⟩
  simp only [sectorPT, PTree.eval, isNatProgram_run, ltP_run, dartHalfP_run, dartOffsetP_run, sectorP_run, keepDualP_run,
    cupP_run, fixedP_run, Program.comp_run, Function.comp_apply, Program.fanout_run, shoreOfP_run, siteP_run,
    dartKeyP, weightP_run, M.wbox_run, M.split_run, twoP_run, threeP_run, addP_run, natProgram_run,
    natMulProgram_run, subP_run, constant_run, tDartTree, sectorTreeN]
  by_cases h1 : (tSite b d).2.2.length = 1
  · simp [h1]
  by_cases h2 : tSector b d = 0
  · simp [h1, h2]
  by_cases h3 : tSector b d + 1 < (tSite b d).2.2.length
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

/-! ## A pair of sectors -/

/-- Two darts with the tables. -/
abbrev PairIn := (ℕ × ℕ) × BoardIn

/-- The encoding of two darts with the tables. -/
abbrev pairInBits : BitEncoding PairIn := prodBitEncoding (prodBitEncoding NB NB) boardInBits

/-- The dart of the right shore with the tables. -/
def pairRP : Program PairIn DartIn pairInBits dartInBits :=
  ((projectFirst NB NB).comp (projectFirst _ boardInBits)).fanout (projectSecond _ boardInBits)

/-- The dart of the left shore with the tables. -/
def pairLP : Program PairIn DartIn pairInBits dartInBits :=
  ((projectSecond NB NB).comp (projectFirst _ boardInBits)).fanout (projectSecond _ boardInBits)

@[simp] theorem pairRP_run (p : PairIn) : pairRP.run p = (p.1.1, p.2) := rfl
@[simp] theorem pairLP_run (p : PairIn) : pairLP.run p = (p.1.2, p.2) := rfl

/-- **The content of a pair of sectors, read by machines** (`pairTreeN`). -/
def pairPT : PTree PairIn pairInBits :=
  let nR := dartKeepP.comp pairRP
  let nL := dartKeepP.comp pairLP
  .close (.juxt (.rot (.close (.juxt (.rot (.node (fixedP (natProgram C.edgeBox) (constant _ _ []) (twoP nR nL)))
      (natProgram 1)) ((sectorPT M).comap pairRP)) (natProgram 1) nR) (natProgram 1)) ((sectorPT M).comap pairLP))
    (lengthProgram (itemsP.comp pairRP)) nL

theorem pairPT_eval (p : PairIn) : (pairPT M).eval p = tPairTree C w p.2 p.1.1 p.1.2 := by
  simp only [pairPT, PTree.eval, PTree.eval_comap, sectorPT_eval, fixedP_run, natProgram_run, constant_run, twoP_run, Program.comp_run, Function.comp_apply, dartKeepP_run, pairRP_run, pairLP_run,
    lengthProgram_run, itemsP_run, tPairTree, pairTreeN]

/-! ## The content of a face -/

theorem tPairTrees_eq (b : BoardIn) : ∀ l : List ℕ, tPairTrees C w b l =
    (List.range (l.length / 2)).map fun i => tPairTree C w b (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0)
  | dR :: dL :: l => by
      rw [tPairTrees, tPairTrees_eq b l, List.length_cons, List.length_cons,
        show (l.length + 1 + 1) / 2 = l.length / 2 + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
  | [] => rfl
  | [_] => by simp [tPairTrees]

/-- The darts of the walk of a dart against the walk, two at a time. -/
def facePairsP : Program DartIn (List (ℕ × ℕ)) dartInBits (listBitEncoding (prodBitEncoding NB NB)) :=
  let l := revProgram walkP
  let eE := prodBitEncoding NB dartInBits
  let i : Program (ℕ × DartIn) ℕ eE NB := projectFirst NB dartInBits
  let lE : Program (ℕ × DartIn) (List ℕ) eE LNB := l.comp (projectSecond NB dartInBits)
  mapWithProgram (takeP (divTwo.comp (lengthProgram l)) (indicesP l))
    ((getDP (natMulProgram (natProgram 2) i) lE 0).fanout (getDP (addP (natMulProgram (natProgram 2) i) (natProgram 1)) lE 0))

theorem facePairsP_run (j : DartIn) : facePairsP.run j =
    (List.range ((tWalk j.2 j.1).reverse.length / 2)).map fun i =>
      ((tWalk j.2 j.1).reverse.getD (2 * i) 0, (tWalk j.2 j.1).reverse.getD (2 * i + 1) 0) := by
  simp only [facePairsP, mapWithProgram_run, takeP_run, Program.comp_run, Function.comp_apply, divTwo_run, lengthProgram_run,
    revProgram_run, walkP_run, indicesP_run, List.take_range, Program.fanout_run, getDP_run, natMulProgram_run, natProgram_run,
    projectFirst_run, projectSecond_run, addP_run]
  rw [Nat.min_eq_left (Nat.div_le_self _ _)]

/-- The pair of sectors read with a dart and the tables. -/
def facePairPT : PTree ((ℕ × ℕ) × DartIn) (prodBitEncoding (prodBitEncoding NB NB) dartInBits) :=
  (pairPT M).comap ((projectFirst _ dartInBits).fanout (dB.comp (projectSecond _ dartInBits)))

/-- **The machine of the content of the face of a dart.** -/
def faceEmitP : Program (DartIn × ℕ) (List ENode × ℕ) (PTree.inBits dartInBits) PTree.outBits :=
  juxtEmitP facePairsP (0, 0) (facePairPT M) (.fixed C.edgeBox [] [])

theorem faceEmitP_run (d : ℕ) (b : BoardIn) (base : ℕ) :
    (faceEmitP M).run ((d, b), base) = (tFaceTree C w b d).emit base := by
  rw [faceEmitP, juxtEmitP_run, tFaceTree, juxtAll_eq_juxtAllD, tPairTrees_eq, facePairsP_run, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, facePairPT, PTree.eval_comap, pairPT_eval, Program.fanout_run, projectFirst_run,
    Program.comp_run, projectSecond_run]

end Sectors

end SymPlGH.Paper.Section14Record
