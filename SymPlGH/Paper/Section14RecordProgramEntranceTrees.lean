module

public import SymPlGH.Paper.Section14RecordProgramEntrance

/-!
# The trees, the program, the drawing and the scalars of the entrance as machines (Lemma 14.21)

From the tables of the input (`BoardIn`), machines write the fields of the record of the entrance that do not
involve the faces: the dart code (`tGraphP`), the tree of every site (`tTreesP`, through the tokens of the tree,
`siteTree_code`), the program nodes of every site (`siteWordsP`, `tProgramP`), the number `q` (`tQP`) and the fixed
scalars taken out at the entrance (`tScalarsP`). The leaf of the wire `W_{s,1}` of the sector of a dart is
`dartKeepP`.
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
  natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run addP addP_run subP subP_run ltP ltP_run leP leP_run)

/-! ## The tokens of the tree of a site -/

theorem RForest.code_ofList_append (ts : List RTree) (t : RTree) :
    (RForest.ofList (ts ++ [t])).code = ts.flatMap RTree.code ++ t.code := by
  induction ts with
  | nil => simp [RForest.ofList, RForest.code]
  | cons u ts ih => simp [RForest.ofList, RForest.code, ih]

/-- **The tokens of the tree of a site** are `treeCode`. -/
theorem siteTree_code (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).code = treeCode o k bs := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | b :: c :: cs =>
    rw [siteTree, treeCode, if_neg (by simp), RTree.code, RForest.length_ofList, RForest.code_ofList_append]
    simp only [List.length_append, List.length_map, List.length_zipIdx, List.length_cons, List.length_singleton,
      List.tail_cons, List.flatMap_map]
    congr 2

/-! ## Numbers of a site -/

section Site

variable {J : Type} {eJ : BitEncoding J}

/-- The leaf of the wire `W_{s,1}` of a sector. -/
def keepNodeP (m o k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (isNatProgram k 0) (addP o (natProgram 1)) (addP (addP o (natMulProgram (natProgram 2) m)) k)

@[simp] theorem keepNodeP_run (m o k : Program J ℕ eJ NB) (j : J) :
    (keepNodeP m o k).run j = keepNode (m.run j) (o.run j) (k.run j) := by
  simp only [keepNodeP, ifProgram_run, isNatProgram_run, addP_run, natProgram_run, natMulProgram_run, keepNode]
  by_cases h : k.run j = 0 <;> simp [h]

/-- The dual of the leaf of the wire `W_{s,1}` of a sector: its incidence leg. -/
def keepDualP (m o k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  ifProgram (isNatProgram k 0)
    (ifProgram (leP (natProgram 2) m) (addP o (addP (addP (natMulProgram (natProgram 2) m) (natProgram 1)) (natMulProgram (natProgram 2) (subP m (natProgram 1)))))
      (addP (addP o m) (natProgram 1)))
    (addP (subP (addP o (natMulProgram (natProgram 3) m)) (natProgram 1)) k)

@[simp] theorem keepDualP_run (m o k : Program J ℕ eJ NB) (j : J) :
    (keepDualP m o k).run j = keepDual (m.run j) (o.run j) (k.run j) := by
  simp only [keepDualP, ifProgram_run, isNatProgram_run, leP_run, addP_run, natProgram_run, natMulProgram_run, subP_run, keepDual]
  by_cases h : k.run j = 0 <;> by_cases h2 : 2 ≤ m.run j <;> simp [h, h2]

/-- The half-degree of a site. -/
def halfP (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) : Program J ℕ eJ NB := lengthProgram (blacksOfP st)

@[simp] theorem halfP_run (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) (j : J) :
    (halfP st).run j = (st.run j).2.2.length := by simp [halfP]

/-- The shore of a site. -/
def shoreOfP (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) : Program J Bool eJ BB :=
  (projectFirst BB _).comp st

@[simp] theorem shoreOfP_run (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) (j : J) :
    (shoreOfP st).run j = (st.run j).1 := rfl

/-- The weight code of a site. -/
def weightP {w : Bool → List ℕ → ℕ → ℕ}
    (wt : Program (Bool × List ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding LNB NB)) NB)
    (hw : ∀ s mk m, wt.run (s, mk, m) = w s mk m) (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) :
    Program J ℕ eJ NB :=
  wt.comp ((shoreOfP st).fanout (((projectFirst LNB LNB).comp ((projectSecond BB _).comp st)).fanout (halfP st)))

theorem weightP_run {w : Bool → List ℕ → ℕ → ℕ}
    (wt : Program (Bool × List ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding LNB NB)) NB)
    (hw : ∀ s mk m, wt.run (s, mk, m) = w s mk m) (st : Program J (Bool × List ℕ × List ℕ) eJ siteBits) (j : J) :
    (weightP wt hw st).run j = tWeight w (st.run j) := by
  simp only [weightP, Program.comp_run, Function.comp_apply, Program.fanout_run, shoreOfP_run, halfP_run,
    projectFirst_run, projectSecond_run, hw, tWeight]

end Site

/-! ## The darts -/

/-- The half-degree of the site of a dart. -/
def dartHalfP : Program DartIn ℕ dartInBits NB := halfP siteP

/-- The first program node of the site of a dart. -/
def dartOffsetP : Program DartIn ℕ dartInBits NB := offsetP siteIdxP dB

@[simp] theorem dartHalfP_run (j : DartIn) : dartHalfP.run j = (tSite j.2 j.1).2.2.length := by
  simp [dartHalfP, siteP_run]

@[simp] theorem dartOffsetP_run (j : DartIn) : dartOffsetP.run j = tOffset j.2 (tSiteIdx j.2 j.1) := by
  simp [dartOffsetP, offsetP_run, siteIdxP_run]

/-- **The leaf of the wire `W_{s,1}` of the sector of a dart.** -/
def dartKeepP : Program DartIn ℕ dartInBits NB := keepNodeP dartHalfP dartOffsetP sectorP

theorem dartKeepP_run (j : DartIn) : dartKeepP.run j = tDartKeep j.2 j.1 := by
  simp [dartKeepP, sectorP_run, tDartKeep]

/-! ## The program nodes of a site -/

section Words

variable (C : EntranceCodes)

/-- **The machine of the program nodes of a site**, from its shore, the wire of its readout, its first node and its
shaded darts (`siteProgram`). -/
def siteWordsP (cw : Program (Bool × ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding NB NB)) NB) :
    Program (Bool × ℕ × ℕ × List ℕ) WordProgram siteProgInBits programBits :=
  let eE := prodBitEncoding NB siteProgInBits
  let jj : Program _ ℕ eE NB := projectFirst NB _
  let inp : Program _ (Bool × ℕ × ℕ × List ℕ) eE siteProgInBits := projectSecond NB _
  let sh : Program _ Bool eE BB := (projectFirst BB _).comp inp
  let wire : Program _ ℕ eE NB := (projectFirst NB _).comp ((projectSecond BB _).comp inp)
  let o : Program _ ℕ eE NB := (projectFirst NB LNB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp inp))
  let m : Program _ ℕ eE NB :=
    lengthProgram ((projectSecond NB LNB).comp ((projectSecond NB _).comp ((projectSecond BB _).comp inp)))
  let bs : Program (Bool × ℕ × ℕ × List ℕ) (List ℕ) siteProgInBits LNB :=
    (projectSecond NB LNB).comp ((projectSecond NB _).comp (projectSecond BB _))
  let four : Program (Bool × ℕ × ℕ × List ℕ) (List ℕ) siteProgInBits LNB :=
    appP (appP (appP bs bs) (appP bs bs)) (singleProgram (natProgram 0))
  mapWithProgram (indicesP (takeP (nodesPerSiteP (lengthProgram bs)) four))
    (ifProgram (isNatProgram jj 0) (letterP wire true)
      (ifProgram (leP jj m) (letterP (cw.comp (sh.fanout (m.fanout jj))) false)
        (ifProgram (leP jj (natMulProgram (natProgram 2) m)) (dualNodeP (addP o (subP jj m)))
          (ifProgram (ltP jj (natMulProgram (natProgram 3) m)) (letterP (cw.comp (sh.fanout ((natProgram 1).fanout (natProgram 1)))) false)
            (ifProgram (ltP jj (addP (addP (natMulProgram (natProgram 2) m) (natProgram 1)) (natMulProgram (natProgram 2) (subP m (natProgram 1)))))
              (dualNodeP (addP o (subP (addP jj (natProgram 1)) m)))
              (dualNodeP (addP o (natProgram 1))))))))

theorem siteWordsP_run (cw : Program (Bool × ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding NB NB)) NB)
    (hcw : ∀ s m j, cw.run (s, m, j) = C.classWire s m j) (s : Bool) (w o : ℕ) (bs : List ℕ) :
    (siteWordsP cw).run (s, w, o, bs) = siteProgram C s w bs.length o := by
  have hl : min (nodesPerSite bs.length) (bs.length + bs.length + (bs.length + bs.length) + 1) =
      nodesPerSite bs.length := by
    rw [nodesPerSite]; omega
  simp only [siteWordsP, mapWithProgram_run, indicesP_run, takeP_run, nodesPerSiteP_run, lengthProgram_run, appP_run,
    singleProgram_run, natProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run,
    List.length_take, List.length_append, List.length_singleton, hl, siteProgram]
  refine List.map_congr_left fun j _ => ?_
  simp only [ifProgram_run, isNatProgram_run, leP_run, ltP_run, natMulProgram_run, natProgram_run, letterP_run, Program.comp_run,
    Function.comp_apply, Program.fanout_run, projectFirst_run, projectSecond_run, lengthProgram_run, hcw, dualNodeP_run,
    addP_run, subP_run, siteNode]
  by_cases h0 : j = 0
  · simp [h0]
  by_cases h1 : j ≤ bs.length
  · simp [h0, h1]
  by_cases h2 : j ≤ 2 * bs.length
  · simp [h0, h1, h2]
  by_cases h3 : j < 3 * bs.length
  · simp [h0, h1, h2, h3]
  by_cases h4 : j < 2 * bs.length + 1 + 2 * (bs.length - 1)
  · simp [h0, h1, h2, h3, h4]
  · simp [h0, h1, h2, h3, h4]

end Words

/-! ## The fields of the record from the tables -/

section Fields

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} (M : EntranceMachines C w)

/-- The input of a site of the tables: its position and the tables. -/
abbrev siteInBits : BitEncoding (ℕ × BoardIn) := prodBitEncoding NB boardInBits

/-- The site at a position. -/
def siteAtP : Program (ℕ × BoardIn) (Bool × List ℕ × List ℕ) siteInBits siteBits :=
  getDP (projectFirst NB boardInBits) (sitesR (projectSecond NB boardInBits)) (false, [], [])

@[simp] theorem siteAtP_run (i : ℕ) (b : BoardIn) : siteAtP.run (i, b) = (tSites b).getD i (false, [], []) := by
  simp [siteAtP]

/-- The rotation on numbers. -/
def rotNumP {J : Type} {eJ : BitEncoding J} (d : Program J ℕ eJ NB) (b : Program J BoardIn eJ boardInBits) :
    Program J ℕ eJ NB :=
  ifProgram (ltP d (lengthProgram (rotR b))) (getDP d (rotR b) 0) d

@[simp] theorem rotNumP_run {J : Type} {eJ : BitEncoding J} (d : Program J ℕ eJ NB)
    (b : Program J BoardIn eJ boardInBits) (j : J) : (rotNumP d b).run j = tRotNum (b.run j) (d.run j) := by
  simp only [rotNumP, ifProgram_run, ltP_run, lengthProgram_run, rotR_run, getDP_run, tRotNum]
  by_cases h : d.run j < (tRot (b.run j)).length <;> simp [h]

/-- **The tree of the site at a position.** -/
def siteTreeP : Program (ℕ × BoardIn) (ℕ × RTree) siteInBits vtreeBits :=
  let code : Program (ℕ × BoardIn) (List ℕ) siteInBits LNB :=
    treeCodeProgram.comp ((offsetP (projectFirst NB boardInBits) (projectSecond NB boardInBits)).fanout
      ((M.readout.comp (weightP M.weight M.weight_run siteAtP)).fanout
      (siteDartsP siteAtP (projectSecond NB boardInBits))))
  (rotNumP (getDP (natProgram 0) (blacksOfP siteAtP) 0) (projectSecond NB boardInBits)).fanout
    (rtreeP code (fun j => siteTree (tOffset j.2 j.1) (C.readout (tWeight w ((tSites j.2).getD j.1 (false, [], []))))
      (tSiteDarts j.2 ((tSites j.2).getD j.1 (false, [], [])))) fun j => by
        rcases j with ⟨i, b⟩
        simp only [code, Program.comp_run, Function.comp_apply, Program.fanout_run, offsetP_run, M.readout_run,
          weightP_run, siteDartsP_run, siteAtP_run, treeCodeProgram_run, siteTree_code, projectFirst_run,
          projectSecond_run])

theorem siteTreeP_run (i : ℕ) (b : BoardIn) : (siteTreeP M).run (i, b) = tTree C w b i := by
  simp only [siteTreeP, Program.fanout_run, rotNumP_run, getDP_run, natProgram_run, blacksOfP_run, siteAtP_run,
    projectSecond_run, rtreeP_run, projectFirst_run, tTree]
  congr 1
  cases ((tSites b).getD i (false, [], [])).2.2 <;> rfl

/-- **The trees of the sites.** -/
def tTreesP : Program BoardIn (List (ℕ × RTree)) boardInBits (listBitEncoding vtreeBits) :=
  mapWithProgram (indicesP (sitesR (Program.identity boardInBits))) (siteTreeP M)

theorem tTreesP_run (b : BoardIn) :
    (tTreesP M).run b = (List.range (tSites b).length).map (tTree C w b) := by
  simp only [tTreesP, mapWithProgram_run, indicesP_run, sitesR_run, Program.identity_run, id, siteTreeP_run]

/-- The program nodes of the site at a position. -/
def siteAtWordsP : Program (ℕ × BoardIn) WordProgram siteInBits programBits :=
  let b : Program (ℕ × BoardIn) BoardIn siteInBits boardInBits := projectSecond NB boardInBits
  let i : Program (ℕ × BoardIn) ℕ siteInBits NB := projectFirst NB boardInBits
  (siteWordsP M.classWire).comp ((shoreOfP siteAtP).fanout
    ((M.readoutWire.comp (weightP M.weight M.weight_run siteAtP)).fanout ((offsetP i b).fanout (blacksOfP siteAtP))))

theorem siteAtWordsP_run (i : ℕ) (b : BoardIn) :
    (siteAtWordsP M).run (i, b) =
      siteProgram C ((tSites b).getD i (false, [], [])).1
        (C.readoutWire (tWeight w ((tSites b).getD i (false, [], []))))
        ((tSites b).getD i (false, [], [])).2.2.length (tOffset b i) := by
  simp only [siteAtWordsP, Program.comp_run, Function.comp_apply, Program.fanout_run, shoreOfP_run, siteAtP_run,
    M.readoutWire_run, weightP_run, offsetP_run, blacksOfP_run, projectFirst_run, projectSecond_run,
    siteWordsP_run C M.classWire M.classWire_run]

/-- **The program of the strings.** -/
def tProgramP : Program BoardIn WordProgram boardInBits programBits :=
  flatMapWithProgram (indicesP (sitesR (Program.identity boardInBits))) (siteAtWordsP M)

theorem tProgramP_run (b : BoardIn) : (tProgramP M).run b = tProgram C w b := by
  simp only [tProgramP, flatMapWithProgram_run, indicesP_run, sitesR_run, Program.identity_run, id, siteAtWordsP_run,
    tProgram]

/-- The darts `0, …, n - 1` of the tables. -/
def tDartsP : Program BoardIn (List ℕ) boardInBits LNB := indicesP (rotR (Program.identity boardInBits))

@[simp] theorem tDartsP_run (b : BoardIn) : tDartsP.run b = List.range (tCount b) := by
  simp [tDartsP, tCount]

/-- **The dart code of the tables.** -/
def tGraphP : Program BoardIn DartCode boardInBits dartBits :=
  let I := Program.identity boardInBits
  let eD := prodBitEncoding NB boardInBits
  dartP (lengthProgram (rotR I)) (rotR I) (pairR I)
    (mapWithProgram tDartsP (notP (parity.comp (projectFirst NB boardInBits))))
    (bitsR I)
    (mapWithProgram tDartsP (addP (idxOfProgram (projectFirst NB boardInBits) (rotR (projectSecond NB boardInBits)))
      (natProgram (eI := eD) 2)))

theorem tGraphP_run (b : BoardIn) : tGraphP.run b = ⟨tCount b, tRot b, tPair b,
    (List.range (tCount b)).map (fun d => d % 2 == 0), tBits b,
    (List.range (tCount b)).map fun d => (tRot b).idxOf d + 2⟩ := by
  simp only [tGraphP, dartP_run, lengthProgram_run, rotR_run, Program.identity_run, id, pairR_run, bitsR_run,
    mapWithProgram_run, tDartsP_run, notP_run, Program.comp_run, Function.comp_apply, parity_run, projectFirst_run,
    addP_run, idxOfProgram_run, projectSecond_run, natProgram_run, tCount]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]

/-- **The number `q` of the tables.** -/
def tQP : Program BoardIn ℕ boardInBits NB := divTwo.comp (divTwo.comp (lengthProgram (rotR (Program.identity _))))

theorem tQP_run (b : BoardIn) : tQP.run b = tCount b / 4 := by
  simp only [tQP, Program.comp_run, Function.comp_apply, divTwo_run, lengthProgram_run, rotR_run, Program.identity_run,
    id, tCount]
  omega

/-- **The fixed scalars taken out at the entrance.** -/
def tScalarsP : Program BoardIn (List ℕ) boardInBits LNB :=
  appP (mapWithProgram (sitesR (Program.identity boardInBits))
      (M.vscalar.comp (weightP M.weight M.weight_run (projectFirst siteBits boardInBits))))
    (mapWithProgram (takeP tQP tDartsP) (natProgram C.escalar))

theorem tScalarsP_run (b : BoardIn) : (tScalarsP M).run b = tScalars C w b := by
  simp only [tScalarsP, appP_run, mapWithProgram_run, sitesR_run, Program.identity_run, id, Program.comp_run,
    Function.comp_apply, weightP_run, projectFirst_run, M.vscalar_run, takeP_run, tQP_run, tDartsP_run, natProgram_run,
    tScalars]
  congr 1
  rw [List.take_range, Nat.min_eq_left (Nat.div_le_self _ _), List.map_const', List.length_range]

end Fields

end SymPlGH.Paper.Section14Record
