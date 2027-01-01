module

public import SymPlGH.Even.Direct.Core.CoreReadProgram
public import SymPlGH.Even.Direct.White.WhiteBigonWriter
public import SymPlGH.Even.Direct.MergeWell
public import SymPlGH.Even.Direct.StemMerge

/-!
# The programs of the operations of the writers on a drawing

Lemmas 14.8 and 14.23: the writers of the moves rewrite the
drawing by a few operations, each a program here:

* appending the empty word to the word program (`extendEmptyProgram`);
* the nodes of a stem region, the COPY node of its root, its strips and its corner (`regionProgram`, with the leg ribbons
  `linkLegsProgram` and the identified pairs `stemPairsProgram`);
* the merge of a region (`mergeRegionProgram`): the ribbons of the region are removed, its nodes erased one occurrence
  each (`eraseAllProgram`, a bounded fold whose states are sublists of the nodes), and the remaining ports renamed by the
  identified pairs (`renameNodesProgram`);
* a renaming of a drawing by two transpositions (`swapRenameProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run notP notP_run addP
  addP_run appP appP_run singleProgram singleProgram_run consP consP_run optCaseE optCaseE_run boundedFold boundedFold_run)

/-- The encoding of a drawing. -/
abbrev MB : BitEncoding Macro := macroBits
/-- The encoding of the ribbons of a drawing. -/
abbrev ribB : BitEncoding (List (ℕ × ℕ)) := listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
/-- The encoding of the links of a stem. -/
abbrev linksB : BitEncoding (List StripLink) := listBitEncoding LinkB
/-- The encoding of a word program. -/
abbrev WPB : BitEncoding WordProgram := listBitEncoding wordNodeBits

/-! ## The word program -/

/-- **Appending the empty word** to the word program of a drawing. -/
def extendEmptyProgram : Program Macro Macro MB MB :=
  (appP (projectFirst WPB (prodBitEncoding ribB VsB)) (constant _ WPB [WordNode.empty])).fanout
    (projectSecond WPB (prodBitEncoding ribB VsB))

/-- Running the program `extendEmptyProgram` on `m` returns `m.extendWords [.empty]`. -/
@[simp] theorem extendEmptyProgram_run (m : Macro) : extendEmptyProgram.run m = m.extendWords [.empty] := rfl

/-! ## Nodes from their fields -/

section Nodes

variable {I : Type} {eI : BitEncoding I}

/-- A port read in its own direction. -/
def portP (x : Program I ℕ eI NB) (f : Bool) : Program I (ℕ × Bool) eI PortB := x.fanout (constant _ BB f)

/-- Running the program `portP x f` on `i` returns `(x.run i, f)`. -/
@[simp] theorem portP_run (x : Program I ℕ eI NB) (f : Bool) (i : I) : (portP x f).run i = (x.run i, f) := rfl

/-- A node with a coupon label and its ports. -/
def nodeP (l : ℕ) (ps : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) : Program I MacroVertex eI VB :=
  (constant _ (sumBitEncoding natBitEncoding exprBits) (.inl l)).fanout ps

/-- Running the program `nodeP l ps` on `i` returns `(.inl l, ps.run i)`. -/
@[simp] theorem nodeP_run (l : ℕ) (ps : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (nodeP l ps).run i = (.inl l, ps.run i) := rfl

/-- A strip node from its two legs and its two `Y` ribbons. -/
def stripNodeProgram (l : ℕ) (a y y' b : Program I ℕ eI NB) : Program I MacroVertex eI VB :=
  nodeP l (consP (portP a false) (consP (portP y false) (consP (portP b false) (singleProgram (portP y' true)))))

/-- Running the program `stripNodeProgram l a y y' b` on `i` returns `stripNode l (a.run i) (y.run i)
(y'.run i) (b.run i)`. -/
@[simp] theorem stripNodeProgram_run (l : ℕ) (a y y' b : Program I ℕ eI NB) (i : I) :
    (stripNodeProgram l a y y' b).run i = stripNode l (a.run i) (y.run i) (y'.run i) (b.run i) := rfl

/-- A corner node from its leg and its two host ribbons. -/
def cornerNodeProgram (l : ℕ) (a h h' : Program I ℕ eI NB) : Program I MacroVertex eI VB :=
  nodeP l (consP (portP a false) (consP (portP h false) (singleProgram (portP h' false))))

/-- Running the program `cornerNodeProgram l a h h'` on `i` returns `cornerNode l (a.run i) (h.run i)
(h'.run i)`. -/
@[simp] theorem cornerNodeProgram_run (l : ℕ) (a h h' : Program I ℕ eI NB) (i : I) :
    (cornerNodeProgram l a h h').run i = cornerNode l (a.run i) (h.run i) (h'.run i) := rfl

end Nodes

/-! ## Stem regions -/

/-- The legs of a link chain are the root followed by the next legs. -/
theorem linkLegs_eq (r : ℕ) : ∀ links : List StripLink, linkLegs r links = r :: links.map (·.2.2.1)
  | [] => rfl
  | (_,_,next,_) :: rest => by
      simp only [linkLegs, List.map_cons]
      rw [linkLegs_eq next rest]

/-- The end of a link chain is its last leg. -/
theorem linkEnd_eq (r : ℕ) : ∀ links : List StripLink, linkEnd r links = (linkLegs r links).getD links.length 0
  | [] => rfl
  | (_,_,next,_) :: rest => by
      simp only [linkEnd, linkLegs, List.length_cons, List.getD_cons_succ]
      exact linkEnd_eq next rest

/-- The node of a link of a chain at the leg ribbon before it. -/
def linkNodeOf (label : ℕ) (q : StripLink × ℕ) : MacroVertex :=
  if q.1.2.2.2 then stripNode label q.2 q.1.1 q.1.2.1 q.1.2.2.1 else stripNode label q.1.2.2.1 q.1.1 q.1.2.1 q.2

/-- The link nodes of a chain are the nodes `linkNodeOf` of its links, each paired with the leg at
    the same index. -/
theorem linkNodes_eq (label : ℕ) : ∀ (r : ℕ) (links : List StripLink),
    linkNodes label r links = (links.mapIdx fun i l => (l, (linkLegs r links)[i]?.getD 0)).map (linkNodeOf label)
  | _, [] => rfl
  | r, (y₁,y₂,next,fr) :: rest => by
      rw [linkNodes, linkNodes_eq label next rest, List.mapIdx_cons, List.map_cons]
      congr 1

/-- The leg of a link towards the corner. -/
def nextP : Program StripLink ℕ LinkB NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp (projectSecond NB _))

/-- Running the program `nextP` on `l` returns `l.2.2.1`. -/
@[simp] theorem nextP_run (l : StripLink) : nextP.run l = l.2.2.1 := rfl

/-- **The leg ribbons of a chain.** -/
def linkLegsProgram : Program (ℕ × List StripLink) (List ℕ) (prodBitEncoding NB linksB) (listBitEncoding NB) :=
  consP (projectFirst NB linksB) ((mapFramedList nextP).comp (projectSecond NB linksB))

/-- Running the program `linkLegsProgram` on `(r,links)` returns `linkLegs r links`. -/
@[simp] theorem linkLegsProgram_run (r : ℕ) (links : List StripLink) : linkLegsProgram.run (r,links) = linkLegs r links := by
  simp [linkLegsProgram, linkLegs_eq]

/-- The node of a link from the link and the leg ribbon before it. -/
def linkNodeProgram (label : ℕ) : Program (StripLink × ℕ) MacroVertex (prodBitEncoding LinkB NB) VB :=
  let l : Program (StripLink × ℕ) StripLink (prodBitEncoding LinkB NB) LinkB := projectFirst LinkB NB
  let p : Program (StripLink × ℕ) ℕ (prodBitEncoding LinkB NB) NB := projectSecond LinkB NB
  let y₁ := (projectFirst NB _).comp l
  let y₂ := (projectFirst NB _).comp ((projectSecond NB _).comp l)
  let nx := nextP.comp l
  let fr := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp l))
  ifProgram fr (stripNodeProgram label p y₁ y₂ nx) (stripNodeProgram label nx y₁ y₂ p)

/-- Running the program `linkNodeProgram label` on `q` returns `linkNodeOf label q`. -/
@[simp] theorem linkNodeProgram_run (label : ℕ) (q : StripLink × ℕ) : (linkNodeProgram label).run q = linkNodeOf label q := by
  obtain ⟨⟨y₁, y₂, nx, fr⟩, p⟩ := q
  cases fr <;> rfl

/-- **The strips of a chain.** -/
def linkNodesProgram (label : ℕ) : Program (ℕ × List StripLink) (List MacroVertex) (prodBitEncoding NB linksB) VsB :=
  (mapFramedList (linkNodeProgram label)).comp ((zipFramedListsWithDefault LinkB NB 0).comp
    ((projectSecond NB linksB).fanout linkLegsProgram))

/-- Running the program `linkNodesProgram label` on `(r,links)` returns `linkNodes label r links`. -/
@[simp] theorem linkNodesProgram_run (label r : ℕ) (links : List StripLink) :
    (linkNodesProgram label).run (r,links) = linkNodes label r links := by
  simp [linkNodesProgram, linkNodes_eq]

/-- **The identified pairs of a stem.** -/
def stemPairsProgram : Program (ℕ × (ℕ × List StripLink)) (List (ℕ × ℕ)) (prodBitEncoding NB (prodBitEncoding NB linksB))
    ribB :=
  let lk : Program StripLink (ℕ × ℕ) LinkB (prodBitEncoding NB NB) :=
    (projectFirst NB _).fanout ((projectFirst NB _).comp (projectSecond NB _))
  consP ((projectFirst NB _).fanout ((projectFirst NB _).comp (projectSecond NB _)))
    ((mapFramedList lk).comp ((projectSecond NB linksB).comp (projectSecond NB _)))

/-- Running the program `stemPairsProgram` on `(a,(b,links))` returns `stemPairs a b links`. -/
@[simp] theorem stemPairsProgram_run (a b : ℕ) (links : List StripLink) :
    stemPairsProgram.run (a,(b,links)) = stemPairs a b links := by
  simp [stemPairsProgram, stemPairs]

/-- **The nodes of a stem region** (`ReplayTable.stemRegion`): the COPY node of its root, the strips of its chain and
its corner. -/
def regionOf (C : CoreLabels) (s : Bool) (r₀ a b : ℕ) (links : List StripLink) : List MacroVertex :=
  (.inl C.copy,[(r₀,false)]) :: (linkNodes (C.strip s) r₀ links ++ [cornerNode (C.corner s) (linkEnd r₀ links) a b])

/-- The region of the table reader is the stem region of the replay table. -/
theorem regionOf_ofTable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Bool) (r₀ a b : ℕ)
    (links : List StripLink) : regionOf (ofTable T) s r₀ a b links = T.stemRegion s r₀ a b links := by
  simp only [regionOf, ReplayTable.stemRegion, copyNode, ofTable_strip, ofTable_corner]
  rfl

/-- The input of a region: its shore, the root, the two host ribbons and the chain. -/
abbrev regB : BitEncoding (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) :=
  prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB linksB)))

/-- The region at a fixed shore. -/
def regionAtProgram (C : CoreLabels) (s : Bool) : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) (List MacroVertex) regB
    VsB :=
  let r₀ : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) ℕ regB NB :=
    (projectFirst NB _).comp (projectSecond BB _)
  let a : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) ℕ regB NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond BB _))
  let b : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) ℕ regB NB :=
    (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond BB _)))
  let links : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) (List StripLink) regB linksB :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond BB _)))
  let ch : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) (ℕ × List StripLink) regB (prodBitEncoding NB linksB) :=
    r₀.fanout links
  let leg : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) ℕ regB NB :=
    getDP ((lengthFramedList LinkB).comp links) (linkLegsProgram.comp ch) 0
  consP (nodeP C.copy (singleProgram (portP r₀ false)))
    (appP ((linkNodesProgram (C.strip s)).comp ch) (singleProgram (cornerNodeProgram (C.corner s) leg a b)))

/-- Running the program `regionAtProgram C s` on `x` returns `regionOf C s x.2.1 x.2.2.1 x.2.2.2.1
x.2.2.2.2`. -/
theorem regionAtProgram_run (C : CoreLabels) (s : Bool) (x : Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) :
    (regionAtProgram C s).run x = regionOf C s x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  obtain ⟨s', r₀, a, b, links⟩ := x
  simp [regionAtProgram, regionOf, getDP_run, linkEnd_eq]

/-- **The nodes of a stem region** at the shore of its input. -/
def regionProgram (C : CoreLabels) : Program (Bool × (ℕ × (ℕ × (ℕ × List StripLink)))) (List MacroVertex) regB VsB :=
  ifProgram (projectFirst BB _) (regionAtProgram C true) (regionAtProgram C false)

/-- Running the program `regionProgram C` on `(s,(r₀,(a,(b,links))))` returns `regionOf C s r₀ a b links`. -/
@[simp] theorem regionProgram_run (C : CoreLabels) (s : Bool) (r₀ a b : ℕ) (links : List StripLink) :
    (regionProgram C).run (s,(r₀,(a,(b,links)))) = regionOf C s r₀ a b links := by
  cases s <;> simp [regionProgram, regionAtProgram_run]

/-! ## Erasing a region -/

/-- One occurrence of a node erased from a list of nodes. -/
def eraseOneProgram : Program (List MacroVertex × MacroVertex) (List MacroVertex) (prodBitEncoding VsB VB) VsB :=
  (projectSecond (optionBitEncoding VB) VsB).comp ((selectEraseFramedList VB).comp
    (((firstIndexFramedList VB).comp ((projectSecond VsB VB).fanout (projectFirst VsB VB))).fanout
      (projectFirst VsB VB)))

/-- The erasure of a node does not depend on the lawful equality test used. -/
theorem erase_beq_eq (l : List MacroVertex) (v : MacroVertex) :
    l.erase v = @List.erase MacroVertex instBEqOfDecidableEq l v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.erase_cons, @List.erase_cons MacroVertex instBEqOfDecidableEq]
      by_cases h : a = v
      · subst h
        simp
      · have h1 : (a == v) = false := beq_false_of_ne h
        have h2 : (@BEq.beq MacroVertex instBEqOfDecidableEq a v) = false := by simp [h]
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte, ih]

/-- Running the program `eraseOneProgram` on `(l,v)` returns `@List.erase MacroVertex instBEqOfDecidableEq
l v`. -/
@[simp] theorem eraseOneProgram_run (l : List MacroVertex) (v : MacroVertex) :
    eraseOneProgram.run (l,v) = @List.erase MacroVertex instBEqOfDecidableEq l v := by
  simp only [eraseOneProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, selectEraseFramedList_run]
  rw [← erase_beq_eq]
  exact (List.erase_eq_eraseIdx_of_idxOf rfl).symm

/-- Folding the erase-one program over `R` erases all of `R`. -/
theorem eraseOne_foldl : ∀ (R l : List MacroVertex), R.foldl (fun s x => eraseOneProgram.run (s,x)) l = eraseAll l R
  | [], _ => rfl
  | r :: R, l => by
      rw [List.foldl_cons, eraseOneProgram_run]
      simp only [eraseAll]
      exact eraseOne_foldl R (@List.erase MacroVertex instBEqOfDecidableEq l r)

/-- Erasing a list gives a sublist. -/
theorem eraseAll_sublist : ∀ (R l : List MacroVertex), (eraseAll l R).Sublist l
  | [], _ => List.Sublist.refl _
  | r :: R, l => by
      simp only [eraseAll]
      exact (eraseAll_sublist R (@List.erase MacroVertex instBEqOfDecidableEq l r)).trans
        (@List.erase_sublist MacroVertex instBEqOfDecidableEq r l)

/-- **The nodes of a region erased**, one occurrence each, by a bounded fold over the region. -/
def eraseAllProgram : Program (List MacroVertex × List MacroVertex) (List MacroVertex) (prodBitEncoding VsB VsB) VsB :=
  boundedFold VsB VB eraseOneProgram [] 1 1

/-- Running the program `eraseAllProgram` on `(l,R)` returns `eraseAll l R`. -/
@[simp] theorem eraseAllProgram_run (l R : List MacroVertex) : eraseAllProgram.run (l,R) = eraseAll l R := by
  unfold eraseAllProgram
  rw [boundedFold_run, eraseOne_foldl]
  intro consumed remaining _
  rw [stateAfter, eraseOne_foldl]
  have h1 := listBitEncoding_size_le_of_sublist VB (eraseAll_sublist consumed l)
  have h2 := prodBitEncoding_size VsB (listBitEncoding VB) (l,R)
  dsimp only at h2
  show VsB.size (eraseAll l consumed) ≤ 1 * ((prodBitEncoding VsB (listBitEncoding VB)).size (l,R) + 1) ^ 1
  rw [h2]
  have : VsB.size (eraseAll l consumed) ≤ VsB.size l := h1
  simp only [pow_one, one_mul]
  omega

/-! ## Renaming the ports -/

/-- The first component at the index of `e` among the second components is that of the first pair
with second component `e`. -/
theorem idxOf_snd_select : ∀ (pairs : List (ℕ × ℕ)) (e : ℕ),
    (pairs.map Prod.fst)[(pairs.map Prod.snd).idxOf e]? = (pairs.find? fun p => p.2 = e).map Prod.fst
  | [], _ => rfl
  | (a,b) :: rest, e => by
      by_cases h : b = e
      · subst h
        simp [List.idxOf_cons_self]
      · have hb : (b == e) = false := by simpa using h
        have ih := idxOf_snd_select rest e
        simp only [List.map_cons, List.idxOf_cons, hb, Bool.cond_false, List.getElem?_cons_succ, List.find?_cons,
          decide_eq_true_eq, h, ↓reduceIte, Bool.false_eq_true]
        simpa using ih

/-- **The renaming of a merge**: a ribbon identified with another takes its name. -/
def mergeRenameProgram : Program (ℕ × List (ℕ × ℕ)) ℕ (prodBitEncoding NB ribB) NB :=
  let key : Program (ℕ × List (ℕ × ℕ)) (ℕ × (List ℕ × List ℕ)) (prodBitEncoding NB ribB)
      (prodBitEncoding NB (prodBitEncoding (listBitEncoding NB) (listBitEncoding NB))) :=
    (projectFirst NB ribB).fanout (((mapFramedList (projectSecond NB NB)).comp (projectSecond NB ribB)).fanout
      ((mapFramedList (projectFirst NB NB)).comp (projectSecond NB ribB)))
  optCaseE ((firstOptionalValueForKey NB NB).comp key) (projectFirst NB _) (projectFirst NB ribB)

/-- Running the program `mergeRenameProgram` on `(e,pairs)` returns `mergeRename pairs e`. -/
@[simp] theorem mergeRenameProgram_run (e : ℕ) (pairs : List (ℕ × ℕ)) : mergeRenameProgram.run (e,pairs) = mergeRename pairs e := by
  have hpf : (projectFirst NB NB).run = Prod.fst := funext fun _ => rfl
  have hps : (projectSecond NB NB).run = Prod.snd := funext fun _ => rfl
  simp only [mergeRenameProgram, optCaseE_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, firstOptionalValueForKey_run, hpf, hps]
  rw [idxOf_snd_select, mergeRename]
  cases pairs.find? (fun p => p.2 = e) <;> rfl

/-- The renaming of the ports of a node by the identified pairs. -/
def renameNodeProgram : Program (MacroVertex × List (ℕ × ℕ)) MacroVertex (prodBitEncoding VB ribB) VB :=
  let port : Program ((ℕ × Bool) × List (ℕ × ℕ)) (ℕ × Bool) (prodBitEncoding PortB ribB) PortB :=
    (mergeRenameProgram.comp (((projectFirst NB BB).comp (projectFirst PortB ribB)).fanout (projectSecond PortB ribB))).fanout
      ((projectSecond NB BB).comp (projectFirst PortB ribB))
  ((projectFirst (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp (projectFirst VB ribB)).fanout
    ((mapFramedList port).comp ((attachRetainedToFramedList PortB ribB).comp
      (((projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp
        (projectFirst VB ribB)).fanout (projectSecond VB ribB))))

/-- Running the program `renameNodeProgram` on `(v,pairs)` returns `renameNode (mergeRename pairs) v`. -/
@[simp] theorem renameNodeProgram_run (v : MacroVertex) (pairs : List (ℕ × ℕ)) :
    renameNodeProgram.run (v,pairs) = renameNode (mergeRename pairs) v := by
  simp [renameNodeProgram, renameNode]

/-- **The renaming of the ports of a list of nodes** by the identified pairs. -/
def renameNodesProgram : Program (List MacroVertex × List (ℕ × ℕ)) (List MacroVertex) (prodBitEncoding VsB ribB) VsB :=
  (mapFramedList renameNodeProgram).comp (attachRetainedToFramedList VB ribB)

/-- Running the program `renameNodesProgram` on `(vs,pairs)` returns `vs.map (renameNode (mergeRename
pairs))`. -/
@[simp] theorem renameNodesProgram_run (vs : List MacroVertex) (pairs : List (ℕ × ℕ)) :
    renameNodesProgram.run (vs,pairs) = vs.map (renameNode (mergeRename pairs)) := by
  simp [renameNodesProgram]

/-! ## The merge of a region -/

/-- The input of a merge: the drawing, the region, the removed ribbons and the identified pairs. -/
abbrev MergeB : BitEncoding (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) :=
  prodBitEncoding MB (prodBitEncoding VsB (prodBitEncoding (listBitEncoding NB) ribB))

/-- The test of a kept ribbon: not removed and not identified with another. -/
def keptTestProgram : Program ((ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))) Bool
    (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (listBitEncoding NB) ribB)) BB :=
  let e : Program ((ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))) ℕ
      (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (listBitEncoding NB) ribB)) NB :=
    (projectFirst NB NB).comp (projectFirst _ _)
  bandProgram (notP (memP e ((projectFirst (listBitEncoding NB) ribB).comp (projectSecond _ _))))
    (notP (memP e ((mapFramedList (projectSecond NB NB)).comp ((projectSecond (listBitEncoding NB) ribB).comp
      (projectSecond _ _)))))

/-- Running the program `keptTestProgram` on `(r,(I,pairs))` returns `decide (r.1 ∉ I ∧ r.1 ∉ pairs.map
Prod.snd)`. -/
@[simp] theorem keptTestProgram_run (r : ℕ × ℕ) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    keptTestProgram.run (r,(I,pairs)) = decide (r.1 ∉ I ∧ r.1 ∉ pairs.map Prod.snd) := by
  have hps : (projectSecond NB NB).run = Prod.snd := funext fun _ => rfl
  simp only [keptTestProgram, bandProgram_run, notP_run, memP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, hps]
  by_cases h1 : r.1 ∈ I <;> by_cases h2 : r.1 ∈ pairs.map Prod.snd <;> simp [h1, h2]

/-- **The merge of a region** (`Macro.mergeRegion`): its ribbons removed, its nodes erased and the other ports
renamed by the identified pairs. -/
def mergeRegionProgram : Program (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) Macro MergeB MB :=
  let m : Program (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) Macro MergeB MB := projectFirst MB _
  let R : Program (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) (List MacroVertex) MergeB VsB :=
    (projectFirst VsB _).comp (projectSecond MB _)
  let ip : Program (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) (List ℕ × List (ℕ × ℕ)) MergeB
      (prodBitEncoding (listBitEncoding NB) ribB) :=
    (projectSecond VsB _).comp (projectSecond MB _)
  let pairs := (projectSecond (listBitEncoding NB) ribB).comp ip
  let ribs : Program (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) (List (ℕ × ℕ)) MergeB ribB :=
    (projectFirst ribB VsB).comp ((projectSecond WPB _).comp m)
  let nodes : Program (Macro × (List MacroVertex × (List ℕ × List (ℕ × ℕ)))) (List MacroVertex) MergeB VsB :=
    (projectSecond ribB VsB).comp ((projectSecond WPB _).comp m)
  let kept := (mapFramedList (projectFirst (prodBitEncoding NB NB) (prodBitEncoding (listBitEncoding NB) ribB))).comp
    ((filterFramedList keptTestProgram).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) _).comp (ribs.fanout ip)))
  ((projectFirst WPB _).comp m).fanout (kept.fanout (renameNodesProgram.comp ((eraseAllProgram.comp (nodes.fanout R)).fanout pairs)))

/-- Filtering pairs with a constant second component and projecting is filtering the first
components. -/
theorem filter_attach {α β : Type} (l : List α) (c : β) (f : α × β → Bool) :
    ((l.map fun a => (a,c)).filter f).map Prod.fst = l.filter fun a => f (a,c) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : f (a,c) = true
      · simp [h, ih]
      · simp only [List.map_cons, List.filter_cons, h]
        simpa using ih

/-- Running the program `mergeRegionProgram` on `(m,(R,(I,pairs)))` returns `m.mergeRegion R I pairs`. -/
@[simp] theorem mergeRegionProgram_run (m : Macro) (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) :
    mergeRegionProgram.run (m,(R,(I,pairs))) = m.mergeRegion R I pairs := by
  have hpf : (projectFirst (prodBitEncoding NB NB) (prodBitEncoding (listBitEncoding NB) ribB)).run = Prod.fst :=
    funext fun _ => rfl
  simp only [mergeRegionProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, filterFramedList_run, attachRetainedToFramedList_run, renameNodesProgram_run, eraseAllProgram_run, hpf]
  rw [filter_attach]
  simp only [keptTestProgram_run, Macro.mergeRegion]

/-! ## Renaming by two transpositions -/

/-- A transposition of two numbers applied to a number. -/
def swapProgram {I : Type} {eI : BitEncoding I} (a b x : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (eqP x a) b (ifProgram (eqP x b) a x)

/-- Running the program `swapProgram a b x` on `i` returns `Equiv.swap (a.run i) (b.run i) (x.run i)`. -/
@[simp] theorem swapProgram_run {I : Type} {eI : BitEncoding I} (a b x : Program I ℕ eI NB) (i : I) :
    (swapProgram a b x).run i = Equiv.swap (a.run i) (b.run i) (x.run i) := by
  simp only [swapProgram, ifProgram_run, eqP_run, Equiv.swap_apply_def]
  by_cases h1 : x.run i = a.run i <;> by_cases h2 : x.run i = b.run i <;> simp [h1, h2]

/-- The four numbers of two transpositions. -/
abbrev Sw4 := ℕ × ℕ × ℕ × ℕ

/-- The encoding of the four numbers of two transpositions. -/
abbrev sw4B : BitEncoding Sw4 := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))

/-- The renaming by the transposition of the first two numbers, then of the last two. -/
def swap2 (q : Sw4) : ℕ ≃ ℕ := (Equiv.swap q.1 q.2.1).trans (Equiv.swap q.2.2.1 q.2.2.2)

/-- The renaming of a number by two transpositions. -/
def swap2Program : Program (ℕ × Sw4) ℕ (prodBitEncoding NB sw4B) NB :=
  let q : Program (ℕ × Sw4) Sw4 (prodBitEncoding NB sw4B) sw4B := projectSecond NB sw4B
  let a := (projectFirst NB _).comp q
  let b := (projectFirst NB _).comp ((projectSecond NB _).comp q)
  let c := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp q))
  let d := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp q))
  swapProgram c d (swapProgram a b (projectFirst NB sw4B))

/-- Running the program `swap2Program` on `(e,q)` returns `swap2 q e`. -/
@[simp] theorem swap2Program_run (e : ℕ) (q : Sw4) : swap2Program.run (e,q) = swap2 q e := by
  simp [swap2Program, swap2, Equiv.trans_apply]

/-- **The renaming of a drawing by two transpositions** (`Macro.rename`). -/
def swapRenameProgram : Program (Macro × Sw4) Macro (prodBitEncoding MB sw4B) MB :=
  let m : Program (Macro × Sw4) Macro (prodBitEncoding MB sw4B) MB := projectFirst MB sw4B
  let q : Program (Macro × Sw4) Sw4 (prodBitEncoding MB sw4B) sw4B := projectSecond MB sw4B
  let rib : Program ((ℕ × ℕ) × Sw4) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) sw4B) (prodBitEncoding NB NB) :=
    (swap2Program.comp (((projectFirst NB NB).comp (projectFirst _ sw4B)).fanout (projectSecond _ sw4B))).fanout
      ((projectSecond NB NB).comp (projectFirst _ sw4B))
  let port : Program ((ℕ × Bool) × Sw4) (ℕ × Bool) (prodBitEncoding PortB sw4B) PortB :=
    (swap2Program.comp (((projectFirst NB BB).comp (projectFirst PortB sw4B)).fanout (projectSecond PortB sw4B))).fanout
      ((projectSecond NB BB).comp (projectFirst PortB sw4B))
  let node : Program (MacroVertex × Sw4) MacroVertex (prodBitEncoding VB sw4B) VB :=
    ((projectFirst (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp (projectFirst VB sw4B)).fanout
      ((mapFramedList port).comp ((attachRetainedToFramedList PortB sw4B).comp
        (((projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp
          (projectFirst VB sw4B)).fanout (projectSecond VB sw4B))))
  let ribs := (projectFirst ribB VsB).comp ((projectSecond WPB _).comp m)
  let nodes := (projectSecond ribB VsB).comp ((projectSecond WPB _).comp m)
  ((projectFirst WPB _).comp m).fanout
    (((mapFramedList rib).comp ((attachRetainedToFramedList (prodBitEncoding NB NB) sw4B).comp (ribs.fanout q))).fanout
      ((mapFramedList node).comp ((attachRetainedToFramedList VB sw4B).comp (nodes.fanout q))))

/-- Running the program `swapRenameProgram` on `(m,q)` returns `m.rename (swap2 q)`. -/
@[simp] theorem swapRenameProgram_run (m : Macro) (q : Sw4) : swapRenameProgram.run (m,q) = m.rename (swap2 q) := by
  simp [swapRenameProgram, Macro.rename, renameNode]

end SymPlGH.Record.Direct.CoreProg
