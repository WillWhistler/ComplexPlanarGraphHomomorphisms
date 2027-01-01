module

public import SymPlGH.Even.Direct.Cut.CutReadsP1

/-!
# The segments at the word nodes of an owner as programs

See Section 14. The leaves of an owner recipe are its postfix tokens below the composites
(`leavesOf_eq_toks`); the offset of a leaf is the sum of the numbers of word nodes of the leaves before it, read off
the table of word nodes (`wcT`). One pass over the enumerated leaf tokens gives the segments at the word nodes of the
owner (`ownerSegsProgram`, `ownerSegsProgram_run`) and at its inputs (`ownerInSegsProgram`, `ownerInSegsProgram_run`); at a word origin of a
key they are read in the context of the recipe of the vertex (`RCx`, `wordSegsProgram`, `wordInSegProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB ifProgram ifProgram_run andP andP_run optCase optCase_run kindProgram
  WInfo winfo windowsOf WIB wIsB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram
  flatMapWithProgram_run filterWithProgram filterWithProgram_run enumProgram enumProgram_run sumNP sumNP_run exprTokensP exprTokensP_run lookupDP
  lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run ltP ltP_run singleProgram
  singleProgram_run consP consP_run appP appP_run isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cLenProgram cLenProgram_run jctxProgram jctxProgram_run)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The leaves as tokens -/

/-- The postfix tokens of the leaves of a recipe. -/
def leafToks (r : Recipe) : List Token := r.serialize.filter fun t => decide (t.1 < 4)

/-- **The leaves of a recipe are read off its postfix tokens below the composites.** -/
theorem leavesOf_eq_toks : ∀ r : Recipe, leavesOf r = (leafToks r).map leafExpr
  | .coupon _ _ _ => by simp [leavesOf, leafToks, Expr.serialize, leafExpr]
  | .identity _ => by simp [leavesOf, leafToks, Expr.serialize, leafExpr]
  | .cup _ => by simp [leavesOf, leafToks, Expr.serialize, leafExpr]
  | .cap _ => by simp [leavesOf, leafToks, Expr.serialize, leafExpr]
  | .comp f g => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, leavesOf_eq_toks f, leavesOf_eq_toks g]
      simp [leafToks, Expr.serialize, List.filter_append]
  | .tensor f g => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, leavesOf_eq_toks f, leavesOf_eq_toks g]
      simp [leafToks, Expr.serialize, List.filter_append]

/-- The number of word nodes of a leaf token, from the table (`wcL`). -/
def wcT (wct : List (ℕ × ℕ)) (t : Token) : ℕ :=
  if t.1 = 0 then (wct.lookup t.2.2.2).getD 0 else if t.1 = 1 then 1 else if t.1 = 2 then 1
  else (wct.lookup t.2.1).getD 0

/-- The word count of a leaf token is the word count of its leaf expression. -/
theorem wcT_eq (wct : List (ℕ × ℕ)) (t : Token) : wcT wct t = wcL wct (leafExpr t) := by
  obtain ⟨tg, a, s, u⟩ := t
  unfold wcT leafExpr
  match tg with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => simp [wcL]

/-- An indexed map is a map over the range of the length. -/
theorem mapIdx_eq_range {α β : Type} (l : List α) (d : α) (f : ℕ → α → β) :
    l.mapIdx f = (List.range l.length).map fun k => f k (l.getD k d) :=
  List.ext_getElem (by simp) fun i h1 h2 => by
    simp only [List.length_mapIdx] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

section OwnerToks

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail0 : Bool) (c : JCtx) (base0 : ℕ)
  (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)
  (wins : List WInfo) (wct iwt : List (ℕ × ℕ))

/-- **The segments at the word nodes of an owner by its leaf tokens.** -/
theorem ownerSegsK_eq_toks (r : Recipe) :
    ownerSegsK rail0 c base0 listOne kd tl xt bw K wins wct iwt r =
      (List.range (leafToks r).length).flatMap fun k =>
        leafSegsK rail0 c base0 listOne kd tl xt bw K wins wct (fun _ _ t => (iwt.lookup t).getD 0)
          (((leafToks r).take k).map (wcT wct)).sum (leafExpr ((leafToks r).getD k (0, 0, 0, 0))) := by
  unfold ownerSegsK
  rw [leavesOf_eq_toks, withOffs_eq, mapIdx_eq_range _ (leafExpr (0, 0, 0, 0)), List.flatMap_map, List.length_map]
  refine List.flatMap_congr fun k _ => ?_
  have hw : ((leafToks r).take k).map (wcL wct ∘ leafExpr) = ((leafToks r).take k).map (wcT wct) :=
    List.map_congr_left fun t _ => (wcT_eq wct t).symm
  simp only [List.getD_map, ← List.map_take, List.map_map, Nat.zero_add, hw]

/-- **The segments at the inputs of an owner by its leaf tokens.** -/
theorem ownerInSegsK_eq_toks (r : Recipe) :
    ownerInSegsK (R := R) c base0 listOne tl wct iwt r =
      (List.range (leafToks r).length).flatMap fun k =>
        leafInSegsK c base0 listOne tl (fun _ _ t => (iwt.lookup t).getD 0) (((leafToks r).take k).map (wcT wct)).sum
          (leafExpr ((leafToks r).getD k (0, 0, 0, 0))) := by
  unfold ownerInSegsK
  rw [leavesOf_eq_toks, withOffs_eq, mapIdx_eq_range _ (leafExpr (0, 0, 0, 0)), List.flatMap_map, List.length_map]
  refine List.flatMap_congr fun k _ => ?_
  have hw : ((leafToks r).take k).map (wcL wct ∘ leafExpr) = ((leafToks r).take k).map (wcT wct) :=
    List.map_congr_left fun t _ => (wcT_eq wct t).symm
  simp only [List.getD_map, ← List.map_take, List.map_map, Nat.zero_add, hw]

end OwnerToks

/-! ## The programs of an owner -/

section OwnerProgs

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (listOneP : Program ℕ Bool NB BB)
  (kdP : Program ℕ ℕ NB NB) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- The number of word nodes of a leaf token as a program (`wcT`). -/
def wcTP {I : Type} {eI : BitEncoding I} (t : Program I Token eI tokenBits) (wct : Program I (List (ℕ × ℕ)) eI PLB) :
    Program I ℕ eI NB :=
  ifProgram (isNatProgram (fstK t) 0) (lookupDP (sndK (sndK (sndK t))) wct (natProgram 0))
    (ifProgram (isNatProgram (fstK t) 1) (natProgram 1) (ifProgram (isNatProgram (fstK t) 2) (natProgram 1) (lookupDP (fstK (sndK t)) wct (natProgram 0))))

/-- Running the program `wcTP t wct` on `i` returns `wcT (wct.run i) (t.run i)`. -/
@[simp] theorem wcTP_run {I : Type} {eI : BitEncoding I} (t : Program I Token eI tokenBits)
    (wct : Program I (List (ℕ × ℕ)) eI PLB) (i : I) : (wcTP t wct).run i = wcT (wct.run i) (t.run i) := by
  simp only [wcTP, ifProgram_run, isNatProgram_run, fstK_run, sndK_run, lookupDP_run, natProgram_run, wcT]
  by_cases h0 : (t.run i).1 = 0
  · simp [h0]
  · by_cases h1 : (t.run i).1 = 1
    · simp [h1]
    · by_cases h2 : (t.run i).1 = 2 <;> simp [h0, h1, h2]

/-- The input of the programs of an owner: its recipe and the context of its leaves. -/
abbrev OSIn := Recipe × LCx
/-- The encoding of the input of the programs of an owner. -/
abbrev oSInB : BitEncoding OSIn := prodBitEncoding exprBits lCxB

/-- The leaf tokens of the recipe of an owner. -/
def ownerLeafToksProgram : Program OSIn (List Token) oSInB (listBitEncoding tokenBits) :=
  filterWithProgram (exprTokensP.comp (projectFirst _ _)) (ltP (fstK (entProgram tokenBits)) (natProgram 4))

/-- Running the program `ownerLeafToksProgram` on `x` returns `leafToks x.1`. -/
@[simp] theorem ownerLeafToksProgram_run (x : OSIn) : ownerLeafToksProgram.run x = leafToks x.1 := by
  simp [ownerLeafToksProgram, leafToks]

/-- The leaf token at an enumerated place with its offset, and the context. -/
def leafAtP : Program ((ℕ × Token) × OSIn) LIn (prodBitEncoding (prodBitEncoding NB tokenBits) oSInB) lInB :=
  let wcs : Program OSIn (List ℕ) oSInB (listBitEncoding NB) :=
    mapWithProgram ownerLeafToksProgram (wcTP (entProgram tokenBits) (inProgram (fstK (sndK (sndK (projectSecond exprBits lCxB))))))
  ((sndK (entProgram _)).fanout (sumTakeProgram (fstK (entProgram _)) (inProgram wcs))).fanout (inProgram (projectSecond exprBits lCxB))

/-- Running the program `leafAtP` on `((k, t), x)` returns `((t, (((leafToks x.1).take k).map (wcT
x.2.2.2.1)).sum), x.2)`. -/
theorem leafAtP_run (k : ℕ) (t : Token) (x : OSIn) :
    leafAtP.run ((k, t), x) = ((t, (((leafToks x.1).take k).map (wcT x.2.2.2.1)).sum), x.2) := by
  simp only [leafAtP, Program.fanout_run, sndK_run, fstK_run, entProgram_run, sumTakeProgram_run, inProgram_run, mapWithProgram_run,
    ownerLeafToksProgram_run, wcTP_run, projectSecond_run, ← List.map_take]

/-- **The segments at the word nodes of an owner as a program**, input `(recipe, context)` (`ownerSegsK`). -/
def ownerSegsProgram : Program OSIn (List (ℕ × List (ReadSeg R))) oSInB (kSB R) :=
  flatMapWithProgram (enumProgram ownerLeafToksProgram) ((leafSegsProgram railP listOneP kdP tl xt bw K).comp leafAtP)

/-- Running the program `ownerSegsProgram railP listOneP kdP tl xt bw K` on `(r, x)` returns the value of
`ownerSegsK` given in the statement. -/
theorem ownerSegsProgram_run (r : Recipe) (x : LCx) :
    (ownerSegsProgram railP listOneP kdP tl xt bw K).run (r, x) =
      ownerSegsK (railP.run (0, false)) x.1.1 x.1.2 listOneP.run kdP.run tl xt bw K x.2.1 x.2.2.1 x.2.2.2 r := by
  rw [ownerSegsK_eq_toks]
  simp only [ownerSegsProgram, flatMapWithProgram_run, enumProgram_run, ownerLeafToksProgram_run, Program.comp_run]
  rw [CutGraph.mapIdx_pair_eq_range _ (0, 0, 0, 0), List.flatMap_map]
  refine List.flatMap_congr fun k _ => ?_
  rw [leafAtP_run]
  exact leafSegsProgram_run railP listOneP kdP tl xt bw K _ _ _ _ _ _ _

/-- **The segment at the input of a leaf as a program** (`leafInSegsK`). -/
def leafInSegsProgram : Program LIn (List (ℕ × ReadSeg R)) lInB (listBitEncoding (prodBitEncoding NB (readSegBits R))) :=
  let y : Program LIn LIn lInB lInB := Program.identity _
  ifProgram (andP (isNatProgram (lTag y) 0) (andP (listOneP.comp (lA y)) (eqNP (lA y) (natProgram tl))))
    (singleProgram ((addP (lO y) (capWcProgram (lIwt y) (lT y))).fanout (runKP (lC y) (lB y) (lS y) (cLenProgram (lC y) (lS y))
      (constant _ BB false) (constant _ BB false) (constant _ BB false))))
    (constant _ _ [])

/-- Running the program `leafInSegsProgram listOneP tl` on `((t, o), ((c, base0), (wins, (wct, iwt))))`
returns the value of `leafInSegsK` given in the statement. -/
theorem leafInSegsProgram_run (t : Token) (o : ℕ) (c : JCtx) (base0 : ℕ) (wins : List WInfo) (wct iwt : List (ℕ × ℕ)) :
    (leafInSegsProgram (R := R) listOneP tl).run ((t, o), ((c, base0), (wins, (wct, iwt)))) =
      leafInSegsK c base0 listOneP.run tl (fun _ _ t => (iwt.lookup t).getD 0) o (leafExpr t) := by
  obtain ⟨tg, a, s, u⟩ := t
  have hy : ∀ x : LIn, (Program.identity lInB).run x = x := fun _ => rfl
  simp only [leafInSegsProgram, ifProgram_run, andP_run, isNatProgram_run, lTag_run, lA_run, Program.comp_run, eqNP_run, natProgram_run,
    hy, singleProgram_run, Program.fanout_run, lO_run, runKP_run, lC_run, lB_run, lS_run, cLenProgram_run, constant_run, addP_run,
    capWcProgram_run, lIwt_run, lT_run]
  by_cases h0 : tg = 0
  · subst h0
    simp only [decide_true, Bool.true_and, leafExpr, leafInSegsK]
    by_cases h1 : listOneP.run a = true
    · by_cases h2 : a = tl
      · simp [h2]
      · simp [h2]
    · simp [h1]
  · simp only [h0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold leafExpr
    match tg, h0 with
    | 1, _ => rfl
    | 2, _ => rfl
    | n + 3, _ => rfl

/-- **The segments at the inputs of an owner as a program**, input `(recipe, context)` (`ownerInSegsK`). -/
def ownerInSegsProgram : Program OSIn (List (ℕ × ReadSeg R)) oSInB (listBitEncoding (prodBitEncoding NB (readSegBits R))) :=
  flatMapWithProgram (enumProgram ownerLeafToksProgram) ((leafInSegsProgram listOneP tl).comp leafAtP)

/-- Running the program `ownerInSegsProgram (R := R) listOneP tl` on `(r, x)` returns `ownerInSegsK x.1.1
x.1.2 listOneP.run tl x.2.2.1 x.2.2.2 r`. -/
theorem ownerInSegsProgram_run (r : Recipe) (x : LCx) :
    (ownerInSegsProgram (R := R) listOneP tl).run (r, x) = ownerInSegsK x.1.1 x.1.2 listOneP.run tl x.2.2.1 x.2.2.2 r := by
  rw [ownerInSegsK_eq_toks]
  simp only [ownerInSegsProgram, flatMapWithProgram_run, enumProgram_run, ownerLeafToksProgram_run, Program.comp_run]
  rw [CutGraph.mapIdx_pair_eq_range _ (0, 0, 0, 0), List.flatMap_map]
  refine List.flatMap_congr fun k _ => ?_
  rw [leafAtP_run]
  exact leafInSegsProgram_run listOneP tl _ _ _ _ _ _ _

end OwnerProgs

end SymPlGH.Record.Direct.CutGraph
