module

public import SymPlGH.Evaluation.Odd.Record.TokenMicro
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Programs for the token word of the expanded diagram

See Section 15. Costed
programs of the structured interface for the two folds of `TokenMicro.lean`: one layer
(`growProgram`), one operation of the tree fold (`microStepProgram`), one cap
(`capStepProgram`). The numbers indexed by the number of a degree are read from the constant lists of
the table (`lookupProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity.Structured

namespace TokenTable

variable (tt : TokenTable)

abbrev N_tokenPrograms := natBitEncoding
abbrev B_tokenPrograms := boolBitEncoding
abbrev TokenPrograms.LN := listBitEncoding natBitEncoding
open TokenPrograms
abbrev TokenPrograms.LLN := listBitEncoding (listBitEncoding natBitEncoding)
abbrev LBo := listBitEncoding boolBitEncoding
abbrev TokenPrograms.LBL := prodBitEncoding boolBitEncoding natBitEncoding
abbrev TokenPrograms.LB := listBitEncoding LBL
abbrev TokenPrograms.TK := prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
abbrev LT_tokenPrograms := listBitEncoding TK
abbrev TokenPrograms.BT := prodBitEncoding LB LT_tokenPrograms
abbrev GR := prodBitEncoding N_tokenPrograms (prodBitEncoding LBL (prodBitEncoding N_tokenPrograms LB))
abbrev GI := prodBitEncoding BT GR

/-- The entry `c` of the list of the shore `s`. -/
def lookupProgram {I : Type} {e : BitEncoding I} (tab : Bool → List ℕ) (s : Program I Bool e B_tokenPrograms)
    (c : Program I ℕ e N_tokenPrograms) : Program I ℕ e N_tokenPrograms :=
  ((selectFramedListGetD N_tokenPrograms 0).comp (c.fanout ((selectByBool LN).comp
    (s.fanout ((constant e LN (tab true)).fanout (constant e LN (tab false))))))).transport
    (fun i => (tab (s.run i))[c.run i]?.getD 0) (by
      intro i
      simp only [Program.comp_run, Program.fanout_run, selectFramedListGetD_run, selectByBool_run,
        constant_run]
      cases s.run i <;> rfl)

/-- Running the lookup program reads the table at the computed position, or `0`. -/
@[simp] theorem lookupProgram_run {I : Type} {e : BitEncoding I} (tab : Bool → List ℕ)
    (s : Program I Bool e B_tokenPrograms) (c : Program I ℕ e N_tokenPrograms) (i : I) :
    (lookupProgram tab s c).run i = (tab (s.run i))[c.run i]?.getD 0 := rfl

/-- The entry `c` of the entry `j` of the list of lists of the shore `s`. -/
def lookup2Program {I : Type} {e : BitEncoding I} (tab : Bool → List (List ℕ))
    (s : Program I Bool e B_tokenPrograms) (j c : Program I ℕ e N_tokenPrograms) : Program I ℕ e N_tokenPrograms :=
  ((selectFramedListGetD N_tokenPrograms 0).comp (c.fanout ((selectFramedListGetD LN []).comp (j.fanout
    ((selectByBool LLN).comp (s.fanout ((constant e LLN (tab true)).fanout
      (constant e LLN (tab false))))))))).transport
    (fun i => ((tab (s.run i))[j.run i]?.getD [])[c.run i]?.getD 0) (by
      intro i
      simp only [Program.comp_run, Program.fanout_run, selectFramedListGetD_run, selectByBool_run,
        constant_run]
      cases s.run i <;> rfl)

/-- Running the two-level lookup program reads the nested table at the computed positions, or `0`.
-/
@[simp] theorem lookup2Program_run {I : Type} {e : BitEncoding I} (tab : Bool → List (List ℕ))
    (s : Program I Bool e B_tokenPrograms) (j c : Program I ℕ e N_tokenPrograms) (i : I) :
    (lookup2Program tab s j c).run i = ((tab (s.run i))[j.run i]?.getD [])[c.run i]?.getD 0 := rfl

/-- The Boolean entry `c` of the list of the shore `s`. -/
def lookupBoolProgram {I : Type} {e : BitEncoding I} (tab : Bool → List Bool)
    (s : Program I Bool e B_tokenPrograms) (c : Program I ℕ e N_tokenPrograms) : Program I Bool e B_tokenPrograms :=
  ((selectFramedListGetD B_tokenPrograms false).comp (c.fanout ((selectByBool LBo).comp
    (s.fanout ((constant e LBo (tab true)).fanout (constant e LBo (tab false))))))).transport
    (fun i => (tab (s.run i))[c.run i]?.getD false) (by
      intro i
      simp only [Program.comp_run, Program.fanout_run, selectFramedListGetD_run, selectByBool_run,
        constant_run]
      cases s.run i <;> rfl)

/-- Running the Boolean lookup program reads the table at the computed position, or `false`. -/
@[simp] theorem lookupBoolProgram_run {I : Type} {e : BitEncoding I} (tab : Bool → List Bool)
    (s : Program I Bool e B_tokenPrograms) (c : Program I ℕ e N_tokenPrograms) (i : I) :
    (lookupBoolProgram tab s c).run i = (tab (s.run i))[c.run i]?.getD false := rfl

/-- The letter number of a label. -/
def legProgram : Program (Bool × ℕ) ℕ LBL N_tokenPrograms :=
  (lookupProgram tt.legs (projectFirst B_tokenPrograms N_tokenPrograms) (projectSecond B_tokenPrograms N_tokenPrograms)).transport tt.leg (by
    intro b; rfl)

/-- Running the leg program computes the leg token. -/
@[simp] theorem legProgram_run (b : Bool × ℕ) : tt.legProgram.run b = tt.leg b := rfl

/-- The letter number of a label after the edge maps of the left shore. -/
def capLegProgram : Program (Bool × ℕ) ℕ LBL N_tokenPrograms := by
  let sP := projectFirst B_tokenPrograms N_tokenPrograms
  let cP := projectSecond B_tokenPrograms N_tokenPrograms
  let isLeg := (ofFiniteDomain (prodBitEncoding B_tokenPrograms B_tokenPrograms) B_tokenPrograms (fun t => !t.1 && t.2)).comp
    (sP.fanout (equal.comp (cP.fanout (constant LBL N_tokenPrograms (tt.legDegree false)))))
  let one := constant LBL N_tokenPrograms (tt.leg (true, tt.oneDegree true))
  exact ((selectByBool N_tokenPrograms).comp (isLeg.fanout (one.fanout tt.legProgram))).transport tt.capLeg (by
    rintro ⟨sv, cv⟩
    simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, ofFiniteDomain_run, equal_run, constant_run, selectByBool_run, legProgram_run]
    unfold capLeg relabelN
    cases sv <;> by_cases h : cv = tt.legDegree false <;> simp [h])

/-- Running the cap leg program computes the cap leg token. -/
@[simp] theorem capLegProgram_run (b : Bool × ℕ) : tt.capLegProgram.run b = tt.capLeg b := rfl

/-- The guard test decides whether position `p` holds the label `ℓ`. -/
theorem guard_eq (bs : List (Bool × ℕ)) (p : ℕ) (ℓ : Bool × ℕ) :
    (decide (p < bs.length) && ((bs[p]?.getD (false, 0)).1 == ℓ.1) &&
      decide ((bs[p]?.getD (false, 0)).2 = ℓ.2)) = decide (bs[p]? = some ℓ) := by
  by_cases hp : p < bs.length
  · rw [List.getElem?_eq_getElem hp]
    obtain ⟨s, c⟩ := bs[p]
    obtain ⟨s', c'⟩ := ℓ
    cases s <;> cases s' <;> simp [hp]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hp]

/-- **One layer** as a program. -/
def growProgram :
    Program ((List (Bool × ℕ) × List ExprToken) × (ℕ × ((Bool × ℕ) × (ℕ × List (Bool × ℕ)))))
      (List (Bool × ℕ) × List ExprToken) GI BT := by
  let Bp := projectFirst BT GR
  let rest := projectSecond BT GR
  let bs := (projectFirst LB LT_tokenPrograms).comp Bp
  let toks := (projectSecond LB LT_tokenPrograms).comp Bp
  let p := (projectFirst N_tokenPrograms (prodBitEncoding LBL (prodBitEncoding N_tokenPrograms LB))).comp rest
  let r1 := (projectSecond N_tokenPrograms (prodBitEncoding LBL (prodBitEncoding N_tokenPrograms LB))).comp rest
  let ℓ := (projectFirst LBL (prodBitEncoding N_tokenPrograms LB)).comp r1
  let r2 := (projectSecond LBL (prodBitEncoding N_tokenPrograms LB)).comp r1
  let k := (projectFirst N_tokenPrograms LB).comp r2
  let v := (projectSecond N_tokenPrograms LB).comp r2
  let len := (lengthFramedList LBL).comp bs
  let inRange := lessThan.comp (p.fanout len)
  let cur := (selectFramedListGetD LBL (false, 0)).comp (p.fanout bs)
  let curS := (projectFirst B_tokenPrograms N_tokenPrograms).comp cur
  let curC := (projectSecond B_tokenPrograms N_tokenPrograms).comp cur
  let ℓS := (projectFirst B_tokenPrograms N_tokenPrograms).comp ℓ
  let ℓC := (projectSecond B_tokenPrograms N_tokenPrograms).comp ℓ
  let sameC := equal.comp (curC.fanout ℓC)
  let guard := (ofFiniteDomain (prodBitEncoding B_tokenPrograms (prodBitEncoding B_tokenPrograms (prodBitEncoding B_tokenPrograms B_tokenPrograms))) B_tokenPrograms
    (fun t => t.1 && (t.2.1 == t.2.2.1) && t.2.2.2)).comp
      (inRange.fanout (curS.fanout (ℓS.fanout sameC)))
  let left := (takeFramedList LBL).comp (p.fanout bs)
  let right := (dropVariableFramedList LBL).comp ((successor.comp p).fanout bs)
  let newBs := (appendFramedList LBL).comp (((appendFramedList LBL).comp (left.fanout v)).fanout right)
  let leftN := (mapFramedList tt.legProgram).comp left
  let rightN := (mapFramedList tt.legProgram).comp right
  let empty := constant GI LN []
  let t1 := (constant GI N_tokenPrograms 1).fanout leftN
  let t2 := (constant GI N_tokenPrograms 0).fanout ((singletonFramedList N_tokenPrograms).comp k)
  let t3 := (constant GI N_tokenPrograms 4).fanout empty
  let t4 := (constant GI N_tokenPrograms 1).fanout rightN
  let t6 := (constant GI N_tokenPrograms 3).fanout empty
  let block := (consFramedList TK).comp (t1.fanout ((consFramedList TK).comp (t2.fanout
    ((consFramedList TK).comp (t3.fanout ((consFramedList TK).comp (t4.fanout
      ((consFramedList TK).comp (t3.fanout ((singletonFramedList TK).comp t6))))))))))
  let newToks := (appendFramedList TK).comp (toks.fanout block)
  exact ((selectByBool BT).comp (guard.fanout ((newBs.fanout newToks).fanout Bp))).transport
    (fun i => tt.grow i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) (by
      rintro ⟨⟨bsv, toksv⟩, pv, ℓv, kv, vv⟩
      have hleg : tt.legProgram.run = tt.leg := rfl
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, lengthFramedList_run, lessThan_run,
        selectFramedListGetD_run, ofFiniteDomain_run, takeFramedList_run,
        dropVariableFramedList_run, successor_run, appendFramedList_run, mapFramedList_run,
        constant_run, singletonFramedList_run, consFramedList_run, selectByBool_run, equal_run,
        hleg]
      have hg := guard_eq bsv pv ℓv
      unfold grow
      by_cases h : bsv[pv]? = some ℓv
      · rw [show (decide (pv < bsv.length) && ((bsv[pv]?.getD (false, 0)).1 == ℓv.1) &&
          decide ((bsv[pv]?.getD (false, 0)).2 = ℓv.2)) = true by rw [hg]; simp [h]]
        simp [h, List.map_take, List.map_drop]
      · rw [show (decide (pv < bsv.length) && ((bsv[pv]?.getD (false, 0)).1 == ℓv.1) &&
          decide ((bsv[pv]?.getD (false, 0)).2 = ℓv.2)) = false by rw [hg]; simp [h]]
        simp [h])

/-- Running the grow program performs the grow step. -/
@[simp] theorem growProgram_run (B : List (Bool × ℕ) × List ExprToken) (p : ℕ) (ℓ : Bool × ℕ)
    (k : ℕ) (v : List (Bool × ℕ)) : (tt.growProgram).run (B, p, ℓ, k, v) = tt.grow B p ℓ k v :=
  rfl

abbrev ST_tokenPrograms := prodBitEncoding N_tokenPrograms BT
abbrev TokenPrograms.NN := prodBitEncoding N_tokenPrograms N_tokenPrograms
abbrev TokenPrograms.OP := prodBitEncoding N_tokenPrograms NN
abbrev MI := prodBitEncoding ST_tokenPrograms OP

/-- **One operation of the tree fold** as a program. -/
def microStepProgram : Program (MicroState × MicroOp) MicroState MI ST_tokenPrograms := by
  let Sp := projectFirst ST_tokenPrograms OP
  let opP := projectSecond ST_tokenPrograms OP
  let p := (projectFirst N_tokenPrograms BT).comp Sp
  let Bv := (projectSecond N_tokenPrograms BT).comp Sp
  let bs := (projectFirst LB LT_tokenPrograms).comp Bv
  let cur := (selectFramedListGetD LBL (false, 0)).comp (p.fanout bs)
  let s := (projectFirst B_tokenPrograms N_tokenPrograms).comp cur
  let c := (projectSecond B_tokenPrograms N_tokenPrograms).comp cur
  let tag := (projectFirst N_tokenPrograms NN).comp opP
  let a := (projectFirst N_tokenPrograms N_tokenPrograms).comp ((projectSecond N_tokenPrograms NN).comp opP)
  let j := (projectSecond N_tokenPrograms N_tokenPrograms).comp ((projectSecond N_tokenPrograms NN).comp opP)
  let label := fun (sp : Program (MicroState × MicroOp) Bool MI B_tokenPrograms)
    (cp : Program (MicroState × MicroOp) ℕ MI N_tokenPrograms) => sp.fanout cp
  let nil := constant MI LB []
  let single := fun (x : Program (MicroState × MicroOp) (Bool × ℕ) MI LBL) =>
    (singletonFramedList LBL).comp x
  let pairL := fun (x y : Program (MicroState × MicroOp) (Bool × ℕ) MI LBL) =>
    (consFramedList LBL).comp (x.fanout (single y))
  let legC := (ofFiniteDomain B_tokenPrograms N_tokenPrograms tt.legDegree).comp s
  let negS := (ofFiniteDomain B_tokenPrograms B_tokenPrograms (fun b => !b)).comp s
  let oneC := (ofFiniteDomain B_tokenPrograms N_tokenPrograms tt.oneDegree).comp negS
  -- the canonical degree of the charge of the carrier
  let cc := lookupProgram (fun _ => tt.canons) s c
  -- the split of a leg
  let nodeK := lookupProgram tt.legNodes s c
  let nextC := lookupProgram tt.nextDegrees s c
  let gNode := tt.growProgram.comp (Bv.fanout (p.fanout ((label s cc).fanout
    (nodeK.fanout (pairL (label s legC) (label s nextC))))))
  -- the edge map
  let gEdge := tt.growProgram.comp (Bv.fanout (p.fanout ((label s legC).fanout
    (((ofFiniteDomain B_tokenPrograms N_tokenPrograms tt.edgeMap).comp s).fanout (single (label negS oneC))))))
  -- the field `j`
  let fNode := lookup2Program tt.fieldNodes s j c
  let fRest := lookup2Program tt.fieldRests s j c
  let fChg := lookupProgram tt.fieldDegrees s j
  let fEff := lookupProgram tt.field s j
  let g1 := tt.growProgram.comp (Bv.fanout (p.fanout ((label s cc).fanout
    (fNode.fanout (pairL (label s fRest) (label s fChg))))))
  let gField := tt.growProgram.comp (g1.fanout ((successor.comp p).fanout ((label s fChg).fanout
    (fEff.fanout nil))))
  -- the counit
  let closable := lookupBoolProgram tt.closable s c
  let cK := lookupProgram tt.counits s c
  let gClose := (selectByBool BT).comp (closable.fanout ((tt.growProgram.comp (Bv.fanout
    (p.fanout ((label s cc).fanout (cK.fanout nil))))).fanout Bv))
  let r0 := p.fanout gNode
  let r1 := p.fanout gEdge
  let cond2 := equal.comp (a.fanout ((ofFiniteDomain B_tokenPrograms N_tokenPrograms shoreNat).comp s))
  let r2 := (selectByBool ST_tokenPrograms).comp (cond2.fanout ((p.fanout gField).fanout Sp))
  let r3 := p.fanout gClose
  let r4 := (successor.comp p).fanout gNode
  -- the edge map of the left shore at the current position
  let gEdgeF := tt.growProgram.comp (Bv.fanout (p.fanout ((constant MI LBL (false, tt.legDegree false)).fanout
    ((constant MI N_tokenPrograms (tt.edgeMap false)).fanout (constant MI LB [(true, tt.oneDegree true)])))))
  let r5 := (successor.comp p).fanout gEdgeF
  let r6 := (constant MI N_tokenPrograms 0).fanout Bv
  let isTag := fun i : ℕ => equal.comp (tag.fanout (constant MI N_tokenPrograms i))
  let sel := selectByBool ST_tokenPrograms
  let c6 := sel.comp ((isTag 6).fanout (r6.fanout Sp))
  let c5 := sel.comp ((isTag 5).fanout (r5.fanout c6))
  let c4 := sel.comp ((isTag 4).fanout (r4.fanout c5))
  let c3 := sel.comp ((isTag 3).fanout (r3.fanout c4))
  let c2 := sel.comp ((isTag 2).fanout (r2.fanout c3))
  let c1 := sel.comp ((isTag 1).fanout (r1.fanout c2))
  exact (sel.comp ((isTag 0).fanout (r0.fanout c1))).transport
    (fun i => tt.microStep i.1 i.2) (by
      rintro ⟨⟨pv, bsv, toksv⟩, tagv, av, kv⟩
      have hs : ((bsv[pv]?.getD (false, 0)).1) = shoreAt bsv pv := by
        unfold shoreAt; cases bsv[pv]? <;> rfl
      have hc : ((bsv[pv]?.getD (false, 0)).2) = degreeAt bsv pv := by
        unfold degreeAt; cases bsv[pv]? <;> rfl
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, selectFramedListGetD_run, ofFiniteDomain_run,
        consFramedList_run, singletonFramedList_run, constant_run, growProgram_run,
        successor_run, equal_run, selectByBool_run, lookupProgram_run, lookup2Program_run,
        lookupBoolProgram_run, hs, hc]
      rcases tagv with _ | _ | _ | _ | _ | _ | _ | tagv
      · simp [microStep, node, legNode, nextDegree, canonNum]
      · simp [microStep, edge]
      · simp [microStep, fieldStep, fieldNode, fieldRest, fieldDegree, fieldEff, canonNum]
      · by_cases h : (tt.closable (shoreAt bsv pv))[degreeAt bsv pv]?.getD false
        · simp [microStep, close, counit, isClosable, canonNum, h]
        · simp [microStep, close, isClosable, h]
      · simp [microStep, node, legNode, nextDegree, canonNum]
      · simp [microStep, edge]
      · simp [microStep]
      · simp [microStep])

/-- Running the micro step program performs the micro step. -/
@[simp] theorem microStepProgram_run (S : MicroState) (op : MicroOp) :
    (tt.microStepProgram).run (S, op) = tt.microStep S op := rfl

abbrev TokenPrograms.CS := prodBitEncoding LN (prodBitEncoding LB (prodBitEncoding LT_tokenPrograms LT_tokenPrograms))
abbrev TokenPrograms.CI := prodBitEncoding CS N_tokenPrograms

/-- **One cap of the cap fold** as a program. -/
def capStepProgram : Program (CapState × ℕ) CapState CI CS := by
  let Cp := projectFirst CS N_tokenPrograms
  let e := projectSecond CS N_tokenPrograms
  let es := (projectFirst LN (prodBitEncoding LB (prodBitEncoding LT_tokenPrograms LT_tokenPrograms))).comp Cp
  let r := (projectSecond LN (prodBitEncoding LB (prodBitEncoding LT_tokenPrograms LT_tokenPrograms))).comp Cp
  let bs := (projectFirst LB (prodBitEncoding LT_tokenPrograms LT_tokenPrograms)).comp r
  let tc := (projectSecond LB (prodBitEncoding LT_tokenPrograms LT_tokenPrograms)).comp r
  let toks := (projectFirst LT_tokenPrograms LT_tokenPrograms).comp tc
  let cl := (projectSecond LT_tokenPrograms LT_tokenPrograms).comp tc
  let i := (firstIndexFramedList N_tokenPrograms).comp (e.fanout es)
  let i2 := successor.comp (successor.comp i)
  let s := (projectFirst B_tokenPrograms N_tokenPrograms).comp ((selectFramedListGetD LBL (false, 0)).comp (i.fanout bs))
  let es' := (appendFramedList N_tokenPrograms).comp (((takeFramedList N_tokenPrograms).comp (i.fanout es)).fanout
    ((dropVariableFramedList N_tokenPrograms).comp (i2.fanout es)))
  let left := (takeFramedList LBL).comp (i.fanout bs)
  let right := (dropVariableFramedList LBL).comp (i2.fanout bs)
  let bs' := (appendFramedList LBL).comp (left.fanout right)
  let empty := constant CI LN []
  let t1 := (constant CI N_tokenPrograms 1).fanout ((mapFramedList tt.capLegProgram).comp left)
  let t2 := (constant CI N_tokenPrograms 0).fanout ((singletonFramedList N_tokenPrograms).comp
    ((ofFiniteDomain B_tokenPrograms N_tokenPrograms tt.edgeCap).comp s))
  let t3 := (constant CI N_tokenPrograms 4).fanout empty
  let t4 := (constant CI N_tokenPrograms 1).fanout ((mapFramedList tt.capLegProgram).comp right)
  let block := (consFramedList TK).comp (t1.fanout ((consFramedList TK).comp (t2.fanout
    ((consFramedList TK).comp (t3.fanout ((consFramedList TK).comp (t4.fanout
      ((singletonFramedList TK).comp t3))))))))
  let toks' := (appendFramedList TK).comp (toks.fanout block)
  let cl' := (consFramedList TK).comp (((constant CI N_tokenPrograms 3).fanout empty).fanout cl)
  exact (es'.fanout (bs'.fanout (toks'.fanout cl'))).transport
    (fun i => tt.capMicroStep i.1 i.2) (by
      rintro ⟨⟨esv, bsv, toksv, clv⟩, ev⟩
      have hs : ∀ i, ((bsv[i]?.getD (false, 0)).1) = shoreAt bsv i := by
        intro i; unfold shoreAt; cases bsv[i]? <;> rfl
      have hleg : tt.capLegProgram.run = tt.capLeg := rfl
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, firstIndexFramedList_run, successor_run,
        selectFramedListGetD_run, appendFramedList_run, takeFramedList_run,
        dropVariableFramedList_run, mapFramedList_run, constant_run, singletonFramedList_run,
        consFramedList_run, ofFiniteDomain_run, hleg, hs]
      simp [capMicroStep, List.map_take, List.map_drop])

/-- Running the cap step program performs the cap micro step. -/
@[simp] theorem capStepProgram_run (C : CapState) (e : ℕ) :
    (tt.capStepProgram).run (C, e) = tt.capMicroStep C e := rfl

end TokenTable

end SymPlGH.Evaluation.Odd.Record
