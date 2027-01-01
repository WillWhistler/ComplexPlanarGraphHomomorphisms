module

public import SymPlGH.Even.Direct.StrandPortProgram

/-!
# The direction of a letter of an owner recipe as a program

See Section 17. The direction of a letter of an owner recipe under the labelling of the owner
(`ownerLab`) is computed by
the searches on the band system of the doubled ends of its recipe (`ownerDirProgram`, `ownerDirProgram_run`): the end
with a number (`endAtP`), the numbers of the states of the ends (`endCoordProgram`), the two direction tests (`crossDirProgram`,
`circDirProgram`) and the preference of the starts (`prefProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB WPB sysB SlB vertB tableB RB ifProgram ifProgram_run eqP ltP leP andP optCase
  optCase_run markOneProgram markOneProgram_run crossTwoProgram crossTwoProgram_run firstMarkedProgram
  firstMarkedProgram_run srcProgram srcProgram_run startOnProgram startOnProgram_run lenOfProgram lenOfProgram_run
  markOfProgram markOfProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natMulProgram
  natMulProgram_run filterWithProgram filterWithProgram_run lengthProgram lengthProgram_run memP memP_run exprTokensP exprTokensP_run flatMapWithProgram
  flatMapWithProgram_run bandProgram bandProgram_run borProgram borProgram_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cRbProgram cRbProgram_run cLenProgram cLenProgram_run retainedAtCProgram
  retainedAtCProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run singleProgram singleProgram_run consP
  consP_run optMapProgram optMapProgram_run)

variable {I : Type} {eI : BitEncoding I}

/-! ## Ends and numbers -/

/-- **The end with a number**, from the context of the letters. -/
def endAtP (c : Program I JCtx eI jCtxB) (h : Program I ℕ eI NB) : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB :=
  ifProgram (ltP h (cNret c)) ((retainedAtCProgram.comp (h.fanout c)).fanout (constant _ BB false))
    ((retainedAtCProgram.comp ((subP h (cNret c)).fanout c)).fanout (constant _ BB true))

/-- Under `h` and `hc` and `hh`, running the program `endAtP c h` on `i` returns `Expr.endAt ws (fun
_ => false) r (h.run i)`. -/
theorem endAtP_run (c : Program I JCtx eI jCtxB) (h : Program I ℕ eI NB) (i : I) {ws : WordProgram} {r : Expr}
    (hc : c.run i = ctxOf (fun _ => false) ws r) (hh : h.run i < 2 * (Expr.positions ws r).length) :
    (endAtP c h).run i = Expr.endAt ws (fun _ => false) r (h.run i) := by
  simp only [endAtP, ifProgram_run, ltP, Program.comp_run, Program.fanout_run, lessThan_run, cNret_run, hc,
    retainedAtCProgram_run, subP_run, constant_run, ctx_nret_noRail]
  rw [JoinProg.retainedAtC_eq Expr.noRail_dual, JoinProg.retainedAtC_eq Expr.noRail_dual]
  unfold Expr.endAt Expr.retainedAt
  rw [Expr.retained_noRail]
  by_cases h1 : h.run i < (Expr.positions ws r).length
  · simp only [h1, decide_true, ↓reduceIte]
    rw [ite_eq_left (show h.run i < 2 * (Expr.positions ws r).length by omega)]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left (show h.run i - (Expr.positions ws r).length < 2 * (Expr.positions ws r).length by omega)]

/-- **The number of a state of an end**, from the context of the letters. -/
def endCoordProgram (c : Program I JCtx eI jCtxB) (e : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (u : Bool) :
    Program I ℕ eI NB :=
  let w : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp e)
  let j : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp e)
  let b : Program I Bool eI BB := (projectSecond _ BB).comp e
  addP (if u then natMulProgram (natProgram 2) (cNret c) else natProgram 0) (addP (ifProgram b (cNret c) (natProgram 0)) (cRbProgram c w j))

/-- Under `hc` and `he`, running the program `endCoordProgram c e u` on `i` returns `Expr.stateCoord ws
(fun _ => false) r (e.run i, u)`. -/
theorem endCoordProgram_run (c : Program I JCtx eI jCtxB) (e : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (u : Bool)
    (i : I) {ws : WordProgram} {r : Expr} (hc : c.run i = ctxOf (fun _ => false) ws r)
    (he : (e.run i).1 ∈ Expr.positions ws r) :
    (endCoordProgram c e u).run i = Expr.stateCoord ws (fun _ => false) r (e.run i, u) := by
  cases u <;>
  · simp only [endCoordProgram, addP_run, natMulProgram_run, natProgram_run, cNret_run, ifProgram_run, cRbProgram_run, Program.comp_run,
      projectFirst_run, projectSecond_run, hc, Bool.false_eq_true, ↓reduceIte]
    generalize e.run i = ee at he ⊢
    obtain ⟨⟨w, j⟩, b⟩ := ee
    obtain ⟨w', hw, hxw⟩ := List.mem_flatMap.mp he
    obtain ⟨hww, hj⟩ := (Expr.mem_posWord ws).mp hxw
    simp only at hww hj
    subst hww
    rw [Expr.stateCoord_noRail_letter hw hj, ctx_nret_noRail, ctx_rb_noRail, Expr.retBefore_noRail w j hj.le]
    cases b <;> simp

/-- **The number of the first end of a letter followed through it**, from the context of the letters. -/
def zCoordProgram (c : Program I JCtx eI jCtxB) (z : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) : Program I ℕ eI NB :=
  addP (natMulProgram (natProgram 2) (cNret c)) (cRbProgram c ((projectFirst NB NB).comp z) ((projectSecond NB NB).comp z))

/-- Under `hc` and `hz`, running the program `zCoordProgram c z` on `i` returns `Expr.stateCoord ws (fun _
=> false) r ((z.run i, false), true)`. -/
theorem zCoordProgram_run (c : Program I JCtx eI jCtxB) (z : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I)
    {ws : WordProgram} {r : Expr} (hc : c.run i = ctxOf (fun _ => false) ws r) (hz : z.run i ∈ Expr.positions ws r) :
    (zCoordProgram c z).run i = Expr.stateCoord ws (fun _ => false) r ((z.run i, false), true) := by
  simp only [zCoordProgram, addP_run, natMulProgram_run, natProgram_run, cNret_run, cRbProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, hc]
  exact startCoord_eq hz

/-- **The singleton block of a number.** -/
def oneBlockProgram (x : Program I ℕ eI NB) : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding SlB) :=
  singleProgram (x.fanout ((natProgram 1).fanout (constant _ BB true)))

/-- Running the program `oneBlockProgram x` on `i` returns `[(x.run i, 1, true)]`. -/
@[simp] theorem oneBlockProgram_run (x : Program I ℕ eI NB) (i : I) : (oneBlockProgram x).run i = [(x.run i, 1, true)] := by
  simp [oneBlockProgram]

/-- The coordinates of one block of length one are its start. -/
theorem blockCoords_one (c : ℕ) : blockCoords [(c, 1, true)] = [c] := by
  simp [blockCoords]

/-- **The direction test with two ends crossed** as a program. -/
def crossDirProgram (E : Program I (System Bool) eI sysB) (c : Program I JCtx eI jCtxB)
    (T f : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (z : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) :
    Program I Bool eI BB :=
  let C : Program I (System Bool) eI sysB :=
    crossTwoProgram.comp (((endCoordProgram c T false).fanout (endCoordProgram c f false)).fanout E)
  let Mc : Program I (System Bool) eI sysB := markOneProgram.comp ((endCoordProgram c T true).fanout C)
  (optionIsSome NB).comp (firstMarkedProgram.comp (Mc.fanout (oneBlockProgram (zCoordProgram c z))))

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

/-- Under `hr` and `hE` and `hc` and `hT` and `hf` and `hne` and `hz`, running the program
`crossDirProgram E c T f z` on `i` returns `Expr.crossDir TP ws r (T.run i) (f.run i) (z.run i)`. -/
theorem crossDirProgram_run (E : Program I (System Bool) eI sysB) (c : Program I JCtx eI jCtxB)
    (T f : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (z : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I)
    {ws : WordProgram} {r : Expr} (hr : r.CircleTyped ws listOne tsrc)
    (hE : E.run i = Expr.endBands ws (fun _ => false) TP r) (hc : c.run i = ctxOf (fun _ => false) ws r)
    (hT : (T.run i).1 ∈ Expr.positions ws r) (hf : (f.run i).1 ∈ Expr.positions ws r) (hne : T.run i ≠ f.run i)
    (hz : z.run i ∈ Expr.positions ws r) :
    (crossDirProgram E c T f z).run i = Expr.crossDir TP ws r (T.run i) (f.run i) (z.run i) := by
  have hE' := Expr.endBands_noRail TP hr
  have hret : ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ Expr.positions ws r → e.1 ∈ Expr.retained ws (fun _ => false) r :=
    fun h => by rw [Expr.retained_noRail]; exact h
  have hcT := Expr.stateCoord_noRail_lt TP hr (s := (T.run i, false)) hT
  have hcf := Expr.stateCoord_noRail_lt TP hr (s := (f.run i, false)) hf
  have hcne : Expr.stateCoord ws (fun _ => false) r (T.run i, false) ≠
      Expr.stateCoord ws (fun _ => false) r (f.run i, false) :=
    fun e => hne (congrArg Prod.fst (Expr.stateCoord_inj (hret hT) (hret hf) e))
  obtain ⟨hCwf, hCsize, -⟩ := System.crossTwo_spec hE'.1 hcT hcf hcne
  have hT1 : Expr.stateCoord ws (fun _ => false) r (T.run i, true) <
      ((Expr.endBands ws (fun _ => false) TP r).crossTwo (Expr.stateCoord ws (fun _ => false) r (T.run i, false))
        (Expr.stateCoord ws (fun _ => false) r (f.run i, false))).size := by
    rw [hCsize]; exact Expr.stateCoord_noRail_lt TP hr (s := (T.run i, true)) hT
  have hMwf := (System.markOne_spec hCwf hT1).1
  simp only [crossDirProgram, Program.comp_run, Program.fanout_run, optionIsSome_run, oneBlockProgram_run]
  rw [endCoordProgram_run c T false i hc hT, endCoordProgram_run c f false i hc hf, endCoordProgram_run c T true i hc hT,
    zCoordProgram_run c z i hc hz, hE, crossTwoProgram_run, markOneProgram_run, firstMarkedProgram_run hMwf,
    blockCoords_one]
  rfl

/-- **The direction test on a circle** as a program. -/
def circDirProgram (E : Program I (System Bool) eI sysB) (c : Program I JCtx eI jCtxB)
    (y z : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) : Program I Bool eI BB :=
  (optionIsSome NB).comp (firstMarkedProgram.comp ((markOneProgram.comp ((zCoordProgram c y).fanout E)).fanout
    (oneBlockProgram (zCoordProgram c z))))

/-- Under `hr` and `hE` and `hc` and `hy` and `hz`, running the program `circDirProgram E c y z` on `i`
returns `Expr.circDir TP ws r (y.run i) (z.run i)`. -/
theorem circDirProgram_run (E : Program I (System Bool) eI sysB) (c : Program I JCtx eI jCtxB)
    (y z : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I) {ws : WordProgram} {r : Expr}
    (hr : r.CircleTyped ws listOne tsrc) (hE : E.run i = Expr.endBands ws (fun _ => false) TP r)
    (hc : c.run i = ctxOf (fun _ => false) ws r) (hy : y.run i ∈ Expr.positions ws r)
    (hz : z.run i ∈ Expr.positions ws r) :
    (circDirProgram E c y z).run i = Expr.circDir TP ws r (y.run i) (z.run i) := by
  have hMwf := (System.markOne_spec (Expr.endBands_noRail TP hr).1
    (Expr.stateCoord_noRail_lt TP hr (s := ((y.run i, false), true)) hy)).1
  simp only [circDirProgram, Program.comp_run, Program.fanout_run, optionIsSome_run, oneBlockProgram_run]
  rw [zCoordProgram_run c y i hc hy, zCoordProgram_run c z i hc hz, hE, markOneProgram_run, firstMarkedProgram_run hMwf,
    blockCoords_one]
  rfl

/-! ## The preference of the starts -/

/-- **The coupons of a recipe** as a program. -/
def triplesP (r : Program I Expr eI exprBits) :
    Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  let E := prodBitEncoding tokenBits eI
  let t : Program (Token × I) Token E tokenBits := entProgram _
  flatMapWithProgram (exprTokensP.comp r) (ifProgram (eqP ((projectFirst _ _).comp t) (natProgram 0))
    (singleProgram ((projectSecond _ _).comp t)) (constant E _ []))

/-- Running the program `triplesP r` on `i` returns `recipeTriples (r.run i)`. -/
@[simp] theorem triplesP_run (r : Program I Expr eI exprBits) (i : I) :
    (triplesP r).run i = recipeTriples (r.run i) := by
  rw [recipeTriples_serialize]
  simp only [triplesP, flatMapWithProgram_run, Program.comp_run, exprTokensP_run, ifProgram_run, eqP, equal_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, natProgram_run, singleProgram_run, constant_run]
  induction (r.run i).serialize with
  | nil => rfl
  | cons t ts ih =>
      rw [List.flatMap_cons, List.filterMap_cons, ih]
      by_cases h : t.1 = 0 <;> simp [h]

/-- **Whether an end is inside a coupon of an output letter** as a program. -/
def outEndProgram (trip : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
    (e : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) : Program I Bool eI BB :=
  bandProgram (memP ((projectFirst NB NB).comp ((projectFirst _ BB).comp e))
      (mapWithProgram trip ((projectSecond NB NB).comp ((projectSecond NB _).comp (entProgram (prodBitEncoding NB
        (prodBitEncoding NB NB)))))))
    (CompileProg.notP ((projectSecond _ BB).comp e))

/-- Under `htrip`, running the program `outEndProgram trip e` on `i` returns `Expr.outEndB r (e.run i)`. -/
theorem outEndProgram_run (trip : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB
    (prodBitEncoding NB NB)))) (e : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (i : I) {r : Expr}
    (htrip : trip.run i = recipeTriples r) : (outEndProgram trip e).run i = Expr.outEndB r (e.run i) := by
  simp only [outEndProgram, bandProgram_run, memP_run, mapWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    entProgram_run, CompileProg.notP_run, htrip]
  unfold Expr.outEndB
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_map, List.any_eq_true, beq_iff_eq]

/-- **Whether an end is the current argument of a transport** as a program. -/
def argEndProgram (sh : Program ℕ Bool NB BB)
    (trip : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
    (c : Program I JCtx eI jCtxB) (e : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) : Program I Bool eI BB :=
  let E := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) eI
  let tr : Program ((ℕ × ℕ × ℕ) × I) (ℕ × ℕ × ℕ) E _ := entProgram _
  let l : Program ((ℕ × ℕ × ℕ) × I) ℕ E NB := (projectFirst NB _).comp tr
  let s : Program ((ℕ × ℕ × ℕ) × I) ℕ E NB := (projectFirst NB NB).comp ((projectSecond NB _).comp tr)
  let ew : Program ((ℕ × ℕ × ℕ) × I) ℕ E NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp (inProgram e))
  let ej : Program ((ℕ × ℕ × ℕ) × I) ℕ E NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp (inProgram e))
  let test : Program ((ℕ × ℕ × ℕ) × I) Bool E BB :=
    bandProgram (bandProgram (sh.comp l) (eqP s ew)) (eqP (addP ej (natProgram 1)) (cLenProgram (inProgram c) s))
  bandProgram ((projectSecond _ BB).comp e) (ltP (natProgram 0) (lengthProgram (filterWithProgram trip test)))

/-- Under `htrip` and `hc`, running the program `argEndProgram sh trip c e` on `i` returns `Expr.argEndB
ws sh.run r (e.run i)`. -/
theorem argEndProgram_run (sh : Program ℕ Bool NB BB)
    (trip : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
    (c : Program I JCtx eI jCtxB) (e : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (i : I) {ws : WordProgram}
    {r : Expr} (htrip : trip.run i = recipeTriples r) (hc : c.run i = ctxOf (fun _ => false) ws r) :
    (argEndProgram sh trip c e).run i = Expr.argEndB ws sh.run r (e.run i) := by
  simp only [argEndProgram, bandProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, ltP, lessThan_run,
    Program.fanout_run, natProgram_run, lengthProgram_run, filterWithProgram_run, entProgram_run, inProgram_run, eqP, equal_run, addP_run,
    cLenProgram_run, htrip, hc, ctx_len]
  unfold Expr.argEndB
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.length_pos_iff_exists_mem, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq]

/-- **Whether an end is before another** as a program, from the context of the letters. -/
def endBeforeProgram (c : Program I JCtx eI jCtxB) (e e' : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) :
    Program I Bool eI BB :=
  let w : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp e)
  let j : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp e)
  let b : Program I Bool eI BB := (projectSecond _ BB).comp e
  let w' : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp e')
  let j' : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp e')
  let b' : Program I Bool eI BB := (projectSecond _ BB).comp e'
  borProgram (ltP (cRbProgram c w j) (cRbProgram c w' j'))
    (bandProgram (bandProgram (bandProgram (eqP w w') (eqP j j')) (CompileProg.notP b)) b')

/-- Under `hc` and `he`, running the program `endBeforeProgram c e e'` on `i` returns `Expr.endBeforeB ws
r (e.run i) (e'.run i)`. -/
theorem endBeforeProgram_run (c : Program I JCtx eI jCtxB) (e e' : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (i : I)
    {ws : WordProgram} {r : Expr} (hc : c.run i = ctxOf (fun _ => false) ws r)
    (he : (e.run i).1 ∈ Expr.positions ws r) (he' : (e'.run i).1 ∈ Expr.positions ws r) :
    (endBeforeProgram c e e').run i = Expr.endBeforeB ws r (e.run i) (e'.run i) := by
  have hidx : ∀ y ∈ Expr.positions ws r, (Expr.positions ws r).idxOf y =
      (ctxOf (fun _ => false) ws r).rb y.1 y.2 := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hy
    obtain ⟨rfl, hj⟩ := (Expr.mem_posWord ws).mp hyw
    rw [← Expr.retained_noRail, Expr.idxOf_retained hw hj rfl, ctx_rb_noRail]
  simp only [endBeforeProgram, borProgram_run, bandProgram_run, ltP, lessThan_run, eqP, equal_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, cRbProgram_run, CompileProg.notP_run, hc]
  unfold Expr.endBeforeB
  rw [hidx _ he, hidx _ he']
  congr 1

/-- **A preference by a property, then by an order**, as a program. -/
def prefByProgram (A A' P : Program I Bool eI BB) : Program I Bool eI BB :=
  borProgram (bandProgram A (CompileProg.notP A')) (bandProgram (ifProgram A A' (CompileProg.notP A')) P)

/-- Running the program `prefByProgram A A' P` on `i` returns `((A.run i && !A'.run i) || ((A.run i ==
A'.run i) && P.run i))`. -/
theorem prefByProgram_run (A A' P : Program I Bool eI BB) (i : I) :
    (prefByProgram A A' P).run i = ((A.run i && !A'.run i) || ((A.run i == A'.run i) && P.run i)) := by
  simp only [prefByProgram, borProgram_run, bandProgram_run, CompileProg.notP_run, ifProgram_run]
  cases A.run i <;> cases A'.run i <;> rfl

/-- **The preference of the starts** as a program. -/
def prefProgram (sh : Program ℕ Bool NB BB)
    (trip : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
    (c : Program I JCtx eI jCtxB) (e e' : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) : Program I Bool eI BB :=
  prefByProgram (outEndProgram trip e) (outEndProgram trip e')
    (prefByProgram (argEndProgram sh trip c e) (argEndProgram sh trip c e') (endBeforeProgram c e e'))

/-- Under `htrip` and `hc` and `he`, running the program `prefProgram sh trip c e e'` on `i` returns
`Expr.prefB ws sh.run r (e.run i) (e'.run i)`. -/
theorem prefProgram_run (sh : Program ℕ Bool NB BB)
    (trip : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
    (c : Program I JCtx eI jCtxB) (e e' : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB) (i : I) {ws : WordProgram}
    {r : Expr} (htrip : trip.run i = recipeTriples r) (hc : c.run i = ctxOf (fun _ => false) ws r)
    (he : (e.run i).1 ∈ Expr.positions ws r) (he' : (e'.run i).1 ∈ Expr.positions ws r) :
    (prefProgram sh trip c e e').run i = Expr.prefB ws sh.run r (e.run i) (e'.run i) := by
  simp only [prefProgram, prefByProgram_run, outEndProgram_run trip e i htrip, outEndProgram_run trip e' i htrip,
    argEndProgram_run sh trip c e i htrip hc, argEndProgram_run sh trip c e' i htrip hc, endBeforeProgram_run c e e' i hc he he']
  rfl

/-! ## The marked bands -/

/-- **The blocks of the marked bands of a system** as a program. -/
def markedBlocksProgram : Program (System Bool) (List (ℕ × ℕ × Bool)) sysB (listBitEncoding SlB) :=
  let E := prodBitEncoding NB sysB
  let j : Program (ℕ × System Bool) ℕ E NB := entProgram NB
  let S : Program (ℕ × System Bool) (System Bool) E sysB := inProgram (Program.identity sysB)
  mapWithProgram (filterWithProgram srcProgram (markOfProgram.comp (j.fanout S)))
    ((startOnProgram.comp (j.fanout ((srcProgram.comp S).fanout S))).fanout
      ((lenOfProgram.comp (j.fanout S)).fanout (constant E BB true)))

/-- Running the program `markedBlocksProgram` on `S` returns `S.markedBlocks`. -/
@[simp] theorem markedBlocksProgram_run (S : System Bool) : markedBlocksProgram.run S = S.markedBlocks := by
  simp only [markedBlocksProgram, mapWithProgram_run, filterWithProgram_run, srcProgram_run, Program.comp_run, Program.fanout_run,
    entProgram_run, inProgram_run, Program.identity_run, markOfProgram_run, startOnProgram_run, lenOfProgram_run, constant_run]
  rfl

/-- **Blocks read in the other order** as a program. -/
def revBlocksProgram (l : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding SlB)) :
    Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding SlB) :=
  let E := prodBitEncoding SlB eI
  let b : Program ((ℕ × ℕ × Bool) × I) (ℕ × ℕ × Bool) E SlB := entProgram SlB
  mapWithProgram ((reverseFramedList SlB).comp l) (((projectFirst NB _).comp b).fanout
    (((projectFirst NB BB).comp ((projectSecond NB _).comp b)).fanout
      (CompileProg.notP ((projectSecond NB BB).comp ((projectSecond NB _).comp b)))))

/-- Running the program `revBlocksProgram l` on `i` returns `revBlocks (l.run i)`. -/
@[simp] theorem revBlocksProgram_run (l : Program I (List (ℕ × ℕ × Bool)) eI (listBitEncoding SlB)) (i : I) :
    (revBlocksProgram l).run i = revBlocks (l.run i) := by
  simp only [revBlocksProgram, mapWithProgram_run, Program.comp_run, reverseFramedList_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, CompileProg.notP_run]
  rfl

end StrandProg

end SymPlGH.Record.Direct
