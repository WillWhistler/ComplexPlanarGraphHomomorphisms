module

public import SymPlGH.Even.Direct.StrandSearchProgram
public import SymPlGH.Even.Direct.StrandPref
public import SymPlGH.Even.Direct.Cut.CutStartsProgram

/-!
# The places of the target of a node as programs

See Lemma 14.34. From the context of the starts, the programs find the end of the target at a place
of a node on the ribbon
of its port (`portEndP`, `portEndP_run`), by one walk over the ports (`tgtEndWalk_portPos`), and the direction of the
place, read off the replay of the starts there (`pdOf`, `pdP`, `pdP_run`); the node of the letter and the context of
the starts are read off the state (`vertProgram`, `sctxProgram`), and the coupons of a recipe off its serialization
(`recipeTriples_serialize`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-! ## The directions of the places of a node -/

/-- **The direction of a place of the target of a node**, from the replay of the starts at its place on its port. -/
def pdOf (p : MacroState) (v : MacroVertex) (k : ℕ) : Bool :=
  CutGraph.portDir p (portPos (CutGraph.portLen p) v.2 k).1 (portPos (CutGraph.portLen p) v.2 k).2

/-- The port direction at an index, read off the port labels. -/
theorem pdOf_eq {p : MacroState} {v : MacroVertex}
    (hlen : ∀ q ∈ v.2, (portLabels p q).length = CutGraph.portLen p q) {k : ℕ}
    (hk : k < (v.2.flatMap (portLabels p)).length) :
    pdOf p v k = ((v.2.flatMap (portLabels p)).getD k (none, false, false)).2.2 := by
  have hsum : (v.2.flatMap (portLabels p)).length = (v.2.map (CutGraph.portLen p)).sum := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left hlen
  rw [hsum] at hk
  rw [getD_flatMap_portPos (portLabels p) (CutGraph.portLen p) _ v.2 hlen k hk]
  obtain ⟨hq, hi⟩ := portPos_lt (CutGraph.portLen p) v.2 k hk
  exact (portLabels_dir p _ (hlen _ hq) hi).symm

/-- **The walk over the ports finds the place of the target**: the end of the place on the ribbon of its port, the
place reflected at a dual port. -/
theorem tgtEndWalk_portPos (len : ℕ → ℕ) : ∀ (qs : List (ℕ × Bool)) (k : ℕ), k < (qs.map fun q => len q.1).sum →
    CutGraph.tgtEndWalk len qs k =
      some (if (portPos (fun q => len q.1) qs k).1.2 then
          (((portPos (fun q => len q.1) qs k).1.1, len (portPos (fun q => len q.1) qs k).1.1 - 1 -
            (portPos (fun q => len q.1) qs k).2), false)
        else (((portPos (fun q => len q.1) qs k).1.1, (portPos (fun q => len q.1) qs k).2), true))
  | [], k, hk => by simp at hk
  | q :: qs, k, hk => by
      rw [CutGraph.tgtEndWalk, portPos]
      by_cases h : k < len q.1
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        rw [List.map_cons, List.sum_cons] at hk
        exact tgtEndWalk_portPos len qs (k - len q.1) (by omega)

/-- **The coupons of a recipe from its serialization.** -/
theorem recipeTriples_serialize : ∀ r : Expr,
    recipeTriples r = r.serialize.filterMap fun t => if t.1 = 0 then some t.2 else none
  | .coupon l s t => by simp [recipeTriples, Expr.serialize]
  | .identity w => by simp [recipeTriples, Expr.serialize]
  | .cup w => by simp [recipeTriples, Expr.serialize]
  | .cap w => by simp [recipeTriples, Expr.serialize]
  | .comp f g => by
      simp only [recipeTriples, Expr.serialize, List.filterMap_append, recipeTriples_serialize f,
        recipeTriples_serialize g]
      simp
  | .tensor f g => by
      simp only [recipeTriples, Expr.serialize, List.filterMap_append, recipeTriples_serialize f,
        recipeTriples_serialize g]
      simp

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB WPB sysB SlB vertB tableB RB ifProgram ifProgram_run eqP ltP leP andP optCase
  optCase_run markOneProgram markOneProgram_run crossTwoProgram crossTwoProgram_run firstMarkedProgram
  firstMarkedProgram_run tableAddrProgram tableAddrProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natMulProgram
  natMulProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run filterWithProgram filterWithProgram_run lengthProgram lengthProgram_run memP
  memP_run exprTokensP exprTokensP_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cRbProgram cRbProgram_run cLenProgram cLenProgram_run retainedAtCProgram
  retainedAtCProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run singleProgram singleProgram_run consP
  consP_run optMapProgram optMapProgram_run)

/-! ## The node of the letter and the directions of its places -/

/-- **The node of the owner of the word of the letter.** -/
def vertProgram : Program KIn MacroVertex KInB vertB :=
  getDP (natProgram 0) (filterWithProgram vertsP (CutGraph.ownsAddrProgram (inProgram xwProgram) (entProgram _))) (.inl 0, [])

/-- Running the program `vertProgram` on `(p, x)` returns `addrVertex p x.1`. -/
@[simp] theorem vertProgram_run (p : MacroState) (x : ℕ × ℕ) : vertProgram.run (p, x) = addrVertex p x.1 := by
  simp only [vertProgram, getDP_run, natProgram_run, filterWithProgram_run, CutGraph.ownsAddrProgram_run, inProgram_run, entProgram_run, vertsP_run,
    xwProgram_run]
  rfl

/-- **The context of the starts of the state.** -/
def sctxProgram : Program KIn CutGraph.SCtx KInB CutGraph.sCtxB := CutGraph.sCtxProgram.comp (projectFirst _ _)

/-- Running the program `sctxProgram` on `(p, x)` returns `CutGraph.sCtxOf p`. -/
@[simp] theorem sctxProgram_run (p : MacroState) (x : ℕ × ℕ) : sctxProgram.run (p, x) = CutGraph.sCtxOf p := by
  simp [sctxProgram, CutGraph.sCtxProgram_run]

/-- **The length of a port** from the context of the starts. -/
def portLenTP {I : Type} {eI : BitEncoding I} (c : Program I CutGraph.SCtx eI CutGraph.sCtxB)
    (q : Program I (ℕ × Bool) eI PB) : Program I ℕ eI NB :=
  let rest : Program I ((List ℕ × List (ℕ × ℕ)) × ℕ) eI _ := (projectSecond _ _).comp ((projectSecond _ _).comp c)
  let lens : Program I (List ℕ) eI _ := (projectFirst _ _).comp ((projectFirst _ _).comp rest)
  let tbl : Program I (List (ℕ × ℕ)) eI tableB := (projectSecond _ _).comp ((projectFirst _ _).comp rest)
  getDP (tableAddrProgram.comp (((projectFirst NB BB).comp q).fanout tbl)) lens 0

/-- Running the program `portLenTP c q` on `i` returns `CutGraph.portLenT (c.run i) (q.run i)`. -/
@[simp] theorem portLenTP_run {I : Type} {eI : BitEncoding I} (c : Program I CutGraph.SCtx eI CutGraph.sCtxB)
    (q : Program I (ℕ × Bool) eI PB) (i : I) :
    (portLenTP c q).run i = CutGraph.portLenT (c.run i) (q.run i) := by
  simp [portLenTP, CutGraph.portLenT, tableAddrProgram_run, List.getD_eq_getElem?_getD]

/-- **The end of the target at a place `k` of a node** with ports `ports`, from the context of the starts: the place
on the ribbon of its port, reflected at a dual port, and whether the port is read forward. -/
def portEndP {I : Type} {eI : BitEncoding I} (sc : Program I CutGraph.SCtx eI CutGraph.sCtxB)
    (ports : Program I (List (ℕ × Bool)) eI RB) (k : Program I ℕ eI NB) :
    Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB :=
  let wl : Program I (List ((ℕ × Bool) × ℕ)) eI (listBitEncoding CutGraph.wordLenB) :=
    mapWithProgram ports ((entProgram PB).fanout (portLenTP (inProgram sc) (entProgram PB)))
  (optionGetD CutGraph.EndB ((0, 0), false)).comp (CutGraph.tgtEndWalkProgram.comp (k.fanout wl))

/-- Running the port end program returns the end of the port at the coordinate. -/
theorem portEndP_run {I : Type} {eI : BitEncoding I} (sc : Program I CutGraph.SCtx eI CutGraph.sCtxB)
    (ports : Program I (List (ℕ × Bool)) eI RB) (k : Program I ℕ eI NB) (i : I) {p : MacroState} {v : MacroVertex}
    (hsc : sc.run i = CutGraph.sCtxOf p) (hports : ports.run i = v.2)
    (hk : k.run i < (v.2.map (CutGraph.portLen p)).sum) :
    (portEndP sc ports k).run i =
      if (portPos (CutGraph.portLen p) v.2 (k.run i)).1.2 then
        (((portPos (CutGraph.portLen p) v.2 (k.run i)).1.1,
          CutGraph.portLen p (portPos (CutGraph.portLen p) v.2 (k.run i)).1 - 1 -
            (portPos (CutGraph.portLen p) v.2 (k.run i)).2), false)
      else (((portPos (CutGraph.portLen p) v.2 (k.run i)).1.1, (portPos (CutGraph.portLen p) v.2 (k.run i)).2),
        true) := by
  have hlen : CutGraph.portLen p = fun q => (fun e => CutGraph.portLen p (e, false)) q.1 := rfl
  have hwl : (v.2.map fun q => (q, CutGraph.portLenT (CutGraph.sCtxOf p) q)) =
      v.2.map fun wb => (wb, (fun e => CutGraph.portLen p (e, false)) wb.1) := by
    rw [CutGraph.portLenT_sCtxOf]
    rfl
  simp only [portEndP, Program.comp_run, Program.fanout_run, mapWithProgram_run, entProgram_run, inProgram_run, portLenTP_run, hsc,
    hports]
  rw [hwl, CutGraph.tgtEndWalkProgram_run (fun e => CutGraph.portLen p (e, false)) v.2 (k.run i)]
  rw [hlen] at hk
  rw [tgtEndWalk_portPos _ _ _ hk, optionGetD_run, Option.getD_some]
  rfl

/-- **The direction of a place `k` of the target of a node** with ports `ports`, from the context of the starts. -/
def pdP {I : Type} {eI : BitEncoding I} (sc : Program I CutGraph.SCtx eI CutGraph.sCtxB)
    (ports : Program I (List (ℕ × Bool)) eI RB) (k : Program I ℕ eI NB) : Program I Bool eI BB :=
  let res : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB := portEndP sc ports k
  let e : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp res)
  let j : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp res)
  let t : Program I Bool eI BB := (projectSecond _ BB).comp res
  let q : Program I (ℕ × Bool) eI PB := e.fanout (CompileProg.notP t)
  let n : Program I ℕ eI NB := portLenTP sc q
  let i : Program I ℕ eI NB := ifProgram (CompileProg.notP t) (subP (subP n (natProgram 1)) j) j
  CutGraph.portDirProgram.comp (q.fanout (i.fanout (n.fanout ((projectFirst _ _).comp sc))))

/-- Running the port direction program returns the port direction at the coordinate. -/
theorem pdP_run {I : Type} {eI : BitEncoding I} (sc : Program I CutGraph.SCtx eI CutGraph.sCtxB)
    (ports : Program I (List (ℕ × Bool)) eI RB) (k : Program I ℕ eI NB) (i : I) {p : MacroState} {v : MacroVertex}
    (hsc : sc.run i = CutGraph.sCtxOf p) (hports : ports.run i = v.2)
    (hk : k.run i < (v.2.map (CutGraph.portLen p)).sum) :
    (pdP sc ports k).run i = pdOf p v (k.run i) := by
  simp only [pdP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, CompileProg.notP_run,
    ifProgram_run, CutGraph.portDirProgram_run, portLenTP_run, subP_run, natProgram_run, hsc, CutGraph.portLenT_sCtxOf]
  rw [portEndP_run sc ports k i hsc hports hk]
  unfold pdOf
  obtain ⟨-, hi⟩ := portPos_lt (CutGraph.portLen p) v.2 (k.run i) hk
  generalize portPos (CutGraph.portLen p) v.2 (k.run i) = pp at hi ⊢
  obtain ⟨⟨e, b⟩, j⟩ := pp
  simp only at hi
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    exact CutGraph.portDirT_label p (e, false) j
  · simp only [↓reduceIte, Bool.not_false]
    rw [show CutGraph.portLen p (e, true) - 1 - (CutGraph.portLen p (e, true) - 1 - j) = j by omega]
    exact CutGraph.portDirT_label p (e, true) j

end StrandProg

end SymPlGH.Record.Direct
