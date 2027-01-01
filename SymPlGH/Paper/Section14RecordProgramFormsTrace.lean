module

public import SymPlGH.Paper.Section14RecordProgramFormsWords
public import SymPlGH.Paper.Section14RecordProgramFormsBanks

/-!
# The bank wires of the entrance by machines (proof of Lemma 14.21)

Machines read the wires of the form of a content (`PFTree.wiresP`) and its bank wires in the order of its steps
(`PFTree.traceP`); the bank wires of the content of a face, its further pairs gathered one after the other, are
written by one machine (`juxtsTraceP`). So the bank wires of the entrance are computed from the tables
(`tBanksP`, `tBanksP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run
  flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run)

section Machines

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B)
variable {J : Type} {eJ : BitEncoding J}

/-- The list of the wires of a form. -/
def wiresOfP (v : Program J (Option ℕ × Option ℕ) eJ wiresBits) : Program J (List ℕ) eJ LNB :=
  appP (optToListP ((projectFirst optNB optNB).comp v)) (optToListP ((projectSecond optNB optNB).comp v))

@[simp] theorem wiresOfP_run (v : Program J (Option ℕ × Option ℕ) eJ wiresBits) (j : J) :
    (wiresOfP v).run j = wiresOf (v.run j) := by
  simp [wiresOfP, wiresOf]

/-- **The wires of the form of a content read by machines.** -/
def PFTree.wiresP : PFTree J eJ → Program J (Option ℕ × Option ℕ) eJ wiresBits
  | .box R L _ _ _ => R.fanout L
  | .cup _ => (constant _ optNB none).fanout (constant _ optNB none)
  | .rot a _ _ Q => (rotOptP M true Q ((projectFirst optNB optNB).comp (wiresP a))).fanout
      (rotOptP M false Q ((projectSecond optNB optNB).comp (wiresP a)))
  | .juxt a b => (gatherStepP M).comp ((wiresP a).fanout (wiresP b))
  | .close a _ _ => wiresP a
  | .scalar _ a => wiresP a
  | .ite c a b => ifProgram c (wiresP a) (wiresP b)

theorem PFTree.wiresP_run (wd : ℕ → Word) : ∀ (t : PFTree J eJ) (j : J), t.WordsAt wd j →
    (PFTree.wiresP M t).run j = (t.eval j).wires ops wd
  | .box .., j, _ => rfl
  | .cup _, j, _ => rfl
  | .rot a p k Q, j, h => by
      have ha := PFTree.wiresP_run wd a j h.1
      simp only [PFTree.wiresP, Program.fanout_run, rotOptP_run, Program.comp_run, Function.comp_apply,
        projectFirst_run, projectSecond_run, ha, PFTree.eval, FTree.wires, h.2]
  | .juxt a b, j, h => by
      simp only [PFTree.wiresP, Program.comp_run, Function.comp_apply, Program.fanout_run,
        PFTree.wiresP_run wd a j h.1, PFTree.wiresP_run wd b j h.2, gatherStepP_run, PFTree.eval, FTree.wires]
  | .close a _ _, j, h => PFTree.wiresP_run wd a j h
  | .scalar _ a, j, h => PFTree.wiresP_run wd a j h
  | .ite c a b, j, h => by
      simp only [PFTree.WordsAt] at h
      simp only [PFTree.wiresP, ifProgram_run, PFTree.eval]
      split
      · next hc => rw [if_pos hc] at h; exact PFTree.wiresP_run wd a j h
      · next hc => rw [if_neg hc] at h; exact PFTree.wiresP_run wd b j h

/-- **The bank wires of a content read by machines.** -/
def PFTree.traceP : PFTree J eJ → Program J (List ℕ) eJ LNB
  | .box R L _ _ _ => wiresOfP (R.fanout L)
  | .cup _ => constant _ _ []
  | .rot a p k Q => appP (traceP a) (wiresOfP (PFTree.wiresP M (.rot a p k Q)))
  | .juxt a b => appP (appP (traceP a) (traceP b)) (wiresOfP (PFTree.wiresP M (.juxt a b)))
  | .close a _ _ => traceP a
  | .scalar _ a => traceP a
  | .ite c a b => ifProgram c (traceP a) (traceP b)

theorem PFTree.traceP_run (wd : ℕ → Word) : ∀ (t : PFTree J eJ) (j : J), t.WordsAt wd j →
    (PFTree.traceP M t).run j = (t.eval j).trace ops wd
  | .box .., j, _ => by simp [PFTree.traceP, PFTree.eval, FTree.trace]
  | .cup _, j, _ => rfl
  | .rot a p k Q, j, h => by
      have := PFTree.wiresP_run M wd (.rot a p k Q) j h
      simp only [PFTree.traceP, appP_run, wiresOfP_run, this, PFTree.traceP_run wd a j h.1, PFTree.eval,
        FTree.trace]
  | .juxt a b, j, h => by
      have := PFTree.wiresP_run M wd (.juxt a b) j h
      simp only [PFTree.traceP, appP_run, wiresOfP_run, this, PFTree.traceP_run wd a j h.1,
        PFTree.traceP_run wd b j h.2, PFTree.eval, FTree.trace, FTree.wires]
  | .close a _ _, j, h => PFTree.traceP_run wd a j h
  | .scalar _ a, j, h => PFTree.traceP_run wd a j h
  | .ite c a b, j, h => by
      simp only [PFTree.WordsAt] at h
      simp only [PFTree.traceP, ifProgram_run, PFTree.eval]
      split
      · next hc => rw [if_pos hc] at h; exact PFTree.traceP_run wd a j h
      · next hc => rw [if_neg hc] at h; exact PFTree.traceP_run wd b j h

variable {X : Type} {eX : BitEncoding X}
  (L : Program J (List X) eJ (listBitEncoding eX)) (x₀ : X) (pt : PFTree (X × J) (prodBitEncoding eX eJ))
  (dflt : PFTree J eJ)

/-- The states of the gathering of wires over the further entries. -/
def wireStatesP : Program J (List (Option ℕ × Option ℕ)) eJ (listBitEncoding wiresBits) :=
  prefixStatesGP (mapWithProgram (dropP (natProgram 1) L) (PFTree.wiresP M pt))
    ((PFTree.wiresP M pt).comp ((getDP (natProgram 0) L x₀).fanout (Program.identity eJ)))
    (gatherStepP M) M.gatherSlack 4 (none, none)

/-- **The machine of the bank wires of a chain of juxtapositions.** -/
def juxtsTraceP : Program J (List ℕ) eJ LNB :=
  let eK := prodBitEncoding NB eJ
  let jk : Program (ℕ × J) J eK eJ := projectSecond NB eJ
  let kk : Program (ℕ × J) ℕ eK NB := projectFirst NB eJ
  let xk : Program (ℕ × J) X eK eX := getDP kk (dropP (natProgram 1) (L.comp jk)) x₀
  let Wk : Program (ℕ × J) (Option ℕ × Option ℕ) eK wiresBits :=
    getDP kk ((wireStatesP M L x₀ pt).comp jk) (none, none)
  let piece : Program (ℕ × J) (List ℕ) eK LNB :=
    appP ((PFTree.traceP M pt).comp (xk.fanout jk))
      (wiresOfP ((gatherStepP M).comp (Wk.fanout ((PFTree.wiresP M pt).comp (xk.fanout jk)))))
  ifProgram (isNatProgram (lengthProgram L) 0) (PFTree.traceP M dflt)
    (appP ((PFTree.traceP M pt).comp ((getDP (natProgram 0) L x₀).fanout (Program.identity eJ)))
      (flatMapWithProgram (indicesP (dropP (natProgram 1) L)) piece))

theorem juxtsTraceP_run (wd : ℕ → Word) (j : J) (hw : ∀ x ∈ L.run j, pt.WordsAt wd (x, j))
    (hd : dflt.WordsAt wd j) :
    (juxtsTraceP M L x₀ pt dflt).run j = (juxtsD (dflt.eval j) ((L.run j).map fun x => pt.eval (x, j))).trace ops wd := by
  rcases hL : L.run j with _ | ⟨t₀, rest⟩
  · simp only [juxtsTraceP, ifProgram_run, isNatProgram_run, lengthProgram_run, hL, List.length_nil, decide_true, if_true,
      List.map_nil, juxtsD]
    exact PFTree.traceP_run M wd dflt j hd
  have hw' : ∀ x ∈ rest, pt.WordsAt wd (x, j) := fun x hx => hw x (by rw [hL]; exact List.mem_cons_of_mem _ hx)
  have h0 : pt.WordsAt wd (t₀, j) := hw t₀ (by rw [hL]; exact List.mem_cons_self)
  have hS : (wireStatesP M L x₀ pt).run j = (List.range (rest.length + 1)).map fun k =>
      stateAfter (fun p => gatherPair ops p.1 p.2) ((pt.eval (t₀, j)).wires ops wd)
        ((rest.take k).map fun x => (pt.eval (x, j)).wires ops wd) := by
    rw [wireStatesP, prefixStatesGP_run _ _ _ _ _ _ (gatherStepP_grow M)]
    simp only [mapWithProgram_run, dropP_run, natProgram_run, hL, List.drop_one, List.tail_cons, List.length_map,
      Program.comp_run, Function.comp_apply, Program.fanout_run, getDP_run, Program.identity_run, id,
      List.getD_cons_zero, stateAfter_gatherStepP, PFTree.wiresP_run M wd pt (t₀, j) h0]
    refine List.map_congr_left fun k _ => ?_
    congr 1
    rw [← List.map_take]
    exact List.map_congr_left fun x hx => PFTree.wiresP_run M wd pt (x, j) (hw' x (List.mem_of_mem_take hx))
  simp only [juxtsD, List.map_cons, juxtsF_trace, traceChain_eq]
  simp only [juxtsTraceP, ifProgram_run, isNatProgram_run, lengthProgram_run, hL, List.length_cons, Nat.add_one_ne_zero,
    decide_false, Bool.false_eq_true, if_false, appP_run, Program.comp_run, Function.comp_apply, Program.fanout_run,
    getDP_run, natProgram_run, List.getD_cons_zero, Program.identity_run, id, PFTree.traceP_run M wd pt (t₀, j) h0,
    flatMapWithProgram_run, indicesP_run, dropP_run, List.drop_one, List.tail_cons, List.flatMap_def, List.length_map]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  have hxk : rest.getD k x₀ ∈ rest := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
  have hu : (rest.map fun x => pt.eval (x, j)).getD k (.cup 0) = pt.eval (rest.getD k x₀, j) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hg : ∀ (f : ℕ → Option ℕ × Option ℕ), ((List.range (rest.length + 1)).map f).getD k (none, none) = f k := by
    intro f
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  have hW : ((List.take k (rest.map fun x => pt.eval (x, j))).map fun u => u.wires ops wd) =
      (rest.take k).map fun x => (pt.eval (x, j)).wires ops wd := by
    rw [← List.map_take, List.map_map]; rfl
  simp only [appP_run, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, getDP_run, dropP_run, natProgram_run, hL, List.drop_one, List.tail_cons,
    PFTree.traceP_run M wd pt _ (hw' _ hxk), wiresOfP_run, gatherStepP_run, hS, hg,
    PFTree.wiresP_run M wd pt _ (hw' _ hxk), hu, hW]

end Machines

end SymPlGH.Paper.Section14Record
