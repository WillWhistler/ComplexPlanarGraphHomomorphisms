module

public import SymPlGH.Paper.Section14RecordProgramFormsSectors
public import SymPlGH.Paper.Section14RecordProgramScanBound

/-!
# The machine of a chain of juxtapositions with forms (proof of Lemma 14.21)

The contents read by machines at the entries of a list read off the input, juxtaposed one after the other with the
first (`juxtsD`), are written by one machine (`juxtsEmitP`, `juxtsEmitP_run`): the first content, then for each
further one its nodes at the address after the earlier ones and the nodes of its juxtaposition with the content so
far, whose wires are the states of the fold of the gathering (`prefixStatesGP`); these grow at most linearly
(`gatherStepP_grow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run natProgram natProgram_run lengthProgram lengthProgram_run takeP takeP_run dropP
  dropP_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run addP addP_run subP
  subP_run)

/-- The juxtaposition of a list of contents, each juxtaposed with the content so far, and `d` for no content. -/
def juxtsD (d : FTree) : List FTree → FTree
  | [] => d
  | t :: ts => juxtsF ts t

/-- The encoding of the wires of a form. -/
abbrev wiresBits : BitEncoding (Option ℕ × Option ℕ) := prodBitEncoding optNB optNB

section Machine

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B)

/-- The gathering of two pairs of wires. -/
def gatherStepP : Program ((Option ℕ × Option ℕ) × (Option ℕ × Option ℕ)) (Option ℕ × Option ℕ)
    (prodBitEncoding wiresBits wiresBits) wiresBits :=
  let q : Program _ (Option ℕ × Option ℕ × Option ℕ × Option ℕ) (prodBitEncoding wiresBits wiresBits) quadBits :=
    ((projectFirst optNB optNB).comp (projectFirst wiresBits wiresBits)).fanout
      (((projectSecond optNB optNB).comp (projectFirst wiresBits wiresBits)).fanout
        (((projectFirst optNB optNB).comp (projectSecond wiresBits wiresBits)).fanout
          ((projectSecond optNB optNB).comp (projectSecond wiresBits wiresBits))))
  (M.gatherR.comp q).fanout (M.gatherL.comp q)

theorem gatherStepP_run (v u : Option ℕ × Option ℕ) : (gatherStepP M).run (v, u) = gatherPair ops v u := by
  simp [gatherStepP, gatherPair, M.gatherR_run, M.gatherL_run]

/-- The larger of the two wires of a form, `0` for an absent wire. -/
def wiresMax (v : Option ℕ × Option ℕ) : ℕ := max (v.1.getD 0) (v.2.getD 0)

theorem gather_le_wiresMax {g : Option ℕ} {v u : Option ℕ × Option ℕ}
    (h : ∀ x, g = some x → x ≤ M.gatherSlack ∨
      ∃ y, (v.1 = some y ∨ v.2 = some y ∨ u.1 = some y ∨ u.2 = some y) ∧ x ≤ y + M.gatherSlack) :
    g.getD 0 ≤ max (wiresMax v) (wiresMax u) + M.gatherSlack := by
  cases g with
  | none => exact Nat.zero_le _
  | some x =>
      simp only [Option.getD_some]
      rcases h x rfl with hx | ⟨y, hy, hx⟩
      · omega
      · refine hx.trans (Nat.add_le_add_right ?_ _)
        unfold wiresMax
        rcases hy with hy | hy | hy | hy <;> simp only [hy, Option.getD_some] <;> omega

theorem gatherStepP_wiresMax (v u : Option ℕ × Option ℕ) :
    wiresMax ((gatherStepP M).run (v, u)) ≤ max (wiresMax v) (wiresMax u) + M.gatherSlack := by
  have e : (gatherStepP M).run (v, u) = (M.gatherR.run (v.1, v.2, u.1, u.2), M.gatherL.run (v.1, v.2, u.1, u.2)) := by
    simp [gatherStepP]
  rw [e]
  exact max_le (gather_le_wiresMax M (M.gatherR_le _ _ _ _)) (gather_le_wiresMax M (M.gatherL_le _ _ _ _))

theorem stateAfter_gatherStepP_wiresMax (m : ℕ) :
    ∀ (l : List (Option ℕ × Option ℕ)) (s : Option ℕ × Option ℕ), (∀ e ∈ l, wiresMax e ≤ m) →
      wiresMax (stateAfter (gatherStepP M).run s l) ≤ max (wiresMax s) m + l.length * M.gatherSlack
  | [], s, _ => by simp
  | e :: l, s, h => by
      have h1 := gatherStepP_wiresMax M s e
      have h2 := stateAfter_gatherStepP_wiresMax m l ((gatherStepP M).run (s, e))
        fun e' he' => h e' (List.mem_cons_of_mem _ he')
      have he := h e List.mem_cons_self
      simp only [stateAfter, List.foldl_cons] at h2 ⊢
      rw [List.length_cons]
      refine h2.trans ?_
      have : max (wiresMax ((gatherStepP M).run (s, e))) m ≤ max (wiresMax s) m + M.gatherSlack := by omega
      nlinarith

theorem natSize_lt_two_pow {x n : ℕ} (h : NB.size x ≤ n) : x < 2 ^ n := by
  rw [natBitEncoding_size_eq_natSize] at h
  exact Nat.size_le.1 h

theorem natSize_add_le_add (x k : ℕ) : NB.size (x + k) ≤ NB.size x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 := natBitEncoding_size_succ_le (x + k)
      have ih' : natBitEncoding.size (x + k) ≤ natBitEncoding.size x + k := ih
      show natBitEncoding.size (x + (k + 1)) ≤ natBitEncoding.size x + (k + 1)
      rw [← Nat.add_assoc]; omega

theorem wiresMax_lt (v : Option ℕ × Option ℕ) : wiresMax v < 2 ^ wiresBits.size v := by
  have hopt : ∀ o : Option ℕ, o.getD 0 < 2 ^ optNB.size o := by
    intro o
    cases o with
    | none => simp
    | some x =>
        simp only [Option.getD_some, optionBitEncoding_size_some]
        exact (natSize_lt_two_pow (le_refl _)).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
  have h1 := hopt v.1
  have h2 := hopt v.2
  have e1 : 2 ^ optNB.size v.1 ≤ 2 ^ wiresBits.size v :=
    Nat.pow_le_pow_right (by norm_num) (by rw [prodBitEncoding_size]; omega)
  have e2 : 2 ^ optNB.size v.2 ≤ 2 ^ wiresBits.size v :=
    Nat.pow_le_pow_right (by norm_num) (by rw [prodBitEncoding_size]; omega)
  unfold wiresMax
  omega

theorem wiresBits_size_le (v : Option ℕ × Option ℕ) : wiresBits.size v ≤ 3 * NB.size (wiresMax v) + 4 := by
  have h1 : optNB.size v.1 ≤ NB.size (wiresMax v) + 1 := by
    cases h : v.1 with
    | none => simp
    | some x =>
        simp only [optionBitEncoding_size_some]
        exact Nat.add_le_add_right (natBitEncoding_size_mono (by unfold wiresMax; rw [h]; exact le_max_left _ _)) _
  have h2 : optNB.size v.2 ≤ NB.size (wiresMax v) + 1 := by
    cases h : v.2 with
    | none => simp
    | some x =>
        simp only [optionBitEncoding_size_some]
        exact Nat.add_le_add_right (natBitEncoding_size_mono (by unfold wiresMax; rw [h]; exact le_max_right _ _)) _
  rw [prodBitEncoding_size]
  omega

/-- **The states of the gathering grow at most linearly** in the number of the gathered forms. -/
theorem gatherStepP_grow (s : Option ℕ × Option ℕ) (l : List (Option ℕ × Option ℕ)) (m : ℕ)
    (hl : ∀ e ∈ l, wiresBits.size e ≤ m) :
    wiresBits.size (stateAfter (gatherStepP M).run s l) ≤
      4 * (max (wiresBits.size s) m + l.length * M.gatherSlack + 1) := by
  set k := max (wiresBits.size s) m
  have hs : wiresMax s ≤ 2 ^ k - 1 := by
    have := wiresMax_lt s
    have : 2 ^ wiresBits.size s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    omega
  have he : ∀ e ∈ l, wiresMax e ≤ 2 ^ k - 1 := by
    intro e hel
    have := wiresMax_lt e
    have : 2 ^ wiresBits.size e ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) ((hl e hel).trans (le_max_right _ _))
    omega
  have hw := stateAfter_gatherStepP_wiresMax M (2 ^ k - 1) l s he
  rw [max_eq_right hs] at hw
  have hn : NB.size (wiresMax (stateAfter (gatherStepP M).run s l)) ≤ k + l.length * M.gatherSlack := by
    refine (natBitEncoding_size_mono hw).trans ((natSize_add_le_add _ _).trans (Nat.add_le_add_right ?_ _))
    rw [natBitEncoding_size_eq_natSize]
    exact Nat.size_le.2 (by have : 0 < 2 ^ k := Nat.two_pow_pos k; omega)
  have := wiresBits_size_le (stateAfter (gatherStepP M).run s l)
  omega

variable {J X : Type} {eJ : BitEncoding J} {eX : BitEncoding X}
  (banks : Program J (List ℕ) eJ LNB) (base₀ : Program J ℕ eJ NB)
  (L : Program J (List X) eJ (listBitEncoding eX)) (x₀ : X) (pt : PFTree (X × J) (prodBitEncoding eX eJ))
  (dflt : PFTree J eJ)

/-- The banks read with an entry. -/
def onXJ {Y : Type} {eY : BitEncoding Y} (p : Program J Y eJ eY) : Program (X × J) Y (prodBitEncoding eX eJ) eY :=
  p.comp (projectSecond eX eJ)

/-- The nodes and the form of the content at an entry, from an address. -/
def entryEmitP : Program ((X × J) × ℕ) (List ENode × BVForm) (PTree.inBits (prodBitEncoding eX eJ))
    PFTree.outFBits :=
  PFTree.emitP M (onXJ banks) (onXJ base₀) pt

/-- The size of the content at an entry. -/
def entrySizeP : Program (X × J) ℕ (prodBitEncoding eX eJ) NB :=
  lengthProgram (PFTree.nodesOf (entryEmitP M banks base₀ pt) |>.comp ((Program.identity _).fanout (natProgram 0)))

/-- The wires of the content at an entry. -/
def entryWiresP : Program (X × J) (Option ℕ × Option ℕ) (prodBitEncoding eX eJ) wiresBits :=
  let f := (PFTree.formOf (entryEmitP M banks base₀ pt)).comp ((Program.identity _).fanout (natProgram 0))
  (fRightP f).fanout (fLeftP f)

/-- The states of the gathering over the further entries. -/
def chainStatesP : Program J (List (Option ℕ × Option ℕ)) eJ (listBitEncoding wiresBits) :=
  let rest := dropP (natProgram 1) L
  prefixStatesGP (mapWithProgram rest (entryWiresP M banks base₀ pt))
    ((entryWiresP M banks base₀ pt).comp ((getDP (natProgram 0) L x₀).fanout (Program.identity eJ)))
    (gatherStepP M) M.gatherSlack 4 (none, none)

/-- **The machine of a chain of juxtapositions with forms.** -/
def juxtsEmitP : Program (J × ℕ) (List ENode × BVForm) (PTree.inBits eJ) PFTree.outFBits :=
  let eK := prodBitEncoding NB (PTree.inBits eJ)
  let jk : Program (ℕ × (J × ℕ)) J eK eJ := (projectFirst eJ NB).comp (projectSecond NB _)
  let bk : Program (ℕ × (J × ℕ)) ℕ eK NB := (projectSecond eJ NB).comp (projectSecond NB _)
  let kk : Program (ℕ × (J × ℕ)) ℕ eK NB := projectFirst NB _
  let us : Program (ℕ × (J × ℕ)) (List X) eK (listBitEncoding eX) := dropP (natProgram 1) (L.comp jk)
  let x0k : Program (ℕ × (J × ℕ)) X eK eX := getDP (natProgram 0) (L.comp jk) x₀
  let size (x : Program (ℕ × (J × ℕ)) X eK eX) : Program (ℕ × (J × ℕ)) ℕ eK NB :=
    (entrySizeP M banks base₀ pt).comp (x.fanout jk)
  let A : Program (ℕ × (J × ℕ)) ℕ eK NB := addP (size x0k) (sumP (mapWithProgram (takeP kk us)
    (addP ((entrySizeP M banks base₀ pt).comp ((projectFirst eX eK).fanout (jk.comp (projectSecond eX eK))))
      (natProgram 5))))
  let xk : Program (ℕ × (J × ℕ)) X eK eX := getDP kk us x₀
  let Wk : Program (ℕ × (J × ℕ)) (Option ℕ × Option ℕ) eK wiresBits :=
    getDP kk ((chainStatesP M banks base₀ L x₀ pt).comp jk) (none, none)
  let at_ : Program (ℕ × (J × ℕ)) ℕ eK NB := addP bk A
  let em := (entryEmitP M banks base₀ pt).comp ((xk.fanout jk).fanout at_)
  let piece : Program (ℕ × (J × ℕ)) (List ENode) eK (listBitEncoding enodeBits) :=
    appP ((projectFirst (listBitEncoding enodeBits) bvformBits).comp em) (juxtNodesAtP M (banks.comp jk) (base₀.comp jk) (addP at_ (size xk))
      (bvformP (subP at_ (natProgram 1)) ((projectFirst optNB optNB).comp Wk) ((projectSecond optNB optNB).comp Wk)
        (subP at_ (natProgram 2))) ((projectSecond (listBitEncoding enodeBits) bvformBits).comp em))
  let L0 : Program (J × ℕ) (List X) (PTree.inBits eJ) (listBitEncoding eX) := L.comp (projectFirst eJ NB)
  let j0 : Program (J × ℕ) J (PTree.inBits eJ) eJ := projectFirst eJ NB
  let first := (entryEmitP M banks base₀ pt).comp (((getDP (natProgram 0) L0 x₀).fanout j0).fanout PTree.BaseP)
  let rest0 : Program (J × ℕ) (List X) (PTree.inBits eJ) (listBitEncoding eX) := dropP (natProgram 1) L0
  let total : Program (J × ℕ) ℕ (PTree.inBits eJ) NB :=
    addP ((entrySizeP M banks base₀ pt).comp ((getDP (natProgram 0) L0 x₀).fanout j0))
      (sumP (mapWithProgram rest0 (addP ((entrySizeP M banks base₀ pt).comp ((projectFirst eX _).fanout
        (j0.comp (projectSecond eX _)))) (natProgram 5))))
  let Wn : Program (J × ℕ) (Option ℕ × Option ℕ) (PTree.inBits eJ) wiresBits :=
    getDP (lengthProgram rest0) ((chainStatesP M banks base₀ L x₀ pt).comp j0) (none, none)
  ifProgram (isNatProgram (lengthProgram L0) 0) (PFTree.emitP M banks base₀ dflt)
    ((appP (PFTree.nodesOf first) (flatMapWithProgram (indicesP rest0) piece)).fanout
      (bvformP (subP (addP PTree.BaseP total) (natProgram 1)) ((projectFirst optNB optNB).comp Wn)
        ((projectSecond optNB optNB).comp Wn) (subP (addP PTree.BaseP total) (natProgram 2))))


section Run

variable (wd : ℕ → Word)

theorem entryEmitP_run (x : X) (j : J) (base : ℕ) (h : pt.WordsAt wd (x, j)) :
    (entryEmitP M banks base₀ pt).run ((x, j), base) =
      (pt.eval (x, j)).emit ops (banks.run j) (base₀.run j) wd base :=
  PFTree.emitP_run M (onXJ banks) (onXJ base₀) wd pt (x, j) base h

theorem entrySizeP_run (x : X) (j : J) (h : pt.WordsAt wd (x, j)) :
    (entrySizeP M banks base₀ pt).run (x, j) = (pt.eval (x, j)).size := by
  have := entryEmitP_run M banks base₀ pt wd x j 0 h
  simp only [entrySizeP, lengthProgram_run, Program.comp_run, Function.comp_apply, Program.fanout_run,
    Program.identity_run, id, natProgram_run, PFTree.nodesOf_run, this, FTree.length_emit]

theorem entryWiresP_run (x : X) (j : J) (h : pt.WordsAt wd (x, j)) :
    (entryWiresP M banks base₀ pt).run (x, j) = (pt.eval (x, j)).wires ops wd := by
  have := entryEmitP_run M banks base₀ pt wd x j 0 h
  simp only [entryWiresP, Program.fanout_run, fRightP_run, fLeftP_run, Program.comp_run, Function.comp_apply,
    Program.identity_run, id, natProgram_run, PFTree.formOf_run, this, FTree.emit_form]

theorem stateAfter_gatherStepP (s : Option ℕ × Option ℕ) (l : List (Option ℕ × Option ℕ)) :
    stateAfter (gatherStepP M).run s l = stateAfter (fun p => gatherPair ops p.1 p.2) s l := by
  have : (gatherStepP M).run = fun p => gatherPair ops p.1 p.2 := by
    funext p; rcases p with ⟨v, u⟩; exact gatherStepP_run M v u
  rw [this]

theorem chainStatesP_run (j : J) (t₀ : X) (rest : List X) (hL : L.run j = t₀ :: rest)
    (hw : ∀ x ∈ L.run j, pt.WordsAt wd (x, j)) :
    (chainStatesP M banks base₀ L x₀ pt).run j = (List.range (rest.length + 1)).map fun k =>
      stateAfter (fun p => gatherPair ops p.1 p.2) ((pt.eval (t₀, j)).wires ops wd)
        ((rest.take k).map fun x => (pt.eval (x, j)).wires ops wd) := by
  rw [chainStatesP, prefixStatesGP_run _ _ _ _ _ _ (gatherStepP_grow M)]
  simp only [mapWithProgram_run, dropP_run, natProgram_run, hL, List.drop_one, List.tail_cons, List.length_map,
    Program.comp_run, Function.comp_apply, Program.fanout_run, getDP_run, Program.identity_run, id,
    List.getD_cons_zero, stateAfter_gatherStepP]
  rw [entryWiresP_run M banks base₀ pt wd t₀ j (hw t₀ (by simp [hL]))]
  refine List.map_congr_left fun k _ => ?_
  congr 1
  rw [← List.map_take]
  exact List.map_congr_left fun x hx => entryWiresP_run M banks base₀ pt wd x j
    (hw x (by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))

/-- **The machine of a chain of juxtapositions writes it.** -/
theorem juxtsEmitP_run (j : J) (base : ℕ) (hw : ∀ x ∈ L.run j, pt.WordsAt wd (x, j)) (hd : dflt.WordsAt wd j) :
    (juxtsEmitP M banks base₀ L x₀ pt dflt).run (j, base) =
      (juxtsD (dflt.eval j) ((L.run j).map fun x => pt.eval (x, j))).emit ops (banks.run j) (base₀.run j) wd base := by
  rcases hL : L.run j with _ | ⟨t₀, rest⟩
  · simp only [juxtsEmitP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, hL, List.length_nil, decide_true, if_true, List.map_nil, juxtsD]
    exact PFTree.emitP_run M banks base₀ wd dflt j base hd
  have hw' : ∀ x ∈ rest, pt.WordsAt wd (x, j) := fun x hx => hw x (by rw [hL]; exact List.mem_cons_of_mem _ hx)
  have h0 : pt.WordsAt wd (t₀, j) := hw t₀ (by rw [hL]; exact List.mem_cons_self)
  have hS := chainStatesP_run M banks base₀ L x₀ pt wd j t₀ rest hL hw
  have hsizes : ∀ l : List X, (∀ x ∈ l, pt.WordsAt wd (x, j)) →
      (l.map fun x => (entrySizeP M banks base₀ pt).run (x, j) + 5) = (l.map fun x => pt.eval (x, j)).map
        fun u => u.size + 5 := by
    intro l hl
    rw [List.map_map]
    exact List.map_congr_left fun x hx => by rw [entrySizeP_run M banks base₀ pt wd x j (hl x hx)]; rfl
  simp only [juxtsD, List.map_cons]
  refine Prod.ext ?_ ?_
  · rw [juxtsF_emit, chainNodes_eq]
    simp only [juxtsEmitP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, hL, List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, if_false,
      Program.fanout_run, appP_run, PFTree.nodesOf_run, getDP_run, natProgram_run, List.getD_cons_zero, PTree.BaseP,
      projectSecond_run, flatMapWithProgram_run, indicesP_run, dropP_run, List.drop_one, List.tail_cons,
      List.flatMap_def]
    rw [entryEmitP_run M banks base₀ pt wd t₀ j base h0]
    congr 2
    rw [List.length_map]
    refine List.map_congr_left fun k hk => ?_
    rw [List.mem_range] at hk
    have hxk : rest.getD k x₀ ∈ rest := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
    have hu : (rest.map fun x => pt.eval (x, j)).getD k (.cup 0) = pt.eval (rest.getD k x₀, j) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hA : ((List.take k (rest.map fun x => pt.eval (x, j))).map fun u => u.size + 5) =
        (rest.take k).map fun x => (entrySizeP M banks base₀ pt).run (x, j) + 5 := by
      rw [hsizes _ (fun x hx => hw' x (List.mem_of_mem_take hx)), ← List.map_take]
    have hg : ∀ (f : ℕ → Option ℕ × Option ℕ), ((List.range (rest.length + 1)).map f).getD k (none, none) = f k := by
      intro f
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    have hW : ((List.take k (rest.map fun x => pt.eval (x, j))).map fun u => u.wires ops wd) =
        (rest.take k).map fun x => (pt.eval (x, j)).wires ops wd := by
      rw [← List.map_take, List.map_map]; rfl
    simp only [chainPiece, appP_run, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
      projectSecond_run, getDP_run, addP_run, sumP_run, mapWithProgram_run, takeP_run, dropP_run, natProgram_run, hL,
      List.drop_one, List.tail_cons, List.getD_cons_zero, juxtNodesAtP_run, bvformP_run, subP_run, hS,
      entrySizeP_run M banks base₀ pt wd t₀ j h0, entrySizeP_run M banks base₀ pt wd _ j (hw' _ hxk),
      entryEmitP_run M banks base₀ pt wd _ j _ (hw' _ hxk), hu, hA, hW, hg, formAt]
  · rw [FTree.emit_form, juxtsF_size, juxtsF_wires]
    simp only [juxtsEmitP, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, hL, List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, if_false,
      Program.fanout_run, bvformP_run, subP_run, addP_run, PTree.BaseP, projectSecond_run, getDP_run, natProgram_run,
      List.getD_cons_zero, sumP_run, mapWithProgram_run, dropP_run, List.drop_one, List.tail_cons, hS,
      entrySizeP_run M banks base₀ pt wd t₀ j h0]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
      Option.getD_some, List.take_length, hsizes rest hw']
    simp only [List.map_map]
    rfl

end Run

end Machine

end SymPlGH.Paper.Section14Record
