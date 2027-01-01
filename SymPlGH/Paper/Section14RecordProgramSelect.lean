module

public import SymPlGH.Paper.Section14RecordProgramSelectBound
public import SymPlGH.Paper.Section14RecordProgramPieces
public import SymPlGH.Even.Direct.Core.CoreReadProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# The machine of the selection (Lemma 14.5 on records, Lemma 14.23)

The machine `selP` reads a record and writes the selected move and dart (`selP_run : selP.run r = selectMove r`):
it lists the darts at which a move could apply (`DartCode.selDarts`: the darts below the tables, then the darts `selC₀`,
`selC₁`), the codes of the five moves at each, and returns the first code and dart at which the test of the move passes
(`appliesCodeP`). The walks of the rotation and of the faces are read on their first `min (count + 1) (|left| + 2)`
darts (`orbitP`), by the fold of one step over the rotation table extended by two zeros.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run flatMapWithProgram flatMapWithProgram_run memP memP_run bandProgram bandProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run addP addP_run ltP ltP_run leP leP_run)

/-! ## Steps of the walks -/

theorem getD_append_zeros (l : List ℕ) (e : ℕ) : (l ++ [0, 0]).getD e 0 = l.getD e 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : e < l.length
  · rw [List.getElem?_append_left h]
  · push_neg at h
    rw [List.getElem?_append_right h, List.getElem?_eq_none h]
    rcases e - l.length with _ | _ | k <;> simp

theorem natSize_getD_le (l : List ℕ) (x : ℕ) : NB.size (l.getD x 0) ≤ LNB.size l := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[x]? with _ | f
  · have : NB.size 0 = 0 := by rw [natBitEncoding_size_eq_natSize]; rfl
    simp only [Option.getD_none, this]
    exact Nat.zero_le _
  · exact elementSize_le_listBitEncodingSize natBitEncoding (List.mem_of_getElem? h)

/-- One step of the rotation on the first table. -/
def rotStepProgram : Program (ℕ × (List ℕ × List ℕ)) ℕ walkInBits NB :=
  getDP (projectFirst NB tablesBits) ((projectFirst LNB LNB).comp (projectSecond NB tablesBits)) 0

theorem rotStepProgram_run (e : ℕ) (t : List ℕ × List ℕ) : rotStepProgram.run (e, t) = t.1.getD e 0 := by
  simp [rotStepProgram]

theorem rotStepP_size (e : ℕ) (t : List ℕ × List ℕ) :
    NB.size (rotStepProgram.run (e, t)) ≤ max (NB.size e) (LNB.size t.1) := by
  rw [rotStepProgram_run]; exact (natSize_getD_le _ _).trans (le_max_right _ _)

/-- One step of the faces: the pairing on the second table, then the rotation on the first. -/
def faceStepP : Program (ℕ × (List ℕ × List ℕ)) ℕ walkInBits NB :=
  getDP (getDP (projectFirst NB tablesBits) ((projectSecond LNB LNB).comp (projectSecond NB tablesBits)) 0)
    ((projectFirst LNB LNB).comp (projectSecond NB tablesBits)) 0

theorem faceStepP_run (e : ℕ) (t : List ℕ × List ℕ) : faceStepP.run (e, t) = t.1.getD (t.2.getD e 0) 0 := by
  simp [faceStepP]

theorem faceStepP_size (e : ℕ) (t : List ℕ × List ℕ) :
    NB.size (faceStepP.run (e, t)) ≤ max (NB.size e) (LNB.size t.1) := by
  rw [faceStepP_run]; exact (natSize_getD_le _ _).trans (le_max_right _ _)

/-! ## The dart code read by machines -/

section Code

variable {I : Type} {eI : BitEncoding I} (g : Program I DartCode eI dartBits)

/-- The pairing of a dart code. -/
def rightP : Program I (List ℕ) eI LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP g)))

/-- The face colours of a dart code. -/
def shadedP : Program I (List Bool) eI (listBitEncoding BB) :=
  (projectFirst (listBitEncoding BB) LNB).comp ((projectSecond (listBitEncoding BB) _).comp
    ((projectSecond LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (dartFieldsP g)))))

@[simp] theorem rightP_run (i : I) : (rightP g).run i = (g.run i).right := rfl
@[simp] theorem shadedP_run (i : I) : (shadedP g).run i = (g.run i).shaded := rfl

/-- The rotation at a dart. -/
def LP (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP x (leftP g) 0
/-- The pairing at a dart. -/
def RP (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP x (rightP g) 0
/-- The walk of the faces at a dart. -/
def FP (x : Program I ℕ eI NB) : Program I ℕ eI NB := LP g (RP g x)
/-- The colour of the face of a dart. -/
def shadedAtP (x : Program I ℕ eI NB) : Program I Bool eI BB := getDP x (shadedP g) false

@[simp] theorem LP_run (x : Program I ℕ eI NB) (i : I) : (LP g x).run i = (g.run i).L (x.run i) := by
  simp [LP, DartCode.L]
@[simp] theorem RP_run (x : Program I ℕ eI NB) (i : I) : (RP g x).run i = (g.run i).R (x.run i) := by
  simp [RP, DartCode.R]
@[simp] theorem FP_run (x : Program I ℕ eI NB) (i : I) : (FP g x).run i = (g.run i).F (x.run i) := by
  simp [FP, DartCode.F]
@[simp] theorem shadedAtP_run (x : Program I ℕ eI NB) (i : I) :
    (shadedAtP g x).run i = (g.run i).shadedAt (x.run i) := by
  simp [shadedAtP, DartCode.shadedAt]

/-- The tables of the walks: the rotation extended by two zeros, and the pairing. -/
def walkTablesP : Program I (List ℕ × List ℕ) eI tablesBits :=
  (appP (leftP g) (constant eI LNB [0, 0])).fanout (rightP g)

theorem iterate_rotStep (c : DartCode) : (fun e => rotStepProgram.run (e, (c.left ++ [0, 0], c.right))) = c.L := by
  funext e; rw [rotStepProgram_run]; exact getD_append_zeros c.left e

theorem iterate_faceStep (c : DartCode) : (fun e => faceStepP.run (e, (c.left ++ [0, 0], c.right))) = c.F := by
  funext e; rw [faceStepP_run]; exact getD_append_zeros c.left _

/-- **The first darts of the walk of the rotation** from a dart (`DartCode.orbit`). -/
def orbitLP (x : Program I ℕ eI NB) : Program I (List ℕ) eI LNB :=
  takeP (addP (countP g) (natProgram 1)) ((tableIteratesProgram rotStepProgram).comp (x.fanout (walkTablesP g)))

/-- **The first darts of the walk of the faces** from a dart (`DartCode.orbit`). -/
def orbitFP (x : Program I ℕ eI NB) : Program I (List ℕ) eI LNB :=
  takeP (addP (countP g) (natProgram 1)) ((tableIteratesProgram faceStepP).comp (x.fanout (walkTablesP g)))

theorem orbit_take (c : DartCode) (f : ℕ → ℕ) (i : ℕ) :
    ((List.range (c.left ++ [0, 0]).length).map fun k => f^[k] i).take (c.count + 1) = c.orbit f i := by
  rw [← List.map_take, List.take_range]
  simp [DartCode.orbit]

@[simp] theorem orbitLP_run (x : Program I ℕ eI NB) (i : I) :
    (orbitLP g x).run i = (g.run i).orbit (g.run i).L (x.run i) := by
  simp only [orbitLP, takeP_run, addP_run, countP_run, natProgram_run, Program.comp_run, Function.comp_apply,
    Program.fanout_run, tableIteratesProgram_run rotStepProgram rotStepP_size]
  have : (walkTablesP g).run i = ((g.run i).left ++ [0, 0], (g.run i).right) := by simp [walkTablesP]
  rw [this, iterate_rotStep, orbit_take]

@[simp] theorem orbitFP_run (x : Program I ℕ eI NB) (i : I) :
    (orbitFP g x).run i = (g.run i).orbit (g.run i).F (x.run i) := by
  simp only [orbitFP, takeP_run, addP_run, countP_run, natProgram_run, Program.comp_run, Function.comp_apply,
    Program.fanout_run, tableIteratesProgram_run faceStepP faceStepP_size]
  have : (walkTablesP g).run i = ((g.run i).left ++ [0, 0], (g.run i).right) := by simp [walkTablesP]
  rw [this, iterate_faceStep, orbit_take]

/-- The darts of a list below a number, as a list read with the input. -/
def belowP (l : Program I (List ℕ) eI LNB) (n : Program I ℕ eI NB) : Program I (List ℕ) eI LNB :=
  flatMapWithProgram l (ifProgram (ltP (entProgram NB) (inProgram n)) (singleProgram (entProgram NB)) (constant _ LNB []))

theorem flatMap_ite_eq_filter (p : ℕ → Bool) : ∀ l : List ℕ,
    (l.flatMap fun a => if p a then [a] else []) = l.filter p
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_eq_filter p l]
      cases p a <;> rfl

@[simp] theorem belowP_run (l : Program I (List ℕ) eI LNB) (n : Program I ℕ eI NB) (i : I) :
    (belowP l n).run i = (l.run i).filter fun x => decide (x < n.run i) := by
  simp only [belowP, flatMapWithProgram_run, ifProgram_run, ltP_run, entProgram_run, inProgram_run, singleProgram_run, constant_run]
  exact flatMap_ite_eq_filter _ _

end Code

/-! ## The test of a move -/

section Test

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- The darts of the outer face of a record. -/
def OuterP : Program I (List ℕ) eI LNB :=
  (projectFirst LNB _).comp (getDP (natProgram 0) (facesP r) ([], [], 0))

@[simp] theorem outerP_run (i : I) : (OuterP r).run i = (r.run i).outerDarts := by
  simp only [OuterP, Program.comp_run, Function.comp_apply, getDP_run, natProgram_run, facesP_run, projectFirst_run,
    Record.outerDarts]
  rcases (r.run i).faces with _ | ⟨f, fs⟩ <;> rfl

/-- The number of darts of a record. -/
abbrev cntProgram : Program I ℕ eI NB := countP (graphP r)

/-- A dart is not on the outer face. -/
def notOuterP : Program I Bool eI BB := notP (memP d (OuterP r))

/-- The rotation at a dart turns twice back to it and moves it. -/
def twoLP : Program I Bool eI BB :=
  bandProgram (bandProgram (ltP d (cntProgram r)) (eqP (LP (graphP r) (LP (graphP r) d)) d)) (notP (eqP (LP (graphP r) d) d))

/-- The walk of the faces at a dart turns twice back to it and moves it. -/
def twoFP : Program I Bool eI BB :=
  bandProgram (bandProgram (ltP d (cntProgram r)) (eqP (FP (graphP r) (FP (graphP r) d)) d)) (notP (eqP (FP (graphP r) d) d))

/-- The test of the contraction. -/
def contractionP : Program I Bool eI BB :=
  bandProgram (twoLP r d) (notP (memP (RP (graphP r) (LP (graphP r) d)) (orbitLP (graphP r) (RP (graphP r) d))))

/-- The test of a bigon of a colour. -/
def bigonP (shaded : Bool) : Program I Bool eI BB :=
  bandProgram (bandProgram (bandProgram (twoFP r d) (notOuterP r d))
      (if shaded then shadedAtP (graphP r) d else notP (shadedAtP (graphP r) d)))
    (notP (memP (RP (graphP r) (FP (graphP r) d)) (orbitFP (graphP r) (RP (graphP r) d))))

/-- The petal condition of a doubled leaf. -/
def petalP : Program I Bool eI BB :=
  bandProgram (bandProgram (twoLP r d) (eqP (LP (graphP r) (RP (graphP r) d)) (RP (graphP r) (LP (graphP r) d))))
    (notOuterP r d)

/-- The test of the shaded leaf. -/
def shadedLeafP : Program I Bool eI BB := bandProgram (petalP r d) (shadedAtP (graphP r) d)

/-- The test of the unshaded leaf. -/
def unshadedLeafP : Program I Bool eI BB :=
  bandProgram (bandProgram (petalP r d) (notP (shadedAtP (graphP r) d)))
    (leP (natProgram 4) (lengthProgram (belowP ((dedupFramedList NB).comp (orbitLP (graphP r) (RP (graphP r) d))) (cntProgram r))))

theorem length_filter_of_mem_iff (p : ℕ → Bool) {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : (l₁.filter p).length = (l₂.filter p).length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (h₁.filter _) (h₂.filter _)]
  intro x
  simp only [List.mem_filter, h]

theorem contractionP_run (i : I) : (contractionP r d).run i = appliesB (r.run i) .contraction (d.run i) := by
  simp [contractionP, twoLP, appliesB, List.contains_eq_mem, Bool.and_assoc, Bool.beq_eq_decide_eq]
  all_goals congr

theorem bigonP_true_run (i : I) : (bigonP r d true).run i = appliesB (r.run i) .shadedBigon (d.run i) := by
  simp [bigonP, twoFP, notOuterP, appliesB, List.contains_eq_mem, Bool.and_assoc, Bool.beq_eq_decide_eq]
  all_goals congr

theorem bigonP_false_run (i : I) : (bigonP r d false).run i = appliesB (r.run i) .unshadedBigon (d.run i) := by
  simp [bigonP, twoFP, notOuterP, appliesB, List.contains_eq_mem, Bool.and_assoc, Bool.beq_eq_decide_eq]
  all_goals congr

theorem shadedLeafP_run (i : I) : (shadedLeafP r d).run i = appliesB (r.run i) .shadedLeaf (d.run i) := by
  simp [shadedLeafP, petalP, twoLP, notOuterP, appliesB, List.contains_eq_mem, Bool.and_assoc, Bool.beq_eq_decide_eq]
  all_goals congr

theorem unshadedLeafP_run (i : I) : (unshadedLeafP r d).run i = appliesB (r.run i) .unshadedLeaf (d.run i) := by
  have hlen := fun p => length_filter_of_mem_iff p
    (dedupFramedList_run_nodup NB ((r.run i).graph.orbit (r.run i).graph.L ((r.run i).graph.R (d.run i))))
    (List.nodup_dedup ((r.run i).graph.orbit (r.run i).graph.L ((r.run i).graph.R (d.run i))))
    (fun x => (mem_dedupFramedList_run NB _ x).trans List.mem_dedup.symm)
  simp only [unshadedLeafP, petalP, twoLP, notOuterP, bandProgram_run, ltP_run, eqP_run, notP_run, leP_run, memP_run,
    natProgram_run, lengthProgram_run, belowP_run, Program.comp_run, Function.comp_apply, orbitLP_run, LP_run, RP_run,
    shadedAtP_run, outerP_run, graphP_run, countP_run, hlen]
  simp [appliesB, List.contains_eq_mem, Bool.and_assoc, Bool.beq_eq_decide_eq, hlen, -dedupFramedList_run]
  all_goals congr

/-- **The test of a move by its code.** -/
def appliesCodeP (c : Program I ℕ eI NB) : Program I Bool eI BB :=
  ifProgram (isNatProgram c 0) (contractionP r d) (ifProgram (isNatProgram c 1) (bigonP r d true) (ifProgram (isNatProgram c 2) (bigonP r d false)
    (ifProgram (isNatProgram c 3) (shadedLeafP r d) (unshadedLeafP r d))))

@[simp] theorem appliesCodeP_run (c : Program I ℕ eI NB) (i : I) :
    (appliesCodeP r d c).run i = appliesCode (r.run i) (c.run i) (d.run i) := by
  simp only [appliesCodeP, ifProgram_run, isNatProgram_run, contractionP_run, bigonP_true_run, bigonP_false_run,
    shadedLeafP_run, unshadedLeafP_run, appliesCode]
  by_cases h0 : c.run i = 0 <;> by_cases h1 : c.run i = 1 <;> by_cases h2 : c.run i = 2 <;>
    by_cases h3 : c.run i = 3 <;> simp [h0, h1, h2, h3]

end Test

/-! ## The selection -/

/-- A code and a dart with the record. -/
abbrev CandIn := (ℕ × ℕ) × Record

/-- The encoding of a code and a dart with the record. -/
abbrev candInBits : BitEncoding CandIn := prodBitEncoding (prodBitEncoding NB NB) recordData

/-- **The test of a move at a code and a dart**, with the record. -/
def selCandTestP : Program CandIn Bool candInBits BB :=
  appliesCodeP (projectSecond (prodBitEncoding NB NB) recordData)
    ((projectSecond NB NB).comp (projectFirst (prodBitEncoding NB NB) recordData))
    ((projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB) recordData))

@[simp] theorem selCandTestP_run (c d : ℕ) (r : Record) : selCandTestP.run ((c, d), r) = appliesCode r c d := by
  simp [selCandTestP]

/-- The two darts `selC₀`, `selC₁` in order. -/
def extraListP : Program Record (List ℕ) recordData LNB :=
  let g := graphP (Program.identity recordData)
  let selC₀ := LP g (natProgram 0)
  let selC₁ := FP g selC₀
  ifProgram (ltP selC₁ selC₀) (consP selC₁ (singleProgram selC₀)) (ifProgram (ltP selC₀ selC₁) (consP selC₀ (singleProgram selC₁)) (singleProgram selC₀))

/-- The bound of the tables of a record. -/
def tableLenP : Program Record ℕ recordData NB :=
  lengthProgram (appP (leftP (graphP (Program.identity recordData))) (rightP (graphP (Program.identity recordData))))

/-- **The darts at which a move could apply** (`DartCode.selDarts`). -/
def selDartsP : Program Record (List ℕ) recordData LNB :=
  appP (takeP (cntProgram (Program.identity recordData)) (indicesP (appP (leftP (graphP (Program.identity recordData)))
      (rightP (graphP (Program.identity recordData))))))
    (flatMapWithProgram extraListP (ifProgram (bandProgram (leP (inProgram tableLenP) (entProgram NB)) (ltP (entProgram NB) (inProgram
      (cntProgram (Program.identity recordData))))) (singleProgram (entProgram NB)) (constant _ LNB [])))

theorem selDartsP_run (r : Record) : selDartsP.run r = r.graph.selDarts := by
  have hx : extraListP.run r = (if r.graph.selC₁ < r.graph.selC₀ then [r.graph.selC₁, r.graph.selC₀]
      else if r.graph.selC₀ < r.graph.selC₁ then [r.graph.selC₀, r.graph.selC₁] else [r.graph.selC₀]) := by
    simp only [extraListP, ifProgram_run, ltP_run, consP_run, singleProgram_run, FP_run, LP_run, natProgram_run, graphP_run,
      Program.identity_run, DartCode.selC₀, DartCode.selC₁, decide_eq_true_eq]
    all_goals congr
  simp only [selDartsP, appP_run, takeP_run, indicesP_run, leftP_run, rightP_run, graphP_run,
    Program.identity_run, countP_run, List.length_append, List.take_range, flatMapWithProgram_run, hx, ifProgram_run,
    bandProgram_run, leP_run, inProgram_run, entProgram_run, ltP_run, singleProgram_run, constant_run, tableLenP, lengthProgram_run]
  rw [flatMap_ite_eq_filter]
  rfl

/-- The codes of the five moves at a dart. -/
def codesAtP : Program (ℕ × Record) (List (ℕ × ℕ)) (prodBitEncoding NB recordData)
    (listBitEncoding (prodBitEncoding NB NB)) :=
  let d : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB := entProgram NB
  let cd (k : ℕ) := (natProgram k).fanout d
  consP (cd 0) (consP (cd 1) (consP (cd 2) (consP (cd 3) (singleProgram (cd 4)))))

@[simp] theorem codesAtP_run (d : ℕ) (r : Record) : codesAtP.run (d, r) = moveCodesAt d := by
  simp [codesAtP, moveCodesAt]

/-- The codes and darts at which the test of the move passes, in order. -/
def passingP : Program Record (List (ℕ × ℕ)) recordData (listBitEncoding (prodBitEncoding NB NB)) :=
  flatMapWithProgram (flatMapWithProgram selDartsP codesAtP)
    (ifProgram selCandTestP (singleProgram (entProgram (prodBitEncoding NB NB))) (constant _ (listBitEncoding (prodBitEncoding NB NB)) []))

theorem flatMap_ite_eq_filter' {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.flatMap fun a => if p a then [a] else []) = l.filter p
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_eq_filter' p l]
      cases p a <;> rfl

theorem passingP_run (r : Record) :
    passingP.run r = (r.graph.selDarts.flatMap moveCodesAt).filter fun cd => appliesCode r cd.1 cd.2 := by
  simp only [passingP, flatMapWithProgram_run, selDartsP_run, codesAtP_run, ifProgram_run, entProgram_run, singleProgram_run,
    constant_run]
  rw [← flatMap_ite_eq_filter']
  congr 1
  funext cd
  rw [selCandTestP_run]

/-- **The machine of the selection**: the first code and dart at which a move applies. -/
def selP : Program Record (Option (ℕ × ℕ)) recordData (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) :=
  (selectOptionalFramedList (prodBitEncoding NB NB)).comp ((natProgram 0).fanout passingP)

/-- **The machine of the selection computes the selection.** -/
theorem selP_run (r : Record) : selP.run r = selectMove r := by
  simp only [selP, Program.comp_run, Function.comp_apply, Program.fanout_run, natProgram_run, selectOptionalFramedList_run,
    passingP_run, selectMove_eq_codes]
  rw [← List.head?_filter, List.head?_eq_getElem?]

end SymPlGH.Paper.Section14Record
