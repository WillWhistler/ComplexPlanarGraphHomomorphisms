module

public import SymPlGH.Paper.Section14DecorationsRecordComputed
public import SymPlGH.Paper.Section14DecorationsProgramRun

/-!
# The sequence of an occurrence of Lemma 14.47 is computed in polynomial time (Section 14.10)

The bijection `a_o` of an occurrence `o = (s, o)` of a node `Y` is obtained by the multiplications of the common
sequence followed by those of the occurrence (`RibbonDiagram.occCode Y s o`): one for its own place and one for each
slot through which it is reached. The second part is read off the code of the diagram and the address of the
occurrence by a structured program (`occProgram`, `occProgram_run`), and the whole sequence of `a_o` from `D⁺` and the
address (`occRecordP`, `occRecordP_run`, `occRecord_polytime`); the labels are not read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run lengthProgram lengthProgram_run revProgram revProgram_run natPairP natPairP_run
  idxOfProgram idxOfProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run singleProgram singleProgram_run appP appP_run
  addP addP_run)

/-! ## The sequence of an occurrence on the code -/

section C

variable (c : DCode)

/-- The place of a piece of key code `k` in the path of `Y`, on the code. -/
def occIdxC (Y k : ℕ) : ℕ := ((descC c Y).map segKeyC).idxOf k

/-- The multiplication for the slot `i` from the inside, on the code: the address read from the inside `rs`, with
`k` slots. -/
def occInstrC (Y : ℕ) (rs : List (ℕ × ℕ)) (k i : ℕ) : InstrC :=
  ((10, 0, 0, i + 1), (10, 0, 0, i), false,
    (7, (if i + 1 < k then (rs.getD (i + 1) (0, 0)).1 else Y),
      occIdxC c (if i + 1 < k then (rs.getD (i + 1) (0, 0)).1 else Y)
        (Nat.pair 1 (Nat.pair (rs.getD i (0, 0)).1 (rs.getD i (0, 0)).2)), 0), false)

/-- The multiplication at the own place of the occurrence, on the code. -/
def occBaseC (Y : ℕ) (rs : List (ℕ × ℕ)) (k o : ℕ) : InstrC :=
  ((10, 0, 0, 0), (4, (if 0 < k then (rs.getD 0 (0, 0)).1 else Y),
    occIdxC c (if 0 < k then (rs.getD 0 (0, 0)).1 else Y) (Nat.pair 0 o), 0), false, oneR, false)

/-- **The multiplications of an occurrence, on the code**: at its own place, then one for each slot from the inside
out. -/
def occC (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) : List InstrC :=
  occBaseC c Y s.reverse s.length o :: (List.range s.length).map (occInstrC c Y s.reverse s.length)

end C

namespace RibbonDiagram

variable (D : RibbonDiagram)

theorem occIdxC_code (Y : ℕ) (k : ℕ ⊕ (ℕ × ℕ)) : occIdxC D.code Y (keyCode k) = D.segIdx Y k := by
  unfold occIdxC segIdx
  rw [descC_code]
  exact idxOf_key_code k _

theorem getD_reverse_append_left (s : List (ℕ × ℕ)) (x : ℕ × ℕ) {i : ℕ} (hi : i < s.length) :
    (s.reverse ++ [x]).getD i (0, 0) = s.reverse.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_reverse]; exact hi)]

theorem getD_reverse_append_right (s : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (s.reverse ++ [x]).getD s.length (0, 0) = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
  simp

/-- **The code computes the multiplications of an occurrence.** -/
theorem occC_code : ∀ (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ), occC D.code Y s o = (D.occCode Y s o).map Instr.code
  | Y, [], o => by
      simp only [occC, occCode, List.reverse_nil, List.length_nil, List.range_zero, List.map_nil, List.map_cons,
        occBaseC, lt_irrefl, ↓reduceIte, Instr.code]
      rw [show Nat.pair 0 o = keyCode (.inl o) from rfl, occIdxC_code]
  | Y, (P, cc) :: s, o => by
      rw [occCode, List.map_append, ← occC_code P s o]
      simp only [occC, List.reverse_cons, List.length_cons, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, List.cons_append]
      congr 1
      · simp only [occBaseC, Nat.succ_pos, ↓reduceIte]
        rcases Nat.eq_zero_or_pos s.length with h0 | hpos
        · rw [List.length_eq_zero_iff.mp h0]
          simp
        · rw [getD_reverse_append_left s (P, cc) hpos]
          simp [hpos]
      · congr 1
        · refine List.map_congr_left fun i hi => ?_
          have hi' : i < s.length := List.mem_range.mp hi
          simp only [occInstrC, getD_reverse_append_left s (P, cc) hi']
          by_cases h : i + 1 < s.length
          · rw [getD_reverse_append_left s (P, cc) h]
            simp [h, show i + 1 < s.length + 1 by omega]
          · have he : i + 1 = s.length := by omega
            rw [he, getD_reverse_append_right]
            simp [h]
        · simp only [occInstrC, lt_irrefl, ↓reduceIte, getD_reverse_append_right, Instr.code, List.map_cons,
            List.map_nil]
          rw [show Nat.pair 1 (Nat.pair P cc) = keyCode (.inr (P, cc)) from rfl, occIdxC_code]

end RibbonDiagram

/-! ## The program -/

/-- The encoding of an address of an occurrence: the node, the slots from the outside in, and the own place. -/
abbrev OccB : BitEncoding (ℕ × List (ℕ × ℕ) × ℕ) :=
  prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB)

section Prog

variable {Z : Type} {eZ : BitEncoding Z}

/-- The place of a piece in the path of a node, as a program. -/
def occIdxCP (cP : Program Z DCode eZ DB) (Y k : Program Z ℕ eZ NB) : Program Z ℕ eZ NB :=
  idxOfProgram k (mapWithProgram (descCP cP Y) segKeyCP)

theorem occIdxCP_run (cP : Program Z DCode eZ DB) (Y k : Program Z ℕ eZ NB) (z : Z) :
    (occIdxCP cP Y k).run z = occIdxC (cP.run z) (Y.run z) (k.run z) := by
  simp only [occIdxCP, idxOfProgram_run, mapWithProgram_run, descCP_run, occIdxC]
  congr 1
  exact List.map_congr_left fun x _ => segKeyCP_run x z

end Prog

/-- The code of the diagram, in the input. -/
abbrev ocP : Program (DCode × ℕ × List (ℕ × ℕ) × ℕ) DCode (prodBitEncoding DB OccB) DB := projectFirst _ _
/-- The node of the occurrence, in the input. -/
abbrev oYP : Program (DCode × ℕ × List (ℕ × ℕ) × ℕ) ℕ (prodBitEncoding DB OccB) NB :=
  (projectFirst _ _).comp (projectSecond _ _)
/-- The slots of the occurrence, in the input. -/
abbrev osP : Program (DCode × ℕ × List (ℕ × ℕ) × ℕ) (List (ℕ × ℕ)) (prodBitEncoding DB OccB)
    (listBitEncoding (prodBitEncoding NB NB)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
/-- The own place of the occurrence, in the input. -/
abbrev ooP : Program (DCode × ℕ × List (ℕ × ℕ) × ℕ) ℕ (prodBitEncoding DB OccB) NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The multiplication at the own place, as a program. -/
def occBaseCP : Program (DCode × ℕ × List (ℕ × ℕ) × ℕ) InstrC (prodBitEncoding DB OccB) InstrB :=
  let last := ifProgram (ltP (natProgram 0) (lengthProgram osP))
    ((projectFirst _ _).comp (getDP (natProgram 0) (revProgram osP) (0, 0))) oYP
  instrP (cregP (10, 0, 0, 0))
    (regP (natProgram 4) last (occIdxCP ocP last (natPairP (natProgram 0) ooP)) (natProgram 0))
    (cboolP false) (cregP oneR) (cboolP false)

theorem occBaseCP_run (z : DCode × ℕ × List (ℕ × ℕ) × ℕ) :
    occBaseCP.run z = occBaseC z.1 z.2.1 z.2.2.1.reverse z.2.2.1.length z.2.2.2 := by
  simp only [occBaseCP, occBaseC, instrP_run, regP_run, cregP_run, cboolP_run, ifProgram_run, ltP_run, natProgram_run,
    lengthProgram_run, occIdxCP_run, natPairP_run, getDP_run, revProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, decide_eq_true_eq]

/-- The multiplication for a slot, as a program in a body over the slot from the inside. -/
def occInstrCP : Program (ℕ × DCode × ℕ × List (ℕ × ℕ) × ℕ) InstrC (prodBitEncoding NB (prodBitEncoding DB OccB))
    InstrB :=
  let i : Program (ℕ × DCode × ℕ × List (ℕ × ℕ) × ℕ) ℕ (prodBitEncoding NB (prodBitEncoding DB OccB)) NB :=
    entProgram NB
  let rs := inProgram (eA := NB) (revProgram osP)
  let k := inProgram (eA := NB) (lengthProgram osP)
  let nd := ifProgram (ltP (addP i (natProgram 1)) k)
    ((projectFirst _ _).comp (getDP (addP i (natProgram 1)) rs (0, 0))) (inProgram (eA := NB) oYP)
  let pc := getDP i rs (0, 0)
  instrP (regP (natProgram 10) (natProgram 0) (natProgram 0) (addP i (natProgram 1)))
    (regP (natProgram 10) (natProgram 0) (natProgram 0) i) (cboolP false)
    (regP (natProgram 7) nd
      (occIdxCP (inProgram (eA := NB) ocP) nd
        (natPairP (natProgram 1) (natPairP ((projectFirst _ _).comp pc) ((projectSecond _ _).comp pc))))
      (natProgram 0))
    (cboolP false)

theorem occInstrCP_run (i : ℕ) (z : DCode × ℕ × List (ℕ × ℕ) × ℕ) :
    occInstrCP.run (i, z) = occInstrC z.1 z.2.1 z.2.2.1.reverse z.2.2.1.length i := by
  simp only [occInstrCP, occInstrC, instrP_run, regP_run, cregP_run, cboolP_run, ifProgram_run, ltP_run,
    natProgram_run, lengthProgram_run, occIdxCP_run, natPairP_run, getDP_run, revProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, decide_eq_true_eq, addP_run, entProgram_run, inProgram_run]

/-- **The multiplications of an occurrence, as a program** on the code of the diagram and the address. -/
def occProgram : Program (DCode × ℕ × List (ℕ × ℕ) × ℕ) (List InstrC) (prodBitEncoding DB OccB)
    (listBitEncoding InstrB) :=
  EvenProg.consP occBaseCP (mapWithProgram ((idxsProgram (prodBitEncoding NB NB)).comp osP) occInstrCP)

theorem occProgram_run (c : DCode) (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    occProgram.run (c, Y, s, o) = occC c Y s o := by
  simp only [occProgram, EvenProg.consP_run, mapWithProgram_run, Program.comp_run, idxsProgram_run, occBaseCP_run,
    occInstrCP_run, occC]
  rfl

/-- **The multiplications of an occurrence are computed in polynomial time** from the code and the address. -/
theorem occ_polytime : PolytimeComputable (prodBitEncoding DB OccB) (listBitEncoding InstrB) occProgram.run :=
  occProgram.toPolytimeComputable

/-! ## At a record -/

section Record

variable {n : ℕ} (S : CouponSignature n)

/-- **The sequence of the bijection of an occurrence at `D⁺`, as a program on `D⁺` and the address**: the common
sequence followed by the multiplications of the occurrence. -/
def occRecordP : Program (CCtx × ℕ × List (ℕ × ℕ) × ℕ) (List InstrC) (prodBitEncoding CCtxB OccB)
    (listBitEncoding InstrB) :=
  appP ((slpRecordP S).comp (projectFirst _ _))
    (occProgram.comp (((ribbonCodeP S).comp (projectFirst _ _)).fanout (projectSecond _ _)))

/-- **The sequence of the bijection of an occurrence is computed in polynomial time** from `D⁺` and the address. -/
theorem occRecord_polytime :
    PolytimeComputable (prodBitEncoding CCtxB OccB) (listBitEncoding InstrB) (occRecordP S).run :=
  (occRecordP S).toPolytimeComputable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The program computes the sequence of the bijection of an occurrence at `D⁺`.** -/
theorem occRecordP_run (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    (occRecordP P.R.signature).run (Record.cctx Cat K r, Y, s, o) =
      ((Record.ribbonDiagram Cat K r).slp ++ (Record.ribbonDiagram Cat K r).occCode Y s o).map Instr.code := by
  simp only [occRecordP, appP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    slpRecordP_run, ribbonCodeP_record, occProgram_run, RibbonDiagram.occC_code, List.map_append]

end Record

end SymPlGH.Paper.Decorations
