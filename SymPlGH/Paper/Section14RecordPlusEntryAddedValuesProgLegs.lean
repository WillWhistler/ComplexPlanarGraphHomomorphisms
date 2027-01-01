module

public import SymPlGH.Paper.Section14RecordPlusDecoRunLegsD
public import SymPlGH.Paper.Section14RecordPlusDecoRunMarkers
public import SymPlGH.Paper.Section14RecordPlusDecoRunVarP
public import SymPlGH.Paper.Section14RecordPlusEntryLegNames

/-!
# The legs read backwards of `D⁺` as a program (Section 14.10, Lemma 14.46; Lemma 14.37)

A target leg read backwards of a local tensor that carries no wire across (`Record.bwdOut`) is read off the words of
the local tensor (`Record.legWords`) and the kind of its node, like the outputs read forwards (`bwdOutP`,
`bwdOutP_run`). The legs read backwards of `D⁺` are the markers of the expansion with markers whose legs pass this
test (`bwdLegsP`, `bwdLegsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run memNP memNP_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run notP notP_run appP
  appP_run singleProgram singleProgram_run optCaseE optCaseE_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

section Bwd

variable {J : Type} {eJ : BitEncoding J}

/-- The test of a target leg read backwards on the words of its tensor. -/
def bwdOutLeg (u v : Word) (o : ℕ) : Bool :=
  decide (u.length ≤ o) && decide (o < u.length + v.length) && ((u ++ v).getD o (0, false)).2

/-- **A target leg read backwards, from the words of its tensor, as a program.** -/
def bwdOutLegP (uvP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB)) (oP : Program J ℕ eJ NB) :
    Program J Bool eJ BB :=
  let u : Program ((Word × Word) × J) Word (prodBitEncoding UVB eJ) (listBitEncoding PB) :=
    (projectFirst _ _).comp (entProgram UVB)
  let w := appP u ((projectSecond (listBitEncoding PB) _).comp (entProgram UVB))
  let c := getDP (inProgram oP) w (0, false)
  optCaseE uvP
    (andP (notP (ltP (inProgram oP) (lengthProgram u))) (andP (ltP (inProgram oP) (lengthProgram w)) ((projectSecond NB BB).comp c)))
    (constant eJ BB false)

theorem bwdOutLegP_run (uvP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB)) (oP : Program J ℕ eJ NB)
    (x : J) : (bwdOutLegP uvP oP).run x = match uvP.run x with
      | some uv => bwdOutLeg uv.1 uv.2 (oP.run x)
      | none => false := by
  unfold bwdOutLegP
  rw [optCaseE_run]
  cases uvP.run x with
  | none => simp [constant_run]
  | some uv =>
      simp only [andP_run, ltP_run, inProgram_run, lengthProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
        entProgram_run, appP_run, getDP_run, notP_run, bwdOutLeg, List.length_append]
      by_cases h1 : oP.run x < uv.1.length <;> by_cases h2 : oP.run x < uv.1.length + uv.2.length <;>
        simp [h1, h2] <;> omega

variable (rP : Program J Record eJ recordData) (iP jProgram oP : Program J ℕ eJ NB)
  (fixedP : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB UVB) (optionBitEncoding NB))
  (wlP : Program Letter Word PB (listBitEncoding PB)) (b : ℕ)
  (detP : Program J (Option (Word × Word)) eJ (optionBitEncoding UVB))

/-- **The target legs read backwards of the local tensors that carry no wire across, as a program.** -/
def bwdOutP : Program J Bool eJ BB :=
  andP (fwdKindP rP iP jProgram) (bwdOutLegP (legWordsP rP iP jProgram fixedP wlP b detP) oP)

theorem bwdOutP_run (x : J) (hfix : ∀ t u v, fixedP.run (t, (u, v)) = (Cat.fixed t u v).map Fin.val)
    (hwl : ∀ a, wlP.run a = Cat.wl a)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    (hdet : ∀ t w, (rP.run x).exprs.getD (iP.run x) (.cup 0) = .detached t w →
      detP.run x = Record.legWords Cat K (rP.run x) (iP.run x) (jProgram.run x)) :
    (bwdOutP rP iP jProgram oP fixedP wlP b detP).run x =
      Record.bwdOut Cat K (rP.run x) (iP.run x) (jProgram.run x) (oP.run x) := by
  rw [bwdOutP, andP_run, bwdOutLegP_run, legWordsP_run Cat K rP iP jProgram fixedP wlP b detP x hfix hwl hb hdet]
  unfold Record.bwdOut
  congr 1
  unfold Record.fwdNode
  have hnode0 : (getDP iP (exprsP rP) (.cup 0)).run x = (rP.run x).exprs.getD (iP.run x) (.cup 0) := by
    simp only [getDP_run, exprsP_run]
  have hbk : Backward ((constant eJ (listBitEncoding wordNodeBits) []).run x) := by
    intro i h; simp [constant_run] at h
  unfold fwdKindP nodeTreeP
  simp only [ifProgram_run, orB, isNatProgram_run, Program.comp_run, nodeFP, enodeFieldsP_run, hnode0, projectFirst_run,
    projectSecond_run, constant_run, memNP_run, mapWithProgram_run, entProgram_run, readoutLegsP_run _ _ x hbk,
    optionGetD_run]
  generalize (rP.run x).exprs.getD (iP.run x) (.cup 0) = N
  cases N <;> simp [ENode.fields]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true, List.mem_map, beq_iff_eq]

end Bwd

/-! ## The legs read backwards of `D⁺` -/

section Legs

variable (CP : Cat.Programs) (KP : K.PlusPrograms) (b : ℕ) {I : Type} {eI : BitEncoding I}
  (rP : Program I Record eI recordData) (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- The record of the input of a marker. -/
abbrev mkR : Program ((ℕ × ℕ × (ℕ × Bool)) × I) Record (prodBitEncoding MKB eI) recordData :=
  rP.comp (projectSecond _ _)
/-- The leg of a marker. -/
abbrev mkLeg : Program ((ℕ × ℕ × (ℕ × Bool)) × I) (ℕ × ℕ × ℕ) (prodBitEncoding MKB eI)
    (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  legOfCodeP ((projectFirst NB PB).comp ((projectSecond NB _).comp (projectFirst MKB eI)))
/-- The node of the leg of a marker. -/
abbrev mkI : Program ((ℕ × ℕ × (ℕ × Bool)) × I) ℕ (prodBitEncoding MKB eI) NB := (projectFirst _ _).comp mkLeg
/-- The local tensor of the leg of a marker. -/
abbrev mkJ : Program ((ℕ × ℕ × (ℕ × Bool)) × I) ℕ (prodBitEncoding MKB eI) NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp mkLeg)
/-- The position of the leg of a marker. -/
abbrev mkO : Program ((ℕ × ℕ × (ℕ × Bool)) × I) ℕ (prodBitEncoding MKB eI) NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp mkLeg)

/-- **The legs read backwards of `D⁺` as a program**, on a record and the tokens of its expansion with markers: the
markers whose legs are target legs read backwards of local tensors that carry no wire across. -/
def bwdLegsP : Program I (List (ℕ × ℕ × (ℕ × Bool))) eI (listBitEncoding MKB) :=
  flatMapWithProgram (markersP tokP)
    (ifProgram (bwdOutP (mkR rP) mkI mkJ mkO CP.fixed CP.wl b
        (detWordsP Cat (mkR rP) mkI mkJ KP.detSrc CP.side CP.wl CP.readoutWire))
      (singleProgram (entProgram MKB)) (constant _ _ []))

/-- **The program computes the legs read backwards of `D⁺`** at a record whose fixed tensors have at most `b`
letters. -/
theorem bwdLegsP_run (i : I) (htok : tokP.run i = (Record.plusTagged Cat K (rP.run i)).2.tokens)
    (hb : ∀ e ∈ (rP.run i).exprs, match e with
      | .fixed _ s g => (legWord (rP.run i).program s).length + (legWord (rP.run i).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run i).program s).length + (legWord (rP.run i).program g).length ≤ b
      | _ => True) :
    (bwdLegsP Cat K CP KP b rP tokP).run i = Record.bwdLegs Cat K (rP.run i) := by
  unfold bwdLegsP Record.bwdLegs
  rw [flatMapWithProgram_run, markersP_run tokP _ i htok]
  induction markers (Record.plusTagged Cat K (rP.run i)).2 with
  | nil => rfl
  | cons e l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      have hdet : ∀ t w, ((mkR rP).run (e, i)).exprs.getD (mkI.run (e, i)) (.cup 0) = .detached t w →
          (detWordsP Cat (mkR rP) mkI mkJ KP.detSrc CP.side CP.wl CP.readoutWire).run (e, i) =
            Record.legWords Cat K ((mkR rP).run (e, i)) (mkI.run (e, i)) (mkJ.run (e, i)) :=
        fun t w hn => detWordsP_run Cat K (mkR rP) mkI mkJ KP.detSrc CP.side CP.wl CP.readoutWire (e, i)
          KP.detSrc_run CP.side_run CP.wl_run CP.readoutWire_run t w hn
      have hB := bwdOutP_run Cat K (mkR rP) mkI mkJ mkO CP.fixed CP.wl b
        (detWordsP Cat (mkR rP) mkI mkJ KP.detSrc CP.side CP.wl CP.readoutWire) (e, i) CP.fixed_run CP.wl_run
        (by simpa [mkR] using hb) hdet
      simp only [mkR, mkI, mkJ, mkO, mkLeg, Program.comp_run, projectFirst_run, projectSecond_run,
        legOfCodeP_run] at hB
      simp only [ifProgram_run, hB, singleProgram_run, entProgram_run, constant_run]
      cases Record.bwdOut Cat K (rP.run i) (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 <;> rfl

end Legs

end SymPlGH.Paper.Section14Record
