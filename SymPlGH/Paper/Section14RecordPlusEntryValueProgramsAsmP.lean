module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsAsmC

/-!
# The values of the chains from the starts, of the decorations and of the members as programs (Section 14.10,
Lemma 14.47; Lemma 14.37)

The value of a step from a start (`stepValSC`) and of a chain from a start (`startValK`) are programs on the contexts
(`stepValSCP`, `startValP`); so are the tuples of the chains from the starts of the letter nodes and to the letters of
the leaves of their own (`startCodesP`, `extraCodesP`, from the search of `D⁺`), the value of a decoration node
(`decoValP`) and the member of a word node (`memberValP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  subP subP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run
  flatMapWithProgram flatMapWithProgram_run)

/-- **The leaf of a number among the leaves with their regions**, as a program. -/
def leafFindP {I H V : Type} {eI : BitEncoding I} [Fintype H] [Fintype V]
    (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V))) (o : Program I ℕ eI NB) :
    Program I (Option (LeafE H V)) eI (optionBitEncoding (leB H V)) :=
  headOptP (flatMapWithProgram lv (ifProgram (eqNatV ((projectFirst _ _).comp (entProgram _)) (inProgram o)) (singleProgram (entProgram _))
    (constant _ _ [])))

theorem leafFindP_run {I H V : Type} {eI : BitEncoding I} [Fintype H] [Fintype V]
    (lv : Program I (List (LeafE H V)) eI (listBitEncoding (leB H V))) (o : Program I ℕ eI NB) (i : I) :
    (leafFindP lv o).run i = (lv.run i).find? fun le => le.1 == o.run i := by
  simp only [leafFindP, headOptP_run, flatMapWithProgram_run, ifProgram_run, eqNatV_run, Program.comp_run, projectFirst_run,
    entProgram_run, inProgram_run, singleProgram_run, constant_run]
  rw [flatMap_single_eq_filter, List.head?_filter]
  apply find?_congrV
  intro a
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => of_decide_eq_true (of_decide_eq_true h), fun h => decide_eq_true (decide_eq_true h)⟩

/-- The product of two finite group elements, as a program. -/
def mulFinP {V : Type} [Group V] [Fintype V] : Program (V × V) V (prodBitEncoding (valB V) (valB V)) (valB V) :=
  ofFiniteDomain _ _ fun z => z.1 * z.2

@[simp] theorem mulFinP_run {V : Type} [Group V] [Fintype V] (z : V × V) : (mulFinP (V := V)).run z = z.1 * z.2 := rfl

section AsmP

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- The full context: the context of the search, the contexts of the values, and the tables of the ribbons at fuel
`n0` and `n0 + 1` and of the corrections. -/
abbrev FC (G V : Type) := (SrC × (SVC G V × CCtx)) × (List V × (List V × List V))

/-- The encoding of the full context. -/
abbrev fcB (G V : Type) [Fintype G] [Fintype V] : BitEncoding (FC G V) :=
  prodBitEncoding (prodBitEncoding SrCB (rcB G V))
    (prodBitEncoding (listBitEncoding (valB V)) (prodBitEncoding (listBitEncoding (valB V)) (listBitEncoding (valB V))))

/-- **The full context at a record and a text tuple.** -/
def Record.fullCtx (r : Record) (y : List (Fin d)) : FC G VG :=
  ((Record.srCtx Cat K r, (Record.valCtx Cat K TL hτ code r y, Record.cctx Cat K r)),
    (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program),
      (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1),
        refTable Cat K TL hτ code r y (Cat.n0 r.program))))

section Proj

variable {I V : Type} {eI : BitEncoding I} [Fintype V] (fc : Program I (FC G V) eI (fcB G V))

/-- The context of the search. -/
abbrev fSr : Program I SrC eI SrCB := (projectFirst _ _).comp ((projectFirst _ _).comp fc)
/-- The context of the values. -/
abbrev fSvc : Program I (SVC G V) eI (svcB G V) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp fc))
/-- The context of the chains. -/
abbrev fCc : Program I CCtx eI CCtxB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp fc))
/-- The table of the ribbons at fuel `n0`. -/
abbrev fRib : Program I (List V) eI (listBitEncoding (valB V)) := (projectFirst _ _).comp ((projectSecond _ _).comp fc)
/-- The table of the ribbons at fuel `n0 + 1`. -/
abbrev fRv : Program I (List V) eI (listBitEncoding (valB V)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fc))
/-- The table of the corrections. -/
abbrev fRef : Program I (List V) eI (listBitEncoding (valB V)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fc))

end Proj

local notation "SE" => prodBitEncoding SSCB (fcB G VG)

/-- **The value of the step of a chain from a start**, as a program on its tuple and the full context. -/
def stepValSCP : Program (SSC × FC G VG) VG SE (valB VG) :=
  let s : Program _ SSC SE SSCB := projectFirst _ _
  let fc : Program _ (FC G VG) SE (fcB G VG) := projectSecond _ _
  let tag : Program _ ℕ SE NB := (projectFirst _ _).comp s
  let a : Program _ ℕ SE NB := (projectFirst _ _).comp ((projectSecond _ _).comp s)
  let b : Program _ ℕ SE NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp s))
  let dir : Program _ Bool SE BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp s))
  let svc := fSvc fc
  let lv : Program _ (List (LeafE G VG)) SE _ := (projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp svc))
  let pctx : Program _ (PCtxV G) SE (ppCtxB G) := (projectFirst _ _).comp ((projectSecond _ _).comp svc)
  let band : Program _ VG SE (valB VG) := (bandValP (R₀ := P.R)).comp ((a.fanout b).fanout ((projectFirst _ _).comp svc))
  let F := prodBitEncoding (leB G VG) SE
  let le : Program (LeafE G VG × _) (LeafE G VG) F (leB G VG) := entProgram _
  let cv : Program (LeafE G VG × _) VG F (valB VG) :=
    (crossValP hτ P.X letterP letter_run).comp
      (((((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp le)))).fanout
        ((projectFirst _ _).comp ((projectSecond _ _).comp le))).fanout ((subP (inProgram b) (natProgram 1)).fanout (inProgram b))).fanout
        (inProgram pctx))
  let cross : Program _ VG SE (valB VG) := EvenProg.optCaseE (leafFindP lv a) cv (constant _ _ 1)
  let rib : Program _ VG SE (valB VG) := (ribAtP TL hτ letterP letter_run).comp ((a.fanout (fRib fc)).fanout
    (svc.fanout (fCc fc)))
  let v : Program _ VG SE (valB VG) :=
    ifProgram (isNatProgram tag 0) band (ifProgram (isNatProgram tag 1) cross (ifProgram (isNatProgram tag 3) rib (constant _ _ 1)))
  let inv : Program VG VG (valB VG) (valB VG) := ofFiniteDomain _ _ fun x => x⁻¹
  ifProgram (isNatProgram tag 0) (ifProgram dir v (inv.comp v)) (ifProgram (isNatProgram tag 1) (ifProgram dir v (inv.comp v))
    (ifProgram (isNatProgram tag 3) (ifProgram dir v (inv.comp v)) (constant _ _ 1)))

theorem stepValSCP_run (r : Record) (y : List (Fin d)) (s : SSC) :
    (stepValSCP TL hτ letterP letter_run).run (s, Record.fullCtx Cat K TL hτ code r y) =
      stepValSC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program)) s := by
  obtain ⟨t, a, b, dir⟩ := s
  unfold stepValSCP stepValSC
  have hband : ∀ (i k : ℕ), (bandValP (R₀ := P.R)).run ((i, k), (Record.valCtx Cat K TL hτ code r y).1) =
      bandValL TL hτ (Record.valCtx Cat K TL hτ code r y).1 i k := fun i k => bandValP_run i k _
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    Record.fullCtx, hband, EvenProg.optCaseE_run, leafFindP_run, ribAtP_run Cat K TL hτ code letterP letter_run,
    ofFiniteDomain_run, constant_run]
  unfold leafOfNum
  cases hf : (Record.plusLeaves Cat K TL hτ code r y).find? (fun le => le.1 == a) <;>
    by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> by_cases h3 : t = 3 <;> cases dir <;>
    simp [hf, h0, h1, h3, crossValP_run hτ P.X letterP letter_run, Record.valCtx]

theorem stepValSCP_size (acc : VG) (e : SSC × FC G VG) :
    (valB VG).size (((mulFinP (V := VG)).comp ((((stepValSCP TL hτ letterP letter_run).comp (projectSecond _ _)).fanout
      (projectFirst _ _)))).run (acc, e)) ≤ (valB VG).size acc + 0 * (prodBitEncoding SSCB (fcB G VG)).size e + valC VG := by
  have : (valB VG).size (((mulFinP (V := VG)).comp ((((stepValSCP TL hτ letterP letter_run).comp
    (projectSecond _ _)).fanout (projectFirst _ _)))).run (acc, e)) ≤ valC VG := finTypeBits_size_le VG _
  omega

/-- **The value of a chain from a start**, as a program on the tuples of its steps and the full context. -/
def startValP {I : Type} {eI : BitEncoding I} (cs : Program I (List SSC) eI (listBitEncoding SSCB))
    (fc : Program I (FC G VG) eI (fcB G VG)) : Program I VG eI (valB VG) :=
  (linFold (valB VG) SE ((mulFinP (V := VG)).comp ((((stepValSCP TL hτ letterP letter_run).comp
    (projectSecond _ _)).fanout (projectFirst _ _)))) 0 _ (stepValSCP_size TL hτ letterP letter_run)).comp
    ((constant _ _ 1).fanout (mapWithProgram cs ((entProgram _).fanout (inProgram fc))))

theorem startValP_run {I : Type} {eI : BitEncoding I} (cs : Program I (List SSC) eI (listBitEncoding SSCB))
    (fc : Program I (FC G VG) eI (fcB G VG)) (z : I) (r : Record) (y : List (Fin d))
    (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (startValP TL hτ letterP letter_run cs fc).run z =
      startValK TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program)) (cs.run z) := by
  simp only [startValP, Program.comp_run, Program.fanout_run, linFold_run, constant_run, mapWithProgram_run, entProgram_run,
    inProgram_run, List.foldl_map, mulFinP_run, projectFirst_run, projectSecond_run, hfc,
    stepValSCP_run Cat K TL hτ code letterP letter_run, startValK]

/-- **The tuples of the chain from the start of the ribbon of the letter node `Y`**, as a program. -/
def startCodesP {I : Type} {eI : BitEncoding I} (Y : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG)) :
    Program I (List SSC) eI (listBitEncoding SSCB) :=
  optGetDP (EvenProg.optMapProgram (startWalkNS (P := P) (fSr fc) Y) Y ((projectSecond _ _).comp (projectFirst _ _))
    ((0, 0), []) []) []

theorem startCodesP_run {I : Type} {eI : BitEncoding I} (Y : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG))
    (z : I) (r : Record) (y : List (Fin d)) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (startCodesP (P := P) TL hτ Y fc).run z = (Record.startSteps Cat K r (Y.run z)).map StartStep.code := by
  simp only [startCodesP, optGetDP_run, EvenProg.optMapProgram_run, Program.comp_run, projectSecond_run, projectFirst_run]
  rw [startWalkNS_record Cat K r (fSr fc) Y z (by simp [hfc, Record.fullCtx])]
  unfold Record.startSteps
  cases Record.startWalkN Cat K r (Y.run z) <;> rfl

/-- **The tuples of the chain from the start to the letter of the leaf of its own of a word node**, as a program on
its leaf, its tokens and the full context. -/
def extraCodesP {I : Type} {eI : BitEncoding I} (o : Program I ℕ eI NB) (ts : Program I (List CToken) eI TB)
    (fc : Program I (FC G VG) eI (fcB G VG)) : Program I (List SSC) eI (listBitEncoding SSCB) :=
  let t : Program I CToken eI ctokenBits := getDP (natProgram 0) ts noTokV
  let lens : Program I (List ℕ) eI (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp (fCc fc))
  let s1 : Program I ℕ eI NB :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  let w : Program I (Option ((ℕ × ℕ) × List SSC)) eI (optionBitEncoding WCB) :=
    ifProgram (isNatProgram ((projectFirst _ _).comp t) 2) (bankWalkS (fSr fc) o (getDP s1 lens 0))
      (EvenProg.optCaseE (letterWalkS (P := P) (fSr fc) (o.fanout (natProgram 0))) (normStartS (inProgram (fSr fc)) (entProgram _))
        (constant _ _ none))
  optGetDP (EvenProg.optMapProgram w o ((projectSecond _ _).comp (projectFirst _ _)) ((0, 0), []) []) []

theorem extraCodesP_run {I : Type} {eI : BitEncoding I} (o : Program I ℕ eI NB) (ts : Program I (List CToken) eI TB)
    (fc : Program I (FC G VG) eI (fcB G VG)) (z : I) (r : Record) (y : List (Fin d))
    (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (extraCodesP (P := P) TL hτ o ts fc).run z = extraCodesT Cat K r (o.run z) (ts.run z) := by
  have hsx : (fSr fc).run z = Record.srCtx Cat K r := by simp [hfc, Record.fullCtx]
  simp only [extraCodesP, optGetDP_run, EvenProg.optMapProgram_run, Program.comp_run, projectSecond_run, projectFirst_run,
    ifProgram_run, isNatProgram_run, getDP_run, natProgram_run]
  unfold extraCodesT extraWalkT
  rw [List.headD_eq_getD]
  by_cases h2 : ((ts.run z).getD 0 noTokV).1 = 2
  · simp only [h2, decide_true, ite_true]
    rw [bankWalkS_record Cat K r (fSr fc) o _ z hsx]
    simp only [getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, hfc, Record.fullCtx, Record.cctx,
      cctxOf, natProgram_run]
    cases Record.bankWalk Cat K r (o.run z) _ <;> rfl
  · simp only [h2, decide_false, ite_false, Bool.false_eq_true]
    rw [EvenProg.optCaseE_run, letterWalkS_record Cat K r (fSr fc) _ z hsx]
    simp only [Program.fanout_run, natProgram_run]
    cases hl : Record.letterWalk Cat K r (o.run z, 0) with
    | none => rfl
    | some w =>
        simp only [Option.map_some, Option.bind_some]
        rw [normStartS_record Cat K r (inProgram (fSr fc)) (entProgram _) (chainCode w, z) (by exact hsx) w rfl]
        cases Record.normStart Cat K r w <;> rfl

/-- Disjunction of two Booleans, as a program. -/
def orBoolV {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) : Program I Bool eI BB := ifProgram x (constant _ _ true) y

@[simp] theorem orBoolV_run {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) (i : I) :
    (orBoolV x y).run i = (x.run i || y.run i) := by
  unfold orBoolV; rw [ifProgram_run]; cases x.run i <;> simp [constant_run]

/-- The correction of a node, as a program on the node and the full context. -/
def refOfP {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG)) :
    Program I VG eI (valB VG) :=
  (refAtP TL hτ letterP letter_run).comp ((X.fanout (fRef fc)).fanout ((fRv fc).fanout ((fSvc fc).fanout (fCc fc))))

theorem refOfP_run {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG))
    (z : I) (r : Record) (y : List (Fin d)) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (refOfP TL hτ letterP letter_run X fc).run z =
      refAtC' TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (X.run z) := by
  simp only [refOfP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hfc, Record.fullCtx,
    refAtP_run Cat K TL hτ code letterP letter_run]

/-- **The value of a decoration node**, as a program on the address and the full context. -/
def decoValP {I : Type} {eI : BitEncoding I} (h : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG)) :
    Program I VG eI (valB VG) :=
  let tws : Program I WordProgram eI (listBitEncoding wordNodeBits) := (projectFirst _ _).comp (fCc fc)
  let cd : Program I (ℕ × ℕ × ℕ) eI CompileProg.CodeB := wordNodeCodeProgram.comp (getDP h tws .empty)
  let Y : Program I ℕ eI NB := (projectFirst _ _).comp ((projectSecond _ _).comp cd)
  let cY : Program I (ℕ × ℕ × ℕ) eI CompileProg.CodeB := wordNodeCodeProgram.comp (getDP Y tws .empty)
  let inv : Program VG VG (valB VG) (valB VG) := ofFiniteDomain _ _ fun x => x⁻¹
  let mul (a b : Program I VG eI (valB VG)) : Program I VG eI (valB VG) := (mulFinP (V := VG)).comp (a.fanout b)
  ifProgram (isNatProgram ((projectFirst _ _).comp cd) 3)
    (mul (mul (refOfP TL hτ letterP letter_run h fc)
      (slotEndP TL hτ letterP letter_run Y h (natProgram 0) (fRv fc) (fSvc fc) (fCc fc)))
      (ifProgram (orBoolV (isNatProgram ((projectFirst _ _).comp cY) 1) (isNatProgram ((projectFirst _ _).comp cY) 2))
        (startValP TL hτ letterP letter_run (startCodesP (P := P) TL hτ Y fc) fc)
        (inv.comp (refOfP TL hτ letterP letter_run Y fc))))
    (constant _ _ 1)

theorem decoValP_run {I : Type} {eI : BitEncoding I} (h : Program I ℕ eI NB) (fc : Program I (FC G VG) eI (fcB G VG))
    (z : I) (r : Record) (y : List (Fin d)) (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (decoValP TL hτ letterP letter_run h fc).run z =
      decoValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (fun Y => (Record.startSteps Cat K r Y).map StartStep.code)
        (h.run z) := by
  have hs : (fSvc fc).run z = Record.valCtx Cat K TL hτ code r y := by simp [hfc, Record.fullCtx]
  simp only [decoValP, ifProgram_run, isNatProgram_run, orBoolV_run, Program.comp_run, Program.fanout_run, mulFinP_run,
    ofFiniteDomain_run, constant_run, refOfP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc,
    slotEndP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ _ z r y hs,
    startValP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc,
    startCodesP_run Cat K TL hτ code _ fc z r y hfc, wordNodeCodeProgram_run, getDP_run, projectFirst_run,
    projectSecond_run, natProgram_run, decoValC]
  simp only [hfc, Record.fullCtx, Record.cctx, cctxOf]
  split_ifs <;> simp_all

/-- **The member of a word node**, as a program on its leaf, its tokens and the full context. -/
def memberValP {I : Type} {eI : BitEncoding I} (o : Program I ℕ eI NB) (ts : Program I (List CToken) eI TB)
    (fc : Program I (FC G VG) eI (fcB G VG)) : Program I VG eI (valB VG) :=
  let tws : Program I WordProgram eI (listBitEncoding wordNodeBits) := (projectFirst _ _).comp (fCc fc)
  let t : Program I CToken eI ctokenBits := getDP (natProgram 0) ts noTokV
  let tag : Program I ℕ eI NB := (projectFirst _ _).comp t
  let q : Program I (ℕ × Bool) eI PB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let q1 : Program I ℕ eI NB := (projectFirst _ _).comp q
  let cq : Program I ℕ eI NB := (projectFirst _ _).comp (wordNodeCodeProgram.comp (getDP q1 tws .empty))
  let Bc : Program I OB eI OBB := o.fanout ((natProgram 0).fanout ((natProgram 0).fanout ((projectSecond _ _).comp q)))
  let inv : Program VG VG (valB VG) (valB VG) := ofFiniteDomain _ _ fun x => x⁻¹
  let rootPart : Program I VG eI (valB VG) :=
    EvenProg.optCaseE (rootPieceIdxP (P := P) q1 Bc (fCc fc))
      (prefixValP TL hτ letterP letter_run (inProgram q1) (projectFirst _ _) (inProgram (fRv fc)) (inProgram (fSvc fc)) (inProgram (fCc fc)))
      (constant _ _ 1)
  ifProgram (orBoolV (isNatProgram tag 4) (isNatProgram tag 5))
    (ifProgram (orBoolV (isNatProgram cq 1) (isNatProgram cq 2)) (startValP TL hτ letterP letter_run (extraCodesP (P := P) TL hτ o ts fc) fc)
      ((mulFinP (V := VG)).comp (rootPart.fanout (inv.comp (refOfP TL hτ letterP letter_run q1 fc)))))
    (startValP TL hτ letterP letter_run (extraCodesP (P := P) TL hτ o ts fc) fc)

theorem memberValP_run {I : Type} {eI : BitEncoding I} (o : Program I ℕ eI NB) (ts : Program I (List CToken) eI TB)
    (fc : Program I (FC G VG) eI (fcB G VG)) (z : I) (r : Record) (y : List (Fin d))
    (hfc : fc.run z = Record.fullCtx Cat K TL hτ code r y) :
    (memberValP TL hτ letterP letter_run o ts fc).run z =
      memberValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (extraCodesT Cat K r (o.run z) (ts.run z))
        (o.run z) (ts.run z) := by
  have hs : (fSvc fc).run z = Record.valCtx Cat K TL hτ code r y := by simp [hfc, Record.fullCtx]
  have hcc : (fc.run z).1.2.2 = Record.cctx Cat K r := by simp [hfc, Record.fullCtx]
  have hrv : (fc.run z).2.2.1 = ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1) := by
    simp [hfc, Record.fullCtx]
  simp only [memberValP, ifProgram_run, isNatProgram_run, orBoolV_run, Program.comp_run, Program.fanout_run, mulFinP_run,
    ofFiniteDomain_run, constant_run, refOfP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc,
    startValP_run Cat K TL hτ code letterP letter_run _ fc z r y hfc,
    extraCodesP_run Cat K TL hτ code _ _ fc z r y hfc, wordNodeCodeProgram_run, getDP_run, projectFirst_run,
    projectSecond_run, natProgram_run, EvenProg.optCaseE_run, rootPieceIdxP_run, memberValC]
  simp only [prefixValP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ _ r y, inProgram_run, hs, hcc, hrv,
    projectFirst_run, Program.comp_run, projectSecond_run, getDP_run, natProgram_run]
  rw [List.headD_eq_getD]
  generalize (ts.run z).getD 0 noTokV = t
  obtain ⟨tg, a, q, qt⟩ := t
  by_cases h4 : tg = 4 <;> by_cases h5 : tg = 5 <;> split_ifs
  all_goals (try simp_all)
  all_goals (cases rootPieceIdxC (P := P) (Record.cctx Cat K r) q.1 (o.run z, 0, 0, q.2) <;> rfl)

end AsmP

end SymPlGH.Paper.Section14Record
