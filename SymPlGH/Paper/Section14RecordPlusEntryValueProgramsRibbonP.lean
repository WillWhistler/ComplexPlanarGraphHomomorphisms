module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRibbonC

/-!
# The values along the pieces of a ribbon as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

From the context of the values (`SVC`) and the context of the chains of the expansion with markers (`CCtx`), the values
at the ends of the pieces of the ribbon of `X`, the values of the ribbons of the parents read off a table, are a
program (`scanP`, `scanP_run`): the tuples of the pieces (`chainOfFP`), of their ends (`pieceEndsP`), the joint values
(`stepValP`) and one scan. At a record they are `Record.pieceVals`-like values (`scanC_eq`), and the value of the
ribbon is their last entry (`ribAtC_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram
  singleProgram_run consP consP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run zipP
  zipP_run)

section ScanC

variable {M : Type} [Group M]

/-- One step of the scan along the pieces, keeping the values at the ends so far. -/
def pvScanStep (s : M × List (M × M)) (e : Option M × M) : M × List (M × M) :=
  let a := (e.1.map (· * s.1)).getD s.1
  (e.2 * a, s.2 ++ [(a, e.2 * a)])

theorem foldl_pvScanStep : ∀ (l : List (Option M × M)) (acc : M) (out : List (M × M)),
    (l.foldl pvScanStep (acc, out)).2 = out ++ pvScan l acc
  | [], _, _ => by simp [pvScan]
  | (j, v) :: l, acc, out => by
      rw [List.foldl_cons, pvScanStep]
      simp only []
      rw [foldl_pvScanStep l, pvScan]
      simp

/-- The value of a piece from its tuple, the values of the ribbons of the parents read off a table. -/
def pvC (tab : List M) (pc : PC) : M :=
  if pc.1.1 then (if pc.2 then (tab.getD pc.1.2.2.1 1)⁻¹ else tab.getD pc.1.2.2.1 1) else 1

theorem pvC_code (tab : List M) (p : Piece) : pvC tab p.code = ribPV tab p := by
  obtain ⟨src, fl⟩ := p
  cases src <;> rfl

end ScanC

section ScanRecord

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- The tuples of the pieces of the ribbon of `X`, from the context of the chains. -/
def pcsC (cc : CCtx) (X : ℕ) : List PC := (((chainOfFP P.R.signature).run (X, cc)).map Prod.fst).getD []

/-- The tuples of the ends of the pieces. -/
def endsC (cc : CCtx) (X : ℕ) (pcs : List PC) : List (OB × OB) :=
  pcs.map fun pc => ((pieceEndsP P.R.signature).run ((X, pc), cc)).getD (ob0, ob0)

/-- **The values at the ends of the pieces of the ribbon of `X`**, from the contexts and the table of the ribbons. -/
def scanC (cx : SVC G VG) (cc : CCtx) (tab : List VG) (X : ℕ) : List (VG × VG) :=
  pvScan ((jointsK (stepC TL hτ cx X) none (endsC (P := P) cc X (pcsC (P := P) cc X))).zip
    ((pcsC (P := P) cc X).map (pvC tab))) 1

theorem pcsC_record (r : Record) (X : ℕ) :
    pcsC (P := P) (Record.cctx Cat K r) X = (Record.ribPieces Cat K r X).map Piece.code := by
  unfold pcsC Record.ribPieces
  rw [chainOfFP_record]
  cases Record.chainOfF Cat K r X <;> rfl

theorem endsC_record (r : Record) (X : ℕ) :
    endsC (P := P) (Record.cctx Cat K r) X ((Record.ribPieces Cat K r X).map Piece.code) =
      (Record.ribPieces Cat K r X).map fun p =>
        ((Record.pieceEndsD Cat K r X p).1.code, (Record.pieceEndsD Cat K r X p).2.code) := by
  unfold endsC
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, pieceEndsP_record, Record.pieceEndsD]
  cases Record.pieceEnds Cat K r X p <;> rfl

/-- **At a record, the scan gives the values at the ends of the pieces.** -/
theorem scanC_eq (r : Record) (y : List (Fin d)) (tab : List VG) (X : ℕ) :
    scanC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r) tab X =
      piecesVals (Record.stepVal Cat K TL hτ code r y) X (ribPV tab) (Record.pieceEndsD Cat K r X) 1 none
        (Record.ribPieces Cat K r X) := by
  unfold scanC
  rw [pcsC_record, endsC_record,
    piecesVals_eq_pvScan (Record.stepVal Cat K TL hτ code r y) X (ribPV tab) (Record.pieceEndsD Cat K r X)
      (stepC TL hτ (Record.valCtx Cat K TL hτ code r y) X) (fun B B' => stepC_eq Cat K TL hτ code r y X B B'),
    List.map_map]
  congr 2
  apply List.map_congr_left
  intro p _
  exact pvC_code tab p

/-- The value of the ribbon of `X` from the scan. -/
def ribAtC (cx : SVC G VG) (cc : CCtx) (tab : List VG) (X : ℕ) : VG :=
  (((scanC TL hτ cx cc tab X).getLast?).map Prod.snd).getD 1

theorem ribAtC_eq (r : Record) (y : List (Fin d)) (tab : List VG) (X : ℕ) :
    ribAtC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r) tab X =
      ribAt Cat K r (Record.stepVal Cat K TL hτ code r y) tab X := by
  unfold ribAtC ribAt piecesTotal
  rw [scanC_eq]

end ScanRecord

/-! ## The scan as a program -/

section ScanP

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- The encoding of the state of the scan. -/
abbrev pvScanB (V : Type) [Fintype V] : BitEncoding (V × List (V × V)) :=
  prodBitEncoding (valB V) (listBitEncoding (prodBitEncoding (valB V) (valB V)))

/-- The encoding of an entry of the scan. -/
abbrev seB (V : Type) [Fintype V] : BitEncoding (Option V × V) := prodBitEncoding (optionBitEncoding (valB V)) (valB V)

/-- **One step of the scan**, as a program. -/
def pvScanStepP {V : Type} [Group V] [Fintype V] :
    Program ((V × List (V × V)) × (Option V × V)) (V × List (V × V)) (prodBitEncoding (pvScanB V) (seB V)) (pvScanB V) :=
  let acc : Program _ V _ (valB V) := (projectFirst _ _).comp (projectFirst _ _)
  let out : Program _ (List (V × V)) _ _ := (projectSecond _ _).comp (projectFirst _ _)
  let j : Program _ (Option V) _ _ := (projectFirst _ _).comp (projectSecond _ _)
  let v : Program _ V _ (valB V) := (projectSecond _ _).comp (projectSecond _ _)
  let a : Program _ V _ (valB V) := (ofFiniteDomain (prodBitEncoding (optionBitEncoding (valB V)) (valB V)) (valB V)
    fun z => (z.1.map (· * z.2)).getD z.2).comp (j.fanout acc)
  let va : Program _ V _ (valB V) := (ofFiniteDomain (prodBitEncoding (valB V) (valB V)) (valB V)
    fun z => z.1 * z.2).comp (v.fanout a)
  va.fanout (appP out (singleProgram (a.fanout va)))

theorem pvScanStepP_run {V : Type} [Group V] [Fintype V] (s : V × List (V × V)) (e : Option V × V) :
    (pvScanStepP (V := V)).run (s, e) = pvScanStep s e := by
  simp [pvScanStepP, pvScanStep]

theorem pvScanStepP_size {V : Type} [Group V] [Fintype V] (s : V × List (V × V)) (e : Option V × V) :
    (pvScanB V).size ((pvScanStepP (V := V)).run (s, e)) ≤
      (pvScanB V).size s + 0 * (seB V).size e + (8 * finBitEncodingUniformBound (Fintype.card V) + 8) := by
  rw [pvScanStepP_run]
  obtain ⟨acc, out⟩ := s
  obtain ⟨j, v⟩ := e
  have h1 := finTypeBits_size_le V acc
  have h2 := finTypeBits_size_le V (v * (j.map (· * acc)).getD acc)
  have h3 := finTypeBits_size_le V ((j.map (· * acc)).getD acc)
  have h4 := lsize_snoc (prodBitEncoding (valB V) (valB V)) out
    ((j.map (· * acc)).getD acc, v * (j.map (· * acc)).getD acc)
  simp only [pvScanStep, pvScanB, valB, prodBitEncoding_size] at h4 ⊢
  omega

/-- The value of an optional value with a default, as a program. -/
def optGetDP {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A} (o : Program I (Option A) eI (optionBitEncoding eA))
    (dflt : A) : Program I A eI eA :=
  EvenProg.optCaseE o (projectFirst _ _) (constant _ _ dflt)

@[simp] theorem optGetDP_run {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}
    (o : Program I (Option A) eI (optionBitEncoding eA)) (dflt : A) (i : I) : (optGetDP o dflt).run i = (o.run i).getD dflt := by
  unfold optGetDP
  rw [EvenProg.optCaseE_run]
  cases o.run i <;> rfl

local notation "RI" => prodBitEncoding (prodBitEncoding NB (listBitEncoding (valB VG))) (prodBitEncoding (svcB G VG) CCtxB)
local notation "RIn" => (ℕ × List VG) × (SVC G VG × CCtx)

/-- **The values at the ends of the pieces of the ribbon of `X`**, as a program on the node, the table of the ribbons
and the contexts. -/
def scanP : Program RIn (List (VG × VG)) RI (listBitEncoding (prodBitEncoding (valB VG) (valB VG))) :=
  let X : Program RIn ℕ RI NB := (projectFirst _ _).comp (projectFirst _ _)
  let tab : Program RIn (List VG) RI _ := (projectSecond _ _).comp (projectFirst _ _)
  let svc : Program RIn (SVC G VG) RI (svcB G VG) := (projectFirst _ _).comp (projectSecond _ _)
  let cc : Program RIn CCtx RI CCtxB := (projectSecond _ _).comp (projectSecond _ _)
  let pcs : Program RIn (List PC) RI (listBitEncoding PCB) :=
    optGetDP (EvenProg.optMapProgram ((chainOfFP P.R.signature).comp (X.fanout cc)) X
      ((projectFirst _ _).comp (projectFirst _ _)) ([], []) []) []
  let ends : Program RIn (List (OB × OB)) RI (listBitEncoding OB2B) :=
    mapWithProgram pcs (optGetDP ((pieceEndsP P.R.signature).comp (((inProgram X).fanout (entProgram _)).fanout (inProgram cc))) (ob0, ob0))
  let prevs : Program RIn (List (Option OB)) RI (listBitEncoding (optionBitEncoding OBB)) :=
    EvenProg.consP (constant _ _ none) (mapWithProgram ends ((optionSome _).comp ((projectSecond _ _).comp (entProgram _))))
  let zipped : Program RIn (List (Option OB × (OB × OB))) RI _ := zipP (ob0, ob0) prevs ends
  let E := prodBitEncoding (prodBitEncoding (optionBitEncoding OBB) OB2B) RI
  let z : Program (_ × RIn) (Option OB × (OB × OB)) E _ := entProgram _
  let rr : Program (_ × RIn) ((ℕ × OB) × SVC G VG) E (prodBitEncoding (prodBitEncoding NB OBB) (svcB G VG)) :=
    ((inProgram X).fanout ((projectFirst _ _).comp ((projectSecond _ _).comp z))).fanout (inProgram svc)
  let cl : Program (OB × ((ℕ × OB) × SVC G VG)) VG (prodBitEncoding OBB (prodBitEncoding (prodBitEncoding NB OBB)
      (svcB G VG))) (valB VG) :=
    (stepValP TL hτ letterP letter_run).comp
      ((((projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))).fanout ((projectFirst _ _).fanout
        ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))))).fanout
        ((projectSecond _ _).comp (projectSecond _ _)))
  let joint : Program (_ × RIn) (Option VG) E (optionBitEncoding (valB VG)) :=
    EvenProg.optMapProgram ((projectFirst _ _).comp z) rr cl ob0 1
  let joints : Program RIn (List (Option VG)) RI _ := mapWithProgram zipped joint
  let F := prodBitEncoding PCB RI
  let pc : Program (PC × RIn) PC F PCB := entProgram _
  let isSlot : Program (PC × RIn) Bool F BB := (projectFirst _ _).comp ((projectFirst _ _).comp pc)
  let fl : Program (PC × RIn) Bool F BB := (projectSecond _ _).comp pc
  let i : Program (PC × RIn) ℕ F NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp pc)))
  let tv : Program (PC × RIn) VG F (valB VG) := getDP i (inProgram tab) 1
  let pv : Program (PC × RIn) VG F (valB VG) :=
    ifProgram isSlot (ifProgram fl ((ofFiniteDomain (valB VG) (valB VG) fun v => v⁻¹).comp tv) tv) (constant _ _ 1)
  let pvs : Program RIn (List VG) RI _ := mapWithProgram pcs pv
  let entries : Program RIn (List (Option VG × VG)) RI (listBitEncoding (seB VG)) := zipP 1 joints pvs
  (projectSecond _ _).comp ((linFold (pvScanB VG) (seB VG) pvScanStepP 0 _ pvScanStepP_size).comp
    ((constant _ (pvScanB VG) (1, [])).fanout entries))

theorem scanP_run (r : Record) (y : List (Fin d)) (cc : CCtx) (tab : List VG) (X : ℕ) :
    (scanP TL hτ letterP letter_run).run ((X, tab), (Record.valCtx Cat K TL hτ code r y, cc)) =
      scanC TL hτ (Record.valCtx Cat K TL hτ code r y) cc tab X := by
  simp only [scanP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    linFold_run, zipP_run, mapWithProgram_run, EvenProg.consP_run, EvenProg.optMapProgram_run, optGetDP_run, entProgram_run, inProgram_run,
    optionSome_run, getDP_run, ifProgram_run]
  rw [show (fun s (x : Option VG × VG) => (pvScanStepP (V := VG)).run (s, x)) = pvScanStep from
    funext fun s => funext fun x => pvScanStepP_run s x, foldl_pvScanStep, List.nil_append]
  unfold scanC pcsC endsC jointsK
  congr 1
  rw [List.zip_map_right]
  have hj : (fun z : Option OB × (OB × OB) => Option.map (fun a =>
      (stepValP TL hτ letterP letter_run).run ((X, a, z.2.1), Record.valCtx Cat K TL hτ code r y)) z.1) =
      fun z => Option.map (fun Bc => stepC TL hτ (Record.valCtx Cat K TL hτ code r y) X Bc z.2.1) z.1 := by
    funext z
    congr 1
    funext B
    unfold Record.valCtx stepC
    rw [stepValP_run TL hτ letterP letter_run]
  have hp : (fun a : PC => if a.1.1 = true then
      (if a.2 = true then (ofFiniteDomain (valB VG) (valB VG) fun v => v⁻¹).run (tab.getD a.1.2.2.1 1)
        else tab.getD a.1.2.2.1 1) else 1) = pvC tab := by
    funext a; unfold pvC; split_ifs <;> rfl
  rw [hj, hp]
  simp only [List.zip_map_right]

end ScanP

end SymPlGH.Paper.Section14Record
