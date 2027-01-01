module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRefC

/-!
# The corrections and the ends of the ribbons as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The tuples of the pieces of a ribbon (`pcsProgV`), the place of the first entry of a list passing a test (`findIdxP`),
the places of a slot and of an occurrence in a ribbon (`slotPieceIdxP`, `rootPieceIdxP`), the values to the ends and
prefixes of the pieces (`endValP`, `prefixValP`), the value `e_{X,i}` (`slotEndP`), the parent through a slot without
decoration (`plainParentP`), the correction of a node from a table (`refAtP`), one pass of the corrections
(`refLayerP`) and the table of the corrections (`refTableP`) are programs with their `_run` lemmas.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run takeP
  takeP_run idxsProgram idxsProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run)

/-- **The place of the first entry of a list passing a test**, as a program. -/
def findIdxP {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A} (l : Program I (List A) eI (listBitEncoding eA))
    (t : Program (A × I) Bool (prodBitEncoding eA eI) BB) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let z : Program ((ℕ × A) × I) (ℕ × A) _ (prodBitEncoding NB eA) := entProgram _
  headOptP (flatMapWithProgram (enumProgram l)
    (ifProgram (t.comp (((projectSecond _ _).comp z).fanout (projectSecond _ _))) (singleProgram ((projectFirst _ _).comp z))
      (constant _ _ [])))

theorem findIdxP_run {I A : Type} {eI : BitEncoding I} {eA : BitEncoding A}
    (l : Program I (List A) eI (listBitEncoding eA)) (t : Program (A × I) Bool (prodBitEncoding eA eI) BB) (i : I) :
    (findIdxP l t).run i = (l.run i).findIdx? fun a => t.run (a, i) := by
  have h := findIdx?_mapIdx (fun a => t.run (a, i)) (l.run i) 0
  simp only [Nat.add_zero, Option.map_id'] at h
  rw [← h]
  simp only [findIdxP, headOptP_run, flatMapWithProgram_run, enumProgram_run, ifProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, entProgram_run, singleProgram_run, constant_run]
  rw [← List.head?_map]
  congr 1
  induction (l.run i).mapIdx (fun k a => (k, a)) with
  | nil => rfl
  | cons z rest ih => by_cases hz : t.run (z.2, i) <;> simp [hz, ih, List.filter_cons]

section RefP

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The tuples of the pieces of the ribbon of a node**, as a program on the node and the context of the chains. -/
def pcsProgV {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB) :
    Program I (List PC) eI (listBitEncoding PCB) :=
  optGetDP (EvenProg.optMapProgram ((chainOfFP P.R.signature).comp (X.fanout cc)) X
    ((projectFirst _ _).comp (projectFirst _ _)) ([], []) []) []

theorem pcsProgV_run {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB) (i : I) :
    (pcsProgV (P := P) X cc).run i = pcsC (P := P) (cc.run i) (X.run i) := by
  simp only [pcsProgV, optGetDP_run, EvenProg.optMapProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, pcsC]

/-- **The place of the slot `c` of the parent `i` in the ribbon of `X`**, as a program. -/
def slotPieceIdxP {I : Type} {eI : BitEncoding I} (X i c : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB) :
    Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let pc : Program (PC × I) PC _ PCB := entProgram _
  findIdxP (pcsProgV (P := P) X cc)
    (ifProgram ((projectFirst _ _).comp ((projectFirst _ _).comp pc))
      (ifProgram (eqNatV ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp pc))))
          (inProgram i))
        (eqNatV ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp pc))))
          (inProgram c)) (constant _ _ false))
      (constant _ _ false))

theorem slotPieceIdxP_run {I : Type} {eI : BitEncoding I} (X i c : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB)
    (z : I) : (slotPieceIdxP (P := P) X i c cc).run z = slotPieceIdxC (P := P) (cc.run z) (X.run z) (i.run z) (c.run z) := by
  simp only [slotPieceIdxP, findIdxP_run, pcsProgV_run, slotPieceIdxC]
  congr 1
  funext pc
  simp only [ifProgram_run, eqNatV_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, constant_run]
  cases pc.1.1 <;> by_cases h : pc.1.2.2.1 = i.run z <;> by_cases h2 : pc.1.2.2.2 = c.run z <;> simp [h, h2]

/-- **The place of the occurrence tuple `Bc` in the ribbon of `X`**, as a program. -/
def rootPieceIdxP {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (Bc : Program I OB eI OBB)
    (cc : Program I CCtx eI CCtxB) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let pc : Program (PC × I) PC _ PCB := entProgram _
  let B : Program (PC × I) OB _ OBB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp pc))
  let b : Program (PC × I) OB _ OBB := inProgram Bc
  let f1 (p : Program (PC × I) OB _ OBB) : Program (PC × I) ℕ _ NB := (projectFirst _ _).comp p
  let f2 (p : Program (PC × I) OB _ OBB) : Program (PC × I) ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp p)
  let f3 (p : Program (PC × I) OB _ OBB) : Program (PC × I) ℕ _ NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp p))
  let f4 (p : Program (PC × I) OB _ OBB) : Program (PC × I) Bool _ BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp p))
  let andB (x y : Program (PC × I) Bool _ BB) : Program (PC × I) Bool _ BB :=
    (ofFiniteDomain (prodBitEncoding BB BB) BB fun w => w.1 && w.2).comp (x.fanout y)
  let beqB (x y : Program (PC × I) Bool _ BB) : Program (PC × I) Bool _ BB :=
    (ofFiniteDomain (prodBitEncoding BB BB) BB fun w => w.1 == w.2).comp (x.fanout y)
  findIdxP (pcsProgV (P := P) X cc)
    (andB (andB (andB (andB ((ofFiniteDomain BB BB not).comp ((projectFirst _ _).comp ((projectFirst _ _).comp pc)))
      (eqNatV (f1 B) (f1 b))) (eqNatV (f2 B) (f2 b))) (eqNatV (f3 B) (f3 b))) (beqB (f4 B) (f4 b)))

theorem rootPieceIdxP_run {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (Bc : Program I OB eI OBB)
    (cc : Program I CCtx eI CCtxB) (z : I) :
    (rootPieceIdxP (P := P) X Bc cc).run z = rootPieceIdxC (P := P) (cc.run z) (X.run z) (Bc.run z) := by
  simp only [rootPieceIdxP, findIdxP_run, pcsProgV_run, rootPieceIdxC, Program.comp_run, Program.fanout_run,
    ofFiniteDomain_run, eqNatV_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]
  rfl

local notation "VI" => prodBitEncoding (prodBitEncoding NB (listBitEncoding (valB VG))) (rcB G VG)

/-- The scan at a node, as a program on the node, the table and the contexts. -/
def scanAtP {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (rv : Program I (List VG) eI (listBitEncoding (valB VG)))
    (svc : Program I (SVC G VG) eI (svcB G VG)) (cc : Program I CCtx eI CCtxB) :
    Program I (List (VG × VG)) eI (listBitEncoding (prodBitEncoding (valB VG) (valB VG))) :=
  (scanP TL hτ letterP letter_run).comp ((X.fanout rv).fanout (svc.fanout cc))

/-- **The value from the first end of a ribbon to the first end of its piece `k`**, as a program. -/
def prefixValP {I : Type} {eI : BitEncoding I} (X k : Program I ℕ eI NB) (rv : Program I (List VG) eI (listBitEncoding (valB VG)))
    (svc : Program I (SVC G VG) eI (svcB G VG)) (cc : Program I CCtx eI CCtxB) : Program I VG eI (valB VG) :=
  (projectFirst _ _).comp (getDP k (scanAtP TL hτ letterP letter_run X rv svc cc) (1, 1))

/-- **The value from the first end of a ribbon to the end of its piece `k` where the parent arrives**, as a program. -/
def endValP {I : Type} {eI : BitEncoding I} (X k : Program I ℕ eI NB) (rv : Program I (List VG) eI (listBitEncoding (valB VG)))
    (svc : Program I (SVC G VG) eI (svcB G VG)) (cc : Program I CCtx eI CCtxB) : Program I VG eI (valB VG) :=
  let v := getDP k (scanAtP TL hτ letterP letter_run X rv svc cc) (1, 1)
  ifProgram ((projectSecond _ _).comp (getDP k (pcsProgV (P := P) X cc) ((false, ob0, (0, 0)), false)))
    ((projectSecond _ _).comp v) ((projectFirst _ _).comp v)

theorem prefixValP_run {I : Type} {eI : BitEncoding I} (X k : Program I ℕ eI NB)
    (rv : Program I (List VG) eI (listBitEncoding (valB VG))) (svc : Program I (SVC G VG) eI (svcB G VG))
    (cc : Program I CCtx eI CCtxB) (z : I) (r : Record) (y : List (Fin d))
    (hs : svc.run z = Record.valCtx Cat K TL hτ code r y) :
    (prefixValP TL hτ letterP letter_run X k rv svc cc).run z =
      prefixValC TL hτ (Record.valCtx Cat K TL hτ code r y) (cc.run z) (rv.run z) (X.run z) (k.run z) := by
  simp only [prefixValP, scanAtP, Program.comp_run, Program.fanout_run, getDP_run, projectFirst_run, hs,
    scanP_run Cat K TL hτ code letterP letter_run, prefixValC]

theorem endValP_run {I : Type} {eI : BitEncoding I} (X k : Program I ℕ eI NB)
    (rv : Program I (List VG) eI (listBitEncoding (valB VG))) (svc : Program I (SVC G VG) eI (svcB G VG))
    (cc : Program I CCtx eI CCtxB) (z : I) (r : Record) (y : List (Fin d))
    (hs : svc.run z = Record.valCtx Cat K TL hτ code r y) :
    (endValP TL hτ letterP letter_run X k rv svc cc).run z =
      endValC TL hτ (Record.valCtx Cat K TL hτ code r y) (cc.run z) (rv.run z) (X.run z) (k.run z) := by
  simp only [endValP, scanAtP, ifProgram_run, Program.comp_run, Program.fanout_run, getDP_run, projectFirst_run,
    projectSecond_run, hs, scanP_run Cat K TL hτ code letterP letter_run, pcsProgV_run, endValC]

/-- **The value `e_{X,i}`**, as a program. -/
def slotEndP {I : Type} {eI : BitEncoding I} (X i c : Program I ℕ eI NB) (rv : Program I (List VG) eI (listBitEncoding (valB VG)))
    (svc : Program I (SVC G VG) eI (svcB G VG)) (cc : Program I CCtx eI CCtxB) : Program I VG eI (valB VG) :=
  EvenProg.optCaseE (slotPieceIdxP (P := P) X i c cc)
    (endValP TL hτ letterP letter_run (inProgram X) (projectFirst _ _) (inProgram rv) (inProgram svc) (inProgram cc)) (constant _ _ 1)

theorem slotEndP_run {I : Type} {eI : BitEncoding I} (X i c : Program I ℕ eI NB)
    (rv : Program I (List VG) eI (listBitEncoding (valB VG))) (svc : Program I (SVC G VG) eI (svcB G VG))
    (cc : Program I CCtx eI CCtxB) (z : I) (r : Record) (y : List (Fin d))
    (hs : svc.run z = Record.valCtx Cat K TL hτ code r y) :
    (slotEndP TL hτ letterP letter_run X i c rv svc cc).run z =
      slotEndC TL hτ (Record.valCtx Cat K TL hτ code r y) (cc.run z) (rv.run z) (X.run z) (i.run z) (c.run z) := by
  unfold slotEndP slotEndC
  rw [EvenProg.optCaseE_run, slotPieceIdxP_run]
  cases slotPieceIdxC (P := P) (cc.run z) (X.run z) (i.run z) (c.run z) with
  | none => rfl
  | some k =>
      simp only []
      rw [endValP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ _ r y (by simp [inProgram_run, hs])]
      rfl

/-- **Whether a node of the word program of the context is a decoration node**, as a program. -/
def isDecoP {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI (listBitEncoding wordNodeBits))
    (i : Program I ℕ eI NB) : Program I Bool eI BB :=
  let cd : Program I (ℕ × ℕ × ℕ) eI CompileProg.CodeB := wordNodeCodeProgram.comp (getDP i ws .empty)
  (ofFiniteDomain (prodBitEncoding BB BB) BB fun w => w.1 && w.2).comp
    ((isNatProgram ((projectFirst _ _).comp cd) 3).fanout (eqNatV ((projectSecond _ _).comp ((projectSecond _ _).comp cd)) i))

theorem isDecoP_run {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI (listBitEncoding wordNodeBits))
    (i : Program I ℕ eI NB) (z : I) : (isDecoP ws i).run z = isDecoC (ws.run z) (i.run z) := by
  simp only [isDecoP, isDecoC, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, isNatProgram_run, eqNatV_run,
    projectFirst_run, projectSecond_run, wordNodeCodeProgram_run, getDP_run]

/-- **The parent through a slot without decoration**, as a program. -/
def plainParentP {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB) :
    Program I (Option (ℕ × ℕ)) eI (optionBitEncoding (prodBitEncoding NB NB)) :=
  let ic : Program ((ℕ × ℕ) × I) (ℕ × ℕ) _ (prodBitEncoding NB NB) := entProgram _
  let i : Program ((ℕ × ℕ) × I) ℕ _ NB := (projectFirst _ _).comp ic
  let t : Program ((ℕ × ℕ) × I) Bool _ BB :=
    (ofFiniteDomain (prodBitEncoding BB BB) BB fun w => !w.1 && w.2).comp
      ((isDecoP ((projectFirst _ _).comp (inProgram cc)) i).fanout
        ((optionIsSome _).comp ((chainOfFP P.R.signature).comp (i.fanout (inProgram cc)))))
  headOptP (flatMapWithProgram (flatSlotsP.comp (X.fanout cc)) (ifProgram t (singleProgram ic) (constant _ _ [])))

theorem plainParentP_run {I : Type} {eI : BitEncoding I} (X : Program I ℕ eI NB) (cc : Program I CCtx eI CCtxB) (z : I) :
    (plainParentP (P := P) X cc).run z = plainParentC (P := P) (cc.run z) (X.run z) := by
  simp only [plainParentP, headOptP_run, flatMapWithProgram_run, ifProgram_run, singleProgram_run, constant_run, entProgram_run,
    Program.comp_run, Program.fanout_run, plainParentC]
  rw [flatMap_single_eq_filter, List.head?_filter]
  congr 1

/-- The encoding of the context of the corrections: the table of the ribbons and the contexts of the values. -/
abbrev refCB (G V : Type) [Fintype G] [Fintype V] : BitEncoding (List V × (SVC G V × CCtx)) :=
  prodBitEncoding (listBitEncoding (valB V)) (rcB G V)

/-- **The correction of a node**, as a program on the node, the table of the corrections and the context. -/
def refAtP : Program ((ℕ × List VG) × (List VG × (SVC G VG × CCtx))) VG
    (prodBitEncoding (prodBitEncoding NB (listBitEncoding (valB VG))) (refCB G VG)) (valB VG) :=
  let X : Program _ ℕ _ NB := (projectFirst _ _).comp (projectFirst _ _)
  let tab : Program _ (List VG) _ _ := (projectSecond _ _).comp (projectFirst _ _)
  let rv : Program _ (List VG) _ _ := (projectFirst _ _).comp (projectSecond _ _)
  let svc : Program _ (SVC G VG) _ (svcB G VG) := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let cc : Program _ CCtx _ CCtxB := (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let ic : Program ((ℕ × ℕ) × _) (ℕ × ℕ) _ (prodBitEncoding NB NB) := entProgram _
  EvenProg.optCaseE (plainParentP (P := P) X cc)
    ((ofFiniteDomain (prodBitEncoding (valB VG) (valB VG)) (valB VG) fun w => w.1 * w.2).comp
      ((getDP ((projectFirst _ _).comp ic) (inProgram tab) 1).fanout
        (slotEndP TL hτ letterP letter_run (inProgram X) ((projectFirst _ _).comp ic) ((projectSecond _ _).comp ic) (inProgram rv)
          (inProgram svc) (inProgram cc))))
    (constant _ _ 1)

theorem refAtP_run (r : Record) (y : List (Fin d)) (cc : CCtx) (rv tab : List VG) (X : ℕ) :
    (refAtP TL hτ letterP letter_run).run ((X, tab), (rv, (Record.valCtx Cat K TL hτ code r y, cc))) =
      refAtC' TL hτ (Record.valCtx Cat K TL hτ code r y) cc rv tab X := by
  unfold refAtP refAtC'
  rw [EvenProg.optCaseE_run, plainParentP_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run]
  cases plainParentC (P := P) cc X with
  | none => rfl
  | some ic =>
      obtain ⟨i, c⟩ := ic
      simp only [Program.comp_run, Program.fanout_run, ofFiniteDomain_run, getDP_run, inProgram_run, projectFirst_run,
        entProgram_run]
      rw [slotEndP_run Cat K TL hτ code letterP letter_run _ _ _ _ _ _ _ r y (by simp [inProgram_run])]
      rfl

/-- **One pass of the corrections**, as a program on the table and the context. -/
def refLayerP : Program (List VG × (List VG × (SVC G VG × CCtx))) (List VG)
    (prodBitEncoding (listBitEncoding (valB VG)) (refCB G VG)) (listBitEncoding (valB VG)) :=
  let tab : Program _ (List VG) _ _ := projectFirst _ _
  let cx : Program _ (List VG × (SVC G VG × CCtx)) _ (refCB G VG) := projectSecond _ _
  let cc : Program _ CCtx _ CCtxB := (projectSecond _ _).comp ((projectSecond _ _).comp cx)
  let ws : Program _ WordProgram _ (listBitEncoding wordNodeBits) := (projectFirst _ _).comp cc
  let n0 : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cc))
  mapWithProgram ((idxsProgram wordNodeBits).comp (takeP n0 ws))
    ((refAtP TL hτ letterP letter_run).comp (((entProgram _).fanout (inProgram tab)).fanout (inProgram cx)))

theorem refLayerP_size (s : List VG) (x : List VG × (SVC G VG × CCtx)) :
    (listBitEncoding (valB VG)).size ((refLayerP TL hτ letterP letter_run).run (s, x)) ≤
      (listBitEncoding (valB VG)).size s + (2 * (valC VG + 1)) * (refCB G VG).size x + 2 := by
  have hb := listBitEncoding_size_le (valB VG) ((refLayerP TL hτ letterP letter_run).run (s, x)) (valC VG)
    (fun v _ => finTypeBits_size_le _ v)
  have hl : ((refLayerP TL hτ letterP letter_run).run (s, x)).length ≤ x.2.2.1.length := by
    simp only [refLayerP, mapWithProgram_run, Program.comp_run, Program.fanout_run, idxsProgram_run, takeP_run, projectFirst_run,
      projectSecond_run, List.length_map, List.length_range, List.length_take]
    omega
  have hw := length_le_listBitEncodingSize wordNodeBits x.2.2.1
  obtain ⟨rv, svc, ws, rest⟩ := x
  have hx : (refCB G VG).size (rv, svc, ws, rest) = 2 * (listBitEncoding (valB VG)).size rv + 1 +
      (2 * (svcB G VG).size svc + 1 + (2 * (listBitEncoding wordNodeBits).size ws + 1 +
        (prodBitEncoding (listBitEncoding NB) (prodBitEncoding NB TB)).size rest)) := by
    simp only [refCB, rcB, CCtxB, programBits, prodBitEncoding_size]
  simp only at hl hw
  rw [hx]
  nlinarith

/-- **The table of the corrections at fuel `n0`**, as a program on the table of the ribbons and the contexts. -/
def refTableP : Program (List VG × (SVC G VG × CCtx)) (List VG) (refCB G VG) (listBitEncoding (valB VG)) :=
  let cc : Program _ CCtx _ CCtxB := (projectSecond _ _).comp (projectSecond _ _)
  let ws : Program _ WordProgram _ (listBitEncoding wordNodeBits) := (projectFirst _ _).comp cc
  let n0 : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cc))
  let idxs : Program _ (List ℕ) _ (listBitEncoding NB) := (idxsProgram wordNodeBits).comp (takeP n0 ws)
  (linFold (listBitEncoding (valB VG)) (refCB G VG) (refLayerP TL hτ letterP letter_run) _ _
    (refLayerP_size TL hτ letterP letter_run)).comp
    ((mapWithProgram idxs (constant _ _ 1)).fanout (mapWithProgram idxs (inProgram (Program.identity _))))

theorem refTableP_run (r : Record) (y : List (Fin d)) :
    (refTableP TL hτ letterP letter_run).run
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1),
          (Record.valCtx Cat K TL hτ code r y, Record.cctx Cat K r)) =
      refTable Cat K TL hτ code r y (Cat.n0 r.program) := by
  have hm : min (Record.cctx Cat K r).2.2.1 (Record.cctx Cat K r).1.length = Cat.n0 r.program :=
    Nat.min_eq_left (n0_le_tws Cat K r)
  have hlen : (List.take (Record.cctx Cat K r).2.2.1 (Record.cctx Cat K r).1).length = Cat.n0 r.program := by
    rw [List.length_take]; exact hm
  have hL : (fun s => (refLayerP TL hτ letterP letter_run).run (s,
      (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1),
        (Record.valCtx Cat K TL hτ code r y, Record.cctx Cat K r)))) = refLayer Cat K TL hτ code r y := by
    funext s
    simp only [refLayerP, mapWithProgram_run, Program.comp_run, Program.fanout_run, idxsProgram_run, takeP_run, projectFirst_run,
      projectSecond_run, entProgram_run, inProgram_run, refAtP_run Cat K TL hτ code letterP letter_run, refLayer]
    rw [hlen]
    apply List.map_congr_left
    intro X _
    exact refAtC'_eq Cat K TL hτ code r y s X
  simp only [refTableP, Program.comp_run, Program.fanout_run, linFold_run, mapWithProgram_run, constant_run, inProgram_run,
    Program.identity_run, idxsProgram_run, takeP_run, projectFirst_run, projectSecond_run]
  rw [foldl_map_constV, hL, hlen, List.length_range]
  rfl

end RefP

end SymPlGH.Paper.Section14Record
