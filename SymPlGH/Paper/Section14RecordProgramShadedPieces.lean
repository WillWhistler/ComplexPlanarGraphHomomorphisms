module

public import SymPlGH.Paper.Section14RecordProgramShadedPartsNorm
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The pieces of the strings of the shaded bigon by machines (proof of Lemma 14.23)

The pieces of a written string depend on the old program through its length only: the piece of the item `k` of the
reversed list is the node itself, or for an item read against its node the length of the program before the item
(`strPieces`, `pushAllPieces_eq_str`); the pieces of the strings of the trees of the left side are those of each
string at the length left by the earlier ones (`leftPiecesL`, `leftPieces_eq_L`). Machines compute them on records of
the shape of the run (`sbIPiecesP_run`, `sbLeftPiecesP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-! ## The pieces through the lengths -/

/-- **The pieces of the string of a list of items written at the length `L`.** -/
def strPieces (L : ℕ) (l : List (ℕ × Bool)) : List ℕ :=
  (l.reverse.mapIdx fun k y => if y.2 then strLen L l.reverse k else y.1).reverse

theorem strLen_reverse_length (L : ℕ) (xs : List (ℕ × Bool)) :
    strLen L xs.reverse xs.length = L + strTotal xs := by
  simp only [strLen, strTotal]
  rw [List.take_of_length_le (by simp)]

theorem strPieces_cons (L : ℕ) (x : ℕ × Bool) (xs : List (ℕ × Bool)) :
    strPieces L (x :: xs) = (if x.2 then L + strTotal xs else x.1) :: strPieces L xs := by
  unfold strPieces
  rw [List.reverse_cons, List.mapIdx_append, List.mapIdx_singleton, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.length_reverse, Nat.zero_add, strLen_append L _ _ (by simp),
    strLen_reverse_length]
  congr 2
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.getElem_mapIdx]
  rw [strLen_append L _ _ (by simp at h₁ ⊢; omega)]

/-- **The pieces of a written string through the length of the old program.** -/
theorem pushAllPieces_eq_str (ws : WordProgram) : ∀ l : List (ℕ × Bool), pushAllPieces ws l = strPieces ws.length l
  | [] => rfl
  | x :: xs => by
    rw [pushAllPieces_cons, strPieces_cons, pushAllPieces_eq_str ws xs, pushAll_eq]
    simp [length_strRes]

/-- **The pieces of the strings of a list of lists of items**, each at the length left by the earlier ones. -/
def leftPiecesL (L : ℕ) (cs : List (List (ℕ × Bool))) : List ℕ :=
  (cs.mapIdx fun j l => strPieces (leftLen L cs j) l).flatten

theorem leftPiecesL_cons (L : ℕ) (l : List (ℕ × Bool)) (cs : List (List (ℕ × Bool))) :
    leftPiecesL L (l :: cs) = strPieces L l ++ leftPiecesL (L + strTotal l) cs := by
  unfold leftPiecesL
  rw [List.mapIdx_cons, List.flatten_cons]
  have h0 : leftLen L (l :: cs) 0 = L := by simp [leftLen]
  have hL : ∀ j, leftLen L (l :: cs) (j + 1) = leftLen (L + strTotal l) cs j := by
    intro j
    simp only [leftLen, List.take_succ_cons, List.map_cons, List.sum_cons]
    omega
  simp only [h0, hL]

/-- **The pieces of the strings of the trees of the left side through the length of the old program.** -/
theorem leftPieces_eq_L : ∀ (ws : WordProgram) (fs : List (Bool × RTree)),
    leftPieces ws fs = leftPiecesL ws.length (leftContours fs)
  | _, [] => rfl
  | ws, f :: fs => by
    by_cases h : f.1
    · rw [leftPieces_cons_shaded _ _ _ h, leftPieces_eq_L ws fs]
      simp [leftContours, List.filter_cons, h]
    · have h' : f.1 = false := by simpa using h
      rw [leftPieces_cons_left _ _ _ h', leftPieces_eq_L _ fs]
      have hc : leftContours (f :: fs) = f.2.contour :: leftContours fs := by
        simp [leftContours, List.filter_cons, h']
      rw [hc, leftPiecesL_cons, pushAllPieces_eq_str, pushAll_eq]
      simp [length_strRes]

/-! ## The machines -/

section Machines

variable {J : Type} {eJ : BitEncoding J}

/-- **The pieces of the string of a list of items written at the length `L`**, by a machine. -/
def strPiecesP (L : Program J ℕ eJ NB) (l : Program J (List (ℕ × Bool)) eJ itemsBits) : Program J (List ℕ) eJ LNB :=
  let k : Program ((ℕ × (ℕ × Bool)) × J) ℕ (prodBitEncoding (prodBitEncoding NB strItemBits) eJ) NB :=
    (projectFirst NB strItemBits).comp (entProgram _)
  let y : Program ((ℕ × (ℕ × Bool)) × J) (ℕ × Bool) (prodBitEncoding (prodBitEncoding NB strItemBits) eJ)
      strItemBits := (projectSecond NB strItemBits).comp (entProgram _)
  revProgram (mapWithProgram (enumProgram (revProgram l)) (ifProgram (itSndP y) (strLenP (inProgram L) (inProgram (revProgram l)) k) (itFstP y)))

theorem strPiecesP_run (L : Program J ℕ eJ NB) (l : Program J (List (ℕ × Bool)) eJ itemsBits) (j : J) :
    (strPiecesP L l).run j = strPieces (L.run j) (l.run j) := by
  rw [strPieces, mapIdx_eq_map_enum']
  simp only [strPiecesP, revProgram_run, mapWithProgram_run, enumProgram_run]
  congr 1
  apply List.map_congr_left
  rintro ⟨k, y⟩ _
  simp only [ifProgram_run, itSndP_run, Program.comp_run, Function.comp_apply, entProgram_run, projectSecond_run,
    strLenP_run, inProgram_run, revProgram_run, projectFirst_run, itFstP_run]

/-- **The pieces of the strings of a list of lists of items**, by a machine. -/
def leftPiecesP (L : Program J ℕ eJ NB) (cs : Program J (List (List (ℕ × Bool))) eJ (listBitEncoding itemsBits)) :
    Program J (List ℕ) eJ LNB :=
  flatMapWithProgram (enumProgram cs) (strPiecesP (leftLenP (inProgram L) (inProgram cs) lfPosP) lfListP)

theorem leftPiecesP_run (L : Program J ℕ eJ NB)
    (cs : Program J (List (List (ℕ × Bool))) eJ (listBitEncoding itemsBits)) (j : J) :
    (leftPiecesP L cs).run j = leftPiecesL (L.run j) (cs.run j) := by
  simp only [leftPiecesP, flatMapWithProgram_run, enumProgram_run, strPiecesP_run, leftLenP_run, inProgram_run, leftPiecesL]
  rw [mapIdx_eq_map_enum' (fun k l => strPieces (leftLen (L.run j) (cs.run j) k) l), List.flatMap_def]
  rfl

end Machines

section Parts

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- The pieces of the string of `I`, by a machine. -/
def sbIPiecesP : Program I (List ℕ) eI LNB := strPiecesP (lengthProgram (programP r)) (stretchContourP (sbIP r d))

/-- The pieces of the strings of the trees of the left side, by a machine. -/
def sbLeftPiecesP : Program I (List ℕ) eI LNB := leftPiecesP (lengthProgram (sbSI2P r d)) (leftContoursP (sbJIP r d))

theorem sbIPiecesP_run (i : I) : (sbIPiecesP r d).run i = (r.run i).sbIPieces (d.run i) := by
  rw [Record.sbIPieces_eq, pushAllPieces_eq_str, sbIPiecesP, strPiecesP_run, stretchContourP_run, sbIP_run]
  simp [programP_run]

theorem sbLeftPiecesP_run (i : I) : (sbLeftPiecesP r d).run i = (r.run i).sbLeftPieces (d.run i) := by
  have hSI := sbSI_run r d i
  simp only [Prod.ext_iff] at hSI
  rw [Record.sbLeftPieces_eq, leftPieces_eq_L, sbLeftPiecesP, leftPiecesP_run, leftContoursP_run, lengthProgram_run,
    hSI.2, sbJIP, appP_run, sbJP_run, sbIP_run]

end Parts

end SymPlGH.Paper.Section14Record
