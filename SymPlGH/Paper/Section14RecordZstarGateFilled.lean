module

public import SymPlGH.Paper.Section14RecordZstarGatePrivate
public import SymPlGH.Paper.Section14RecordPlusEntrySitesSeparate

/-!
# The gate of the carried positions at the public tuple with the forced values (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The public tuple of a private tuple `t` carries the forced value at every forced public variable and, elsewhere, the
label of `t` at the kept position of the variable (`pubFill`). The gate compares `t` at every added position with the
value printed at the leg of its rank on this public tuple (`privZstarFP`, `privZstarFP_run_added`). At separate sites
(`SitesSeparate`) the public tuple has the length of the forced labels, carries the forced values, agrees with `t` at
the kept positions and fills `t` back from itself at the kept positions (`pubFill_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run enumProgram
  enumProgram_run)

/-! ## The public tuple of a private tuple with the forced values -/

section Fill

variable {d : ℕ} (dflt : Fin d)

/-- **The forced values over a tuple**: the forced value at a forced position and the label of the tuple elsewhere. -/
def forcedFill (forced : List (Option (Fin d))) (p : List (Fin d)) : List (Fin d) :=
  forced.mapIdx fun i o => match o with
    | some c => c
    | none => p.getD i dflt

/-- **The public tuple of a private tuple**: the public tuple read off the kept positions (`pubOfT`), with the forced
value at every forced public variable. -/
def pubFill (src : List (Option ℕ)) (forced : List (Option (Fin d))) (t : List (Fin d)) : List (Fin d) :=
  forcedFill dflt forced (pubOfT src (List.range forced.length) dflt t)

theorem length_pubFill (src : List (Option ℕ)) (forced : List (Option (Fin d))) (t : List (Fin d)) :
    (pubFill dflt src forced t).length = forced.length := by
  simp [pubFill, forcedFill]

theorem getElem?_pubFill (src : List (Option ℕ)) (forced : List (Option (Fin d))) (t : List (Fin d)) (i : ℕ) :
    (pubFill dflt src forced t)[i]? = (forced[i]?).map fun o => match o with
      | some c => c
      | none => t.getD ((src.map srcCode).idxOf (i + 1)) dflt := by
  unfold pubFill forcedFill
  rw [List.getElem?_mapIdx]
  cases h : forced[i]? with
  | none => rfl
  | some o =>
      have hi : i < forced.length := (List.getElem?_eq_some_iff.mp h).1
      cases o with
      | some c => rfl
      | none =>
          simp only [Option.map_some, pubOfT]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
          rfl

/-- At separate sites the first kept position of a public variable is its kept position. -/
theorem idxOf_srcCode_of_separate {s : List (Option ℕ) × List (Option (Fin d))} (h : SitesSeparate s) {j i : ℕ}
    (hj : s.1[j]? = some (some i)) : (s.1.map srcCode).idxOf (i + 1) = j := by
  have hmem : i + 1 ∈ s.1.map srcCode := List.mem_map.mpr ⟨some i, List.mem_of_getElem? hj, rfl⟩
  have hlt : (s.1.map srcCode).idxOf (i + 1) < s.1.length := by
    have := List.idxOf_lt_length_of_mem hmem
    simpa using this
  have hget : (s.1.map srcCode)[(s.1.map srcCode).idxOf (i + 1)]'(by simpa using hlt) = i + 1 :=
    List.getElem_idxOf (by simpa using hlt)
  have hsrc : s.1[(s.1.map srcCode).idxOf (i + 1)] = some i := by
    rw [List.getElem_map] at hget
    revert hget
    cases s.1[(s.1.map srcCode).idxOf (i + 1)] with
    | none => simp [srcCode]
    | some k => intro h; simp only [srcCode] at h; rw [show k = i by omega]
  exact h.2 _ _ _ (by rw [List.getElem?_eq_getElem hlt, hsrc]) hj

/-- Without a kept position a public variable has no code among the sites. -/
theorem idxOf_srcCode_of_none {src : List (Option ℕ)} {i : ℕ} (hn : ∀ j : ℕ, src[j]? ≠ some (some i)) :
    (src.map srcCode).idxOf (i + 1) = src.length := by
  have hnm : i + 1 ∉ src.map srcCode := by
    intro hm
    obtain ⟨o, ho, he⟩ := List.mem_map.mp hm
    obtain ⟨j, hj, hjo⟩ := List.getElem_of_mem ho
    cases o with
    | none => simp [srcCode] at he
    | some k =>
        simp only [srcCode, Nat.add_right_cancel_iff] at he
        subst he
        exact hn j (by rw [List.getElem?_eq_getElem hj, hjo])
  rw [List.idxOf_eq_length hnm, List.length_map]

/-- **The public tuple of a private tuple at separate sites**: it has the length of the forced labels, carries the
forced values, reads the label of the private tuple at the kept position of every public variable with one, and the
default at the other unforced public variables; the private tuple is filled back from it at the kept positions. -/
theorem pubFill_spec {s : List (Option ℕ) × List (Option (Fin d))} (h : SitesSeparate s) (t : List (Fin d))
    (ht : t.length = s.1.length) :
    (pubFill dflt s.1 s.2 t).length = s.2.length ∧ ForcedOK s.2 (pubFill dflt s.1 s.2 t) ∧
      fillTuple dflt s.1 (pubFill dflt s.1 s.2 t) t = t ∧
      (∀ j i : ℕ, s.1[j]? = some (some i) → (pubFill dflt s.1 s.2 t)[i]? = t[j]?) ∧
      ∀ i : ℕ, i < s.2.length → (∀ j : ℕ, s.1[j]? ≠ some (some i)) → s.2[i]? = some none →
        (pubFill dflt s.1 s.2 t)[i]? = some dflt := by
  have hsrc : ∀ j i : ℕ, s.1[j]? = some (some i) → (pubFill dflt s.1 s.2 t)[i]? = t[j]? := by
    intro j i hj
    have hf := h.1 i (List.mem_of_getElem? hj)
    have hl : j < t.length := by rw [ht]; exact (List.getElem?_eq_some_iff.mp hj).1
    rw [getElem?_pubFill, hf, Option.map_some, idxOf_srcCode_of_separate h hj, List.getD_eq_getElem _ _ hl,
      List.getElem?_eq_getElem hl]
  refine ⟨length_pubFill dflt _ _ t, ?_, ?_, hsrc, ?_⟩
  · intro i c hc
    rw [getElem?_pubFill, hc]
    rfl
  · refine List.ext_getElem? fun j => ?_
    unfold fillTuple
    rw [List.getElem?_mapIdx]
    cases hj : s.1[j]? with
    | none =>
        have hl : s.1.length ≤ j := List.getElem?_eq_none_iff.mp hj
        simp only [Option.map_none]
        exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
    | some o =>
        have hl : j < t.length := by rw [ht]; exact (List.getElem?_eq_some_iff.mp hj).1
        simp only [Option.map_some]
        cases o with
        | none => simp [List.getElem?_eq_getElem hl]
        | some i =>
            have hi : i < s.2.length := h.lt hj
            have hyl : i < (pubFill dflt s.1 s.2 t).length := by rw [length_pubFill]; exact hi
            simp only [hyl, ite_true]
            rw [List.getD_eq_getElem?_getD, hsrc j i hj, List.getElem?_eq_getElem hl]
            rfl
  · intro i hi hn hf
    rw [getElem?_pubFill, hf, Option.map_some, idxOf_srcCode_of_none hn, List.getD_eq_default _ _ (by omega)]

end Fill

/-! ## The gate at the public tuple with the forced values, as a program -/

section Prog

variable {Ctx : Type} (cb : BitEncoding Ctx) {d : ℕ} (dflt : Fin d)
  (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding (finBitEncoding d))))

local notation "QB" => recordEntryQueryBits (d := d) cb
local notation "FB" => finBitEncoding d
local notation "LFB" => listBitEncoding (finBitEncoding d)

/-- The forced value or the label of the tuple at one entry of the enumerated forced labels, as a program. -/
def forcedFillEntryP :
    Program ((ℕ × Option (Fin d)) × RecordEntryQuery Ctx d) (Fin d)
      (prodBitEncoding (prodBitEncoding NB (optionBitEncoding FB)) QB) FB :=
  optCaseE ((projectSecond NB (optionBitEncoding FB)).comp (projectFirst _ _)) (projectFirst FB _)
    (getDP ((projectFirst NB (optionBitEncoding FB)).comp (projectFirst _ _))
      ((projectSecond cb LFB).comp (projectSecond _ _)) dflt)

theorem forcedFillEntryP_run (e : ℕ × Option (Fin d)) (q : RecordEntryQuery Ctx d) :
    (forcedFillEntryP cb dflt).run (e, q) = match e.2 with
      | some c => c
      | none => q.2.getD e.1 dflt := by
  unfold forcedFillEntryP
  rw [optCaseE_run]
  rcases e with ⟨i, o⟩
  cases o <;> simp [Program.comp_run, projectFirst_run, projectSecond_run]

/-- **The forced values over the tuple of a query**, as a program. -/
def forcedFillP : Program (RecordEntryQuery Ctx d) (List (Fin d)) QB LFB :=
  mapWithProgram (enumProgram (forcedP.comp (projectFirst cb LFB))) (forcedFillEntryP cb dflt)

theorem forcedFillP_run (q : RecordEntryQuery Ctx d) :
    (forcedFillP cb dflt forcedP).run q = forcedFill dflt (forcedP.run q.1) q.2 := by
  unfold forcedFillP forcedFill
  rw [mapWithProgram_run, enumProgram_run]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_mapIdx, forcedFillEntryP_run, Program.comp_run, projectFirst_run]

/-- **The public variables of the forced labels**, as a program: the positions of the forced labels. -/
def forcedRangeP : Program Ctx (List ℕ) cb (listBitEncoding NB) :=
  mapWithProgram (enumProgram forcedP) ((projectFirst NB (optionBitEncoding FB)).comp (entProgram _))

theorem forcedRangeP_run (x : Ctx) : (forcedRangeP cb forcedP).run x = List.range (forcedP.run x).length := by
  unfold forcedRangeP
  rw [mapWithProgram_run, enumProgram_run]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp [Program.comp_run, projectFirst_run]

/-- **A program of the values at the public tuple with the forced values**: `wP` at the forced values over the tuple
of the query. -/
def forcedWP (wP : Program (RecordEntryQuery Ctx d) (List (Fin d)) QB LFB) :
    Program (RecordEntryQuery Ctx d) (List (Fin d)) QB LFB :=
  wP.comp ((projectFirst cb LFB).fanout (forcedFillP cb dflt forcedP))

theorem forcedWP_run (wP : Program (RecordEntryQuery Ctx d) (List (Fin d)) QB LFB) (q : RecordEntryQuery Ctx d) :
    (forcedWP cb dflt forcedP wP).run q = wP.run (q.1, forcedFill dflt (forcedP.run q.1) q.2) := by
  simp only [forcedWP, Program.comp_run, Program.fanout_run, projectFirst_run, forcedFillP_run]

end Prog

/-! ## The gate at the printed values of the legs read backwards -/

section Added

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L}
  [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ)
  (code : RT.Perms ↪ Fin P.labels)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)
  (tagCP withCP : Program Record (CExpr P.R.signature) recordData compressBits)
  (flLetterP : Program Letter Word PB (listBitEncoding PB))
  (CP : Cat.Programs) (KP : K.PlusPrograms) (b : ℕ) (a₀ : Fin P.R.letters) (dflt : Fin P.labels)
  {Ctx : Type} (cb : BitEncoding Ctx) (rP : Program Ctx Record cb recordData)
  (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB)))
  (forcedP : Program Ctx (List (Option (Fin P.labels))) cb
    (listBitEncoding (optionBitEncoding (finBitEncoding P.labels))))

/-- **The gate of the carried positions of the private expression at the public tuple with the forced values**:
`privZstarP` with the values printed at the legs read backwards (`addedValsP`) on the public tuple read off the private
tuple, with the forced value at every forced public variable. -/
def privZstarFP : Program (RecordEntryQuery Ctx P.labels) Bool (recordEntryQueryBits cb) BB :=
  privZstarP cb dflt srcP (forcedRangeP cb forcedP)
    (forcedWP cb dflt forcedP
      (addedValsP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP))

/-- **The gate tests the names of the added readers at the public tuple with the forced values**: at a record whose
fixed tensors have at most `b` letters, the gate passes the private tuple `t` exactly when at every added position `j`
it carries the value `pvClosed` at the leg of the rank of `j`, at the public tuple `pubFill` of `t`. -/
theorem privZstarFP_run_added (x : Ctx) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat (rP.run x).program = flatD wl (rP.run x).program)
    (htag : tagCP.run (rP.run x) = (Record.plusTagged Cat K (rP.run x)).2)
    (hwith : withCP.run (rP.run x) = (Record.plusWith Cat (Record.runStarts Cat K (rP.run x)) K (rP.run x)).2)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    (t : List (Fin P.labels)) :
    (privZstarFP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP forcedP).run
        (x, t) = true ↔
      ∀ j : ℕ, (srcP.run x)[j]? = some none →
        t[j]? = some (pvClosed Cat K (rP.run x) TL hτ code a₀ dflt
          (pubFill dflt (srcP.run x) (forcedP.run x) t) (addedRank (srcP.run x) j)) := by
  rw [privZstarFP, privZstarP_run, forcedWP_run, forcedRangeP_run]
  set y := pubFill dflt (srcP.run x) (forcedP.run x) t with hy
  have hy' : forcedFill dflt (forcedP.run x) (pubOfT (srcP.run x) (List.range (forcedP.run x).length) dflt t) =
      List.ofFn (fun i : Fin y.length => y[i]) :=
    (List.ofFn_getElem (xs := y)).symm
  simp only []
  rw [hy', addedValsP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP x
    hfl hflat htag hwith hb rfl]
  unfold ZsGateOK
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hjM : j < (srcP.run x).length := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.getElem?_ofFn]
  simp [hjM, addedVal, List.ofFn_getElem]

end Added

end SymPlGH.Paper.Section14Record
