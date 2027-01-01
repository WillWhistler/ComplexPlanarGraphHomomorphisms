module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedValuesProg
public import SymPlGH.Paper.Section14RecordPlusEntryConversion

/-!
# The gate of the carried positions of the private expression (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The readers of the private expression are the readers of `D⁺` at its kept positions, each the start of its run, and
the readers added on the legs read backwards, the other ends of runs. The gate asks that the label of every added
reader is the value printed at its leg: the name of its run, the slot of the start of the run moved along the chain
from the start (`legValP`, `addedValsP`). On a query `(x, t)` of a private tuple `t`, the public tuple is read off the
kept positions of `t` (`pubOfT`), the printed values are computed on it, and the gate compares them with `t` at every
added position (`privZstarP`). Its value is the condition `ZsGateOK` (`privZstarP_run`); with the printed values of
`addedValsP` it is the condition on the values `addedVal pvClosed` (`privZstarP_run_added`). It reads polynomially many
labels and values, and no selected word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run optCaseE optCaseE_run outPC)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run enumProgram enumProgram_run
  idxOfProgram idxOfProgram_run)

/-! ## The condition and the public tuple of a private tuple -/

section Cond

variable {d : ℕ}

/-- The code of a private site: `i + 1` at the kept position of the public position `i`, `0` at an added position. -/
def srcCode : Option ℕ → ℕ
  | some i => i + 1
  | none => 0

/-- **The public tuple of a private tuple**: at every public position `i` of `pub`, the label of the private tuple at
the kept position of `i` (the default where there is none). -/
def pubOfT (src : List (Option ℕ)) (pub : List ℕ) (dflt : Fin d) (t : List (Fin d)) : List (Fin d) :=
  pub.map fun i => t.getD ((src.map srcCode).idxOf (i + 1)) dflt

/-- **The gate of the carried positions of the private expression**: at every added position `j` of the sites `src`
the private tuple `t` carries the printed value `w[j]`. -/
def ZsGateOK (src : List (Option ℕ)) (w t : List (Fin d)) : Prop :=
  ∀ j : ℕ, src[j]? = some none → t[j]? = w[j]?

/-- The test of one site. -/
def zsSiteB (src : List (Option ℕ)) (w t : List (Fin d)) : Bool :=
  (src.mapIdx fun j o => o.isSome || decide (t[j]? = w[j]?)).all id

theorem zsSiteB_iff (src : List (Option ℕ)) (w t : List (Fin d)) : zsSiteB src w t = true ↔ ZsGateOK src w t := by
  unfold zsSiteB ZsGateOK
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hlt : j < src.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj
      cases hj
    have hsj : src[j] = none := by
      rw [List.getElem?_eq_getElem hlt] at hj
      exact Option.some.inj hj
    have := h _ (List.mem_mapIdx.mpr ⟨j, by simpa using hlt, rfl⟩)
    simpa [hsj] using this
  · intro h b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hb
    cases ho : src[j] with
    | some i => simp
    | none =>
        have := h j (by rw [List.getElem?_eq_getElem hj, ho])
        simp [this]

end Cond

/-! ## The gate as a program -/

section Prog

variable {Ctx : Type} (cb : BitEncoding Ctx) {d : ℕ} (dflt : Fin d)
  (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding NB)))
  (pubP : Program Ctx (List ℕ) cb (listBitEncoding NB))
  (wP : Program (RecordEntryQuery Ctx d) (List (Fin d)) (recordEntryQueryBits cb) (listBitEncoding (finBitEncoding d)))

local notation "QB" => recordEntryQueryBits (d := d) cb
local notation "FB" => finBitEncoding d
local notation "LFB" => listBitEncoding (finBitEncoding d)

/-- The code of a private site, as a program. -/
def srcCodeP : Program (Option ℕ) ℕ (optionBitEncoding NB) NB :=
  optCaseE (Program.identity _) (addP (entProgram NB) (natProgram 1)) (natProgram 0)

@[simp] theorem srcCodeP_run (o : Option ℕ) : srcCodeP.run o = srcCode o := by
  unfold srcCodeP
  rw [optCaseE_run]
  cases o <;> simp [srcCode]

/-- **The public tuple of the private tuple of a query**, as a program. -/
def pubOfTP : Program (RecordEntryQuery Ctx d) (List (Fin d)) QB LFB :=
  let codes : Program (RecordEntryQuery Ctx d) (List ℕ) QB (listBitEncoding NB) :=
    (mapFramedList srcCodeP).comp (srcP.comp (projectFirst _ _))
  let t : Program (RecordEntryQuery Ctx d) (List (Fin d)) QB LFB := projectSecond _ _
  mapWithProgram (pubP.comp (projectFirst _ _)) (getDP (idxOfProgram (addP (entProgram NB) (natProgram 1)) (inProgram codes)) (inProgram t) dflt)

theorem pubOfTP_run (q : RecordEntryQuery Ctx d) :
    (pubOfTP cb dflt srcP pubP).run q = pubOfT (srcP.run q.1) (pubP.run q.1) dflt q.2 := by
  have hc : (srcCodeP.run : Option ℕ → ℕ) = srcCode := funext srcCodeP_run
  simp [pubOfTP, pubOfT, mapFramedList_run, hc]

/-- The test of one site of a query, at the enumerated site and the query. -/
def zsSiteEntryP : Program ((ℕ × Option ℕ) × RecordEntryQuery Ctx d) Bool
    (prodBitEncoding (prodBitEncoding NB (optionBitEncoding NB)) QB) BB :=
  let E := prodBitEncoding (prodBitEncoding NB (optionBitEncoding NB)) QB
  let ent : Program ((ℕ × Option ℕ) × RecordEntryQuery Ctx d) (ℕ × Option ℕ) E _ := projectFirst _ _
  let qry : Program ((ℕ × Option ℕ) × RecordEntryQuery Ctx d) (RecordEntryQuery Ctx d) E QB := projectSecond _ _
  let j := (projectFirst NB (optionBitEncoding NB)).comp ent
  let o := (projectSecond NB (optionBitEncoding NB)).comp ent
  let w : Program _ (List (Fin d)) E LFB := wP.comp ((projectFirst cb LFB).comp qry |>.fanout
    ((pubOfTP cb dflt srcP pubP).comp qry))
  let t : Program _ (List (Fin d)) E LFB := (projectSecond cb LFB).comp qry
  let tj := (selectOptionalFramedList FB).comp (j.fanout t)
  let wj := (selectOptionalFramedList FB).comp (j.fanout w)
  (ofFiniteDomain (prodBitEncoding BB (prodBitEncoding (optionBitEncoding FB) (optionBitEncoding FB))) BB
    (fun p : Bool × (Option (Fin d) × Option (Fin d)) => p.1 || decide (p.2.1 = p.2.2))).comp
    (((optionIsSome NB).comp o).fanout (tj.fanout wj))

/-- **The gate of the carried positions of the private expression**, as a program on the queries: at every added
position of the sites the label of the private tuple is the printed value, computed on the public tuple read off the
private tuple. -/
def privZstarP : Program (RecordEntryQuery Ctx d) Bool QB BB :=
  allBoolFramedListProgram.comp (mapWithProgram (enumProgram (srcP.comp (projectFirst cb LFB)))
    (zsSiteEntryP cb dflt srcP pubP wP))

/-- **The program tests the gate**: its value is `true` exactly when the private tuple carries the printed values at
every added position, the printed values computed on the public tuple read off the private tuple. -/
theorem privZstarP_run (x : Ctx) (t : List (Fin d)) :
    (privZstarP cb dflt srcP pubP wP).run (x, t) = true ↔
      ZsGateOK (srcP.run x) (wP.run (x, pubOfT (srcP.run x) (pubP.run x) dflt t)) t := by
  rw [← zsSiteB_iff]
  have key : ∀ (j : ℕ) (o : Option ℕ), (zsSiteEntryP cb dflt srcP pubP wP).run ((j, o), (x, t)) =
      (o.isSome || decide (t[j]? = (wP.run (x, pubOfT (srcP.run x) (pubP.run x) dflt t))[j]?)) := by
    intro j o
    simp [zsSiteEntryP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      selectOptionalFramedList_run, ofFiniteDomain_run, optionIsSome_run, pubOfTP_run]
  unfold privZstarP zsSiteB
  rw [Program.comp_run, allBoolFramedListProgram_eq_true_iff, mapWithProgram_run, enumProgram_run, List.all_eq_true]
  simp only [Program.comp_run, projectFirst_run]
  constructor
  · intro h b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hb
    have := h _ (List.mem_map.mpr ⟨(j, (srcP.run x)[j]), List.mem_mapIdx.mpr ⟨j, hj, rfl⟩, rfl⟩)
    rw [key] at this
    exact this
  · intro h v hv
    obtain ⟨⟨j, o⟩, hm, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j', hj', he⟩ := List.mem_mapIdx.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [key]
    exact h _ (List.mem_mapIdx.mpr ⟨j', hj', rfl⟩)

/-- **The public tuple of a filled private tuple is the public tuple** when every public position has a kept
position. -/
theorem pubOfT_fillTuple (src : List (Option ℕ)) {N : ℕ} (hcov : ∀ i < N, some i ∈ src) (z : Fin N → Fin d)
    (w : List (Fin d)) : pubOfT src (List.range N) dflt (fillTuple dflt src (List.ofFn z) w) = List.ofFn z := by
  apply List.ext_getElem (by simp [pubOfT])
  intro i h₁ h₂
  have hi : i < N := by simpa [pubOfT] using h₁
  have hmem : i + 1 ∈ src.map srcCode := List.mem_map.mpr ⟨some i, hcov i hi, rfl⟩
  have hlt : (src.map srcCode).idxOf (i + 1) < src.length := by
    have := List.idxOf_lt_length_of_mem hmem
    simpa using this
  have hget : (src.map srcCode)[(src.map srcCode).idxOf (i + 1)]'(by simpa using hlt) = i + 1 :=
    List.getElem_idxOf (by simpa using hlt)
  have hsrc : src[(src.map srcCode).idxOf (i + 1)] = some i := by
    rw [List.getElem_map] at hget
    revert hget
    cases src[(src.map srcCode).idxOf (i + 1)] with
    | none => simp [srcCode]
    | some k => intro h; simp only [srcCode] at h; rw [show k = i by omega]
  simp only [pubOfT, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, fillTuple, List.getElem?_mapIdx, List.getElem?_eq_getElem hlt]
  simp [hsrc, hi]

/-- **Every filled tuple passes the gate**: the private tuple filled from a public tuple at the kept positions and
from the printed values at the added ones carries the printed values, when every public position has a kept position
and the printed values are listed at every site. -/
theorem privZstarP_fillTuple (x : Ctx) {N : ℕ} (hpub : pubP.run x = List.range N)
    (hcov : ∀ i < N, some i ∈ srcP.run x) (z : Fin N → Fin d)
    (hw : (wP.run (x, List.ofFn z)).length = (srcP.run x).length) :
    (privZstarP cb dflt srcP pubP wP).run (x, fillTuple dflt (srcP.run x) (List.ofFn z) (wP.run (x, List.ofFn z))) =
      true := by
  rw [privZstarP_run, hpub, pubOfT_fillTuple dflt _ hcov]
  intro j hj
  have hjl : j < (srcP.run x).length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  have hsj : (srcP.run x)[j] = none := by
    rw [List.getElem?_eq_getElem hjl] at hj
    exact Option.some.inj hj
  rw [fillTuple, List.getElem?_mapIdx, List.getElem?_eq_getElem hjl]
  simp only [hsj, Option.map_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp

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
  (pubP : Program Ctx (List ℕ) cb (listBitEncoding NB))

/-- **The gate of the carried positions of the private expression at the printed values**: `privZstarP` with the
values printed at the legs read backwards (`addedValsP`). -/
abbrev privZstarAP : Program (RecordEntryQuery Ctx P.labels) Bool (recordEntryQueryBits cb) BB :=
  privZstarP cb dflt srcP pubP
    (addedValsP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP)

/-- **The gate at the printed values tests the names of the added readers**: at a record whose fixed tensors have at
most `b` letters and with `N` public positions, the gate passes the private tuple `t` exactly when at every added
position `j` it carries the value `addedVal pvClosed` at the public tuple read off `t`: the name of the run of the
reader at the leg of the rank of `j`. -/
theorem privZstarP_run_added (x : Ctx) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat (rP.run x).program = flatD wl (rP.run x).program)
    (htag : tagCP.run (rP.run x) = (Record.plusTagged Cat K (rP.run x)).2)
    (hwith : withCP.run (rP.run x) = (Record.plusWith Cat (Record.runStarts Cat K (rP.run x)) K (rP.run x)).2)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    {N M : ℕ} (hs : (srcP.run x).length = M) (hpub : pubP.run x = List.range N) (t : List (Fin P.labels)) :
    (privZstarAP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP pubP).run
        (x, t) = true ↔
      ∀ (j : Fin M), (srcP.run x)[j.val]? = some none →
        t[j.val]? = some (addedVal (pvClosed Cat K (rP.run x) TL hτ code a₀ dflt) (srcP.run x)
          (fun i : Fin N => t.getD (((srcP.run x).map srcCode).idxOf (i.val + 1)) dflt) j) := by
  rw [privZstarAP, privZstarP_run]
  have hz : pubOfT (srcP.run x) (pubP.run x) dflt t =
      List.ofFn (fun i : Fin N => t.getD (((srcP.run x).map srcCode).idxOf (i.val + 1)) dflt) := by
    rw [pubOfT, hpub]
    apply List.ext_getElem (by simp)
    intro n h₁ h₂
    simp
  rw [hz, addedValsP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP x
    hfl hflat htag hwith hb hs]
  unfold ZsGateOK
  constructor
  · intro h j hj
    rw [h j.val hj, List.getElem?_ofFn]
    simp [j.isLt]
  · intro h j hj
    have hjM : j < M := by
      rw [← hs]
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj
      cases hj
    rw [h ⟨j, hjM⟩ hj, List.getElem?_ofFn]
    simp [hjM]

end Added

end SymPlGH.Paper.Section14Record
