module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedValuesProgCore
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksLifts
public import SymPlGH.Paper.Section14RecordPlusEntryPropagationProgram

/-!
# The program of the values at the added positions (Section 14.10, Lemma 14.47; Lemma 14.37)

On the queries of the entry of the table of `D⁺`, the values proposed at the private positions are a program
(`addedValsP`): at the position `j` it reads the rank of `j` among the added positions of the sources
(`addedRank`) and the value proposed at the leg read backwards of that rank (`legValP`). At a tuple of the public
positions its run is the list of the values `addedVal pvClosed` (`addedValsP_run`); the values at the kept positions
are overwritten by the conversion (`fillTuple`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run outPC)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run enumProgram enumProgram_run takeP takeP_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run)

section AddedVals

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

local notation "QB" => recordEntryQueryBits (d := P.labels) cb
local notation "EB" => prodBitEncoding (prodBitEncoding NB (optionBitEncoding NB)) (recordEntryQueryBits (d := P.labels) cb)

/-- **The rank of a position among the added positions of the sources**, as a program on the enumerated source and
the query. -/
def addedRankP : Program ((ℕ × Option ℕ) × RecordEntryQuery Ctx P.labels) ℕ EB NB :=
  lengthProgram (flatMapWithProgram (takeP ((projectFirst _ _).comp (entProgram _)) (srcP.comp ((projectFirst _ _).comp (projectSecond _ _))))
    (ifProgram ((optionIsSome NB).comp (entProgram _)) (constant _ _ []) (singleProgram (entProgram _))))

theorem addedRankP_run (j : ℕ) (o : Option ℕ) (q : RecordEntryQuery Ctx P.labels) :
    (addedRankP cb srcP).run ((j, o), q) = addedRank (srcP.run q.1) j := by
  simp only [addedRankP, lengthProgram_run, flatMapWithProgram_run, takeP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, ifProgram_run, optionIsSome_run, constant_run, singleProgram_run, addedRank]
  generalize (srcP.run q.1).take j = l
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [List.filter_cons, ih]

/-- **The values proposed at the private positions**, as a program on the queries: at the position `j`, the value
at the leg read backwards of the rank of `j` among the added positions. -/
def addedValsP : Program (RecordEntryQuery Ctx P.labels) (List (Fin P.labels)) QB (listBitEncoding (finBitEncoding P.labels)) :=
  mapWithProgram (enumProgram (srcP.comp (projectFirst _ _)))
    ((legValP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt).comp
      ((addedRankP cb srcP).fanout ((recTupleP cb rP).comp (projectSecond _ _))))

/-- The last step at the value of the chain of the leg is the value proposed at the leg. -/
theorem legValF_eq_pvClosed (r : Record) (z : List (Fin P.labels)) (k : ℕ) :
    legValF TL hτ dflt (Record.startVal Cat K TL hτ code r z (Record.bwdLegSteps Cat K r k))
      (TL.lo (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).1
        (varStart TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) (Record.bwdLegLab Cat K r k)).2)
      (z[(Record.bwdLegLab Cat K r k).1]?) = pvClosed Cat K r TL hτ code a₀ dflt z k := by
  unfold pvClosed legValF legStartLetter
  cases z[(Record.bwdLegLab Cat K r k).1]? with
  | none => rfl
  | some yv => simp only []

/-- **The program reads the values `addedVal pvClosed`** at every tuple of the public positions, at a record whose
fixed tensors have at most `b` letters. -/
theorem addedValsP_run (x : Ctx) (hfl : ∀ a, flLetterP.run a = flatLetter wl a)
    (hflat : Cat.flat (rP.run x).program = flatD wl (rP.run x).program)
    (htag : tagCP.run (rP.run x) = (Record.plusTagged Cat K (rP.run x)).2)
    (hwith : withCP.run (rP.run x) = (Record.plusWith Cat (Record.runStarts Cat K (rP.run x)) K (rP.run x)).2)
    (hb : ∀ e ∈ (rP.run x).exprs, match e with
      | .fixed _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | .fixedMap _ s g => (legWord (rP.run x).program s).length + (legWord (rP.run x).program g).length ≤ b
      | _ => True)
    {N M : ℕ} (hs : (srcP.run x).length = M) (z : Fin N → Fin P.labels) :
    (addedValsP Cat K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt cb rP srcP).run
        (x, List.ofFn z) =
      List.ofFn (addedVal (M := M) (pvClosed Cat K (rP.run x) TL hτ code a₀ dflt) (srcP.run x) z) := by
  unfold addedValsP
  rw [mapWithProgram_run, enumProgram_run]
  apply List.ext_getElem (by simp [hs])
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, addedRankP_run, recTupleP]
  rw [legValP_run Cat wl K TL hτ code letterP letter_run tagCP withCP flLetterP CP KP b a₀ dflt (rP.run x)
    (List.ofFn z) _ hfl hflat htag hwith hb, legValF_eq_pvClosed]
  rfl

end AddedVals

end SymPlGH.Paper.Section14Record
