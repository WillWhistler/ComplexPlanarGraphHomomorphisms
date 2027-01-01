module

public import SymPlGH.Paper.Section14RecordProgramLeafRegroup
public import SymPlGH.Paper.Section14RecordProgramLeafClearStubs
public import SymPlGH.Paper.Section14RecordProgramShadedGrafts
public import SymPlGH.Paper.Section14RecordLeafCupsOrder

/-!
# The retirement of a closed tree by a machine (proof of Lemma 14.23)

The cups of the removed crossings of a closed tree (`slStubCups`) are its stubs in the classes of the positions of
their far sides, the latest first (`slStubCups_eq`), so a machine reads them off the items, the keys and the contour
of the tree (`slStubCupsP_run`). The retirement of a closed tree into a content (`slRetire`) is then a composite of the
machines of the box, the cups, the juxtaposition, the rotation item by item and the closing item by item (`slRetireP_run`), on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  entProgram entProgram_run eqP eqP_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run memP memP_run idxOfProgram
  idxOfProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run addP addP_run getDP getDP_run
  notP notP_run subP subP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The encoding of a cup of a removed crossing. -/
abbrev stubCupBits : BitEncoding (ℕ × ℕ × ℕ × Bool) := prodBitEncoding NB chainEntryBits

section Cups

variable {J : Type} {eJ : BitEncoding J}

/-- The side of an item. -/
def itSideP (it : Program J RItem eJ ritemBits) : Program J (Option Bool) eJ (optionBitEncoding BB) :=
  (projectFirst (optionBitEncoding BB) NB).comp ((projectSecond NB _).comp
    ((injOutP _ RItem.toFields RItem.toFields_injective).comp it))

@[simp] theorem itSideP_run (it : Program J RItem eJ ritemBits) (j : J) : (itSideP it).run j = (it.run j).side := rfl

/-- The test of an item: the far side of a crossing of key `k`. -/
def farSideP (it : Program J RItem eJ ritemBits) (k : Program J ℕ eJ NB) : Program J Bool eJ BB :=
  ifProgram (eqP (itKeyP it) k)
    (ifProgram ((optionIsSome BB).comp (itSideP it)) ((optionGetD BB false).comp (itSideP it)) (constant _ BB false))
    (constant _ BB false)

@[simp] theorem farSideP_run (it : Program J RItem eJ ritemBits) (k : Program J ℕ eJ NB) (j : J) :
    (farSideP it k).run j = decide ((it.run j).key = k.run j ∧ (it.run j).side = some true) := by
  simp only [farSideP, ifProgram_run, eqP_run, itKeyP_run, Program.comp_run, Function.comp_apply, itSideP_run,
    optionIsSome_run, optionGetD_run, constant_run]
  have key : ∀ (a : Prop) [Decidable a] (o : Option Bool),
      (if decide a = true then if o.isSome = true then o.getD false else false else false) =
        decide (a ∧ o = some true) := by
    intro a _ o
    by_cases ha : a <;> rcases o with _ | _ | _ <;> simp [ha]
  exact key _ _

/-- The position of the far side of the crossing of key `k` among the items. -/
def farPosP (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (k : Program J ℕ eJ NB) :
    Program J ℕ eJ NB :=
  idxOfProgram (natProgram 1) (mapWithProgram its (ifProgram (farSideP (entProgram ritemBits) (inProgram k)) (natProgram 1) (natProgram 0)))

@[simp] theorem farPosP_run (its : Program J (List RItem) eJ (listBitEncoding ritemBits)) (k : Program J ℕ eJ NB)
    (j : J) : (farPosP its k).run j =
      (its.run j).findIdx fun it => decide (it.key = k.run j ∧ it.side = some true) := by
  rw [findIdx_eq_idxOf_ones]
  simp only [farPosP, idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, farSideP_run, entProgram_run, inProgram_run]
  first
    | rfl
    | (congr 1; apply List.map_congr_left; intro a _; split_ifs <;> simp_all)
    | (congr 1; done)

variable (ws : Program J WordProgram eJ programBits) (t₀ : Program J RTree eJ rtreeBits)
  (stubs : Program J (List (ℕ × ℕ × Bool)) eJ chainBits)

/-- **The cups of the removed crossings of a closed tree.** -/
def slStubCupsP : Program J (List (ℕ × ℕ × ℕ × Bool)) eJ (listBitEncoding stubCupBits) :=
  let its := ritemsP.comp t₀
  let mine := filterWithProgram stubs (memP (chFstP (entProgram chainEntryBits)) (inProgram (keysProgram.comp t₀)))
  let js := revProgram (indicesP (appP its (singleProgram (constant _ ritemBits ⟨0, none, 0⟩))))
  let bucket : Program (ℕ × J) (List (ℕ × ℕ × Bool)) (prodBitEncoding NB eJ) chainBits :=
    filterWithProgram (inProgram mine) (eqP (farPosP (inProgram (inProgram its)) (chFstP (entProgram chainEntryBits)))
      ((projectFirst NB eJ).comp (projectSecond chainEntryBits _)))
  mapWithProgram (flatMapWithProgram js bucket)
    ((farPosP (inProgram its) (chFstP (entProgram chainEntryBits))).fanout
      ((slLettersP (inProgram ws) (dropP (addP (farPosP (inProgram its) (chFstP (entProgram chainEntryBits))) (natProgram 1))
        (inProgram (piecesP.comp t₀)))).fanout
        ((chNodeP (entProgram chainEntryBits)).fanout (chInvP (entProgram chainEntryBits)))))

theorem slStubCupsP_run (j : J) :
    (slStubCupsP ws t₀ stubs).run j = slStubCups (ws.run j) (t₀.run j) (stubs.run j) := by
  rw [slStubCups_eq]
  simp only [slStubCupsP, mapWithProgram_run, flatMapWithProgram_run, revProgram_run, indicesP_run, appP_run, Program.comp_run,
    Function.comp_apply, ritemsP_run, singleProgram_run, constant_run, filterWithProgram_run, inProgram_run, memP_run, chFstP_run,
    entProgram_run, keysProgram_run, eqP_run, farPosP_run, projectFirst_run, projectSecond_run, Program.fanout_run,
    slLettersP_run, dropP_run, addP_run, natProgram_run, piecesP_run, chNodeP_run, chInvP_run, List.length_append,
    List.length_singleton, contour_eq_pieces]
  first
    | rfl
    | (congr 2; funext a; apply List.filter_congr; intro x _; exact decide_eq_decide.mpr Iff.rfl)
    | (congr 2; done)

end Cups

/-! ## The retirement -/

section Retire

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
variable {J : Type} {eJ : BitEncoding J}

/-- The test of an empty equality tensor, on the tokens of the tree. -/
def slEmptyEqP (t : Program J RTree eJ rtreeBits) : Program J Bool eJ BB :=
  ifProgram (isNatProgram (lengthProgram (rtreeCodeP t)) 2)
    (ifProgram (isNatProgram (getDP (natProgram 0) (rtreeCodeP t) 1) 0) (isNatProgram (getDP (natProgram 1) (rtreeCodeP t) 1) 0)
      (constant _ BB false)) (constant _ BB false)

theorem slEmptyEqP_run (t : Program J RTree eJ rtreeBits) (j : J) :
    (slEmptyEqP t).run j = (t.run j).isEmptyEquality := by
  have key : ∀ u : RTree, u.isEmptyEquality = decide (u.code = [0, 0]) := by
    intro u; rcases u with ⟨_ | ⟨u, cs⟩⟩ | _ | _ | _ <;> simp [RTree.isEmptyEquality, RTree.code, RForest.code,
      RForest.length]
  rw [key]
  simp only [slEmptyEqP, ifProgram_run, isNatProgram_run, lengthProgram_run, rtreeCodeP_run, getDP_run, natProgram_run, constant_run]
  rcases (t.run j).code with _ | ⟨a, _ | ⟨b, _ | ⟨e, l⟩⟩⟩ <;> simp
  all_goals split_ifs <;> simp_all

/-- **The box of a closed tree without legs** (`slUnitBox`): the number `1` times the fixed scalar `n`, twice. -/
def slUnitBoxP (r : Program J Record eJ recordData) : Program J (Record × BVForm) eJ rfBits :=
  let n := lengthProgram (exprsP r)
  (pushP r (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (fixedP (natProgram ops.unitTag) (constant _ _ [])
      (constant _ _ []))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (scalarP (natProgram ops.qConst) n)
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (fixedP (natProgram ops.unitTag) (constant _ _ []) (constant _ _ []))
        (singleProgram (scalarP (natProgram ops.qConst) (addP n (natProgram 2)))))))).fanout
    (bvformP (addP n (natProgram 3)) (constant _ _ none) (constant _ _ none) (addP n (natProgram 1)))

theorem slUnitBoxP_run (r : Program J Record eJ recordData) (j : J) :
    (slUnitBoxP (ops := ops) r).run j = slUnitBox ops (r.run j) := by
  simp [slUnitBoxP, slUnitBox]

/-- **The box of a closed tree** (`slBoxOf`): the unit box without legs, otherwise `slBoxStep`. -/
def slBoxOfP (s : Program J Bool eJ BB) (t : Program J RTree eJ rtreeBits) (N : Program J ℕ eJ NB)
    (r : Program J Record eJ recordData) : Program J (Record × BVForm) eJ rfBits :=
  ifProgram (slEmptyEqP t) (slUnitBoxP (ops := ops) r) (slBoxStepP M s t N r)

theorem slBoxOfP_run (s : Program J Bool eJ BB) (t : Program J RTree eJ rtreeBits) (N : Program J ℕ eJ NB)
    (r : Program J Record eJ recordData) (j : J) :
    (slBoxOfP M s t N r).run j = slBoxOf ops scale (s.run j) (t.run j) (N.run j) (r.run j) := by
  simp only [slBoxOfP, ifProgram_run, slEmptyEqP_run, slUnitBoxP_run, slBoxStepP_run, slBoxOf]

open SymPlGH.Record.Direct.CompileProg (optCase) in
/-- **The regrouping of a box along an optional output list** (`slRegroupOut`). -/
def slRegroupOutP (V : Program J (List (ℕ × Bool)) eJ itemsBits)
    (cf : Program J (Option (List (ℕ × Bool))) eJ (optionBitEncoding itemsBits))
    (rf : Program J (Record × BVForm) eJ rfBits) : Program J (Record × BVForm) eJ rfBits :=
  optCase cf [] (slRegroupP (appP (revProgram (dualListP (projectFirst itemsBits eJ)))
    (revProgram (V.comp (projectSecond itemsBits eJ)))) (rf.comp (projectSecond itemsBits eJ))) rf

open SymPlGH.Record.Direct.CompileProg (optCase_run) in
theorem slRegroupOutP_run (V : Program J (List (ℕ × Bool)) eJ itemsBits)
    (cf : Program J (Option (List (ℕ × Bool))) eJ (optionBitEncoding itemsBits))
    (rf : Program J (Record × BVForm) eJ rfBits) (j : J) :
    (slRegroupOutP V cf rf).run j = slRegroupOut (V.run j) (cf.run j) (rf.run j) := by
  rw [slRegroupOutP, optCase_run]
  cases cf.run j with
  | none => rfl
  | some C =>
    simp only [slRegroupOut, slRegroupP_run, appP_run, revProgram_run, dualListP_run, dualList, Program.comp_run,
      projectFirst_run, projectSecond_run, List.map_reverse, List.reverse_reverse]

/-- **The retirement of a closed tree into a content** (`slRetire`). -/
def slRetireP (s : Program J Bool eJ BB) (t t₀ : Program J RTree eJ rtreeBits) (N : Program J ℕ eJ NB)
    (stubs : Program J (List (ℕ × ℕ × Bool)) eJ chainBits) (V : Program J (List (ℕ × Bool)) eJ itemsBits)
    (nX : Program J ℕ eJ NB) (cf : Program J (Option (List (ℕ × Bool))) eJ (optionBitEncoding itemsBits))
    (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) :
    Program J (Record × BVForm) eJ rfBits :=
  let ws := programP r
  let rb := slBoxOfP M s t N r
  let rbg := slRegroupP (revProgram (csContourP.comp t₀)) rb
  let rbc := slRegroupOutP V cf (cupChainP ((projectFirst recordData bvformBits).comp rbg)
    ((projectSecond recordData bvformBits).comp rbg) (slStubCupsP ws t₀ stubs))
  let wc := programP ((projectFirst recordData bvformBits).comp rbc)
  let V' : Program J (List (ℕ × Bool)) eJ itemsBits := mapWithProgram (rgNodesP wc V) ((entProgram NB).fanout (constant _ BB true))
  let rj := slJuxtStepP M ((projectSecond recordData bvformBits).comp rbc)
    (withProgramP ((projectFirst recordData bvformBits).comp rbc) (rgProgP wc V)) f
  let rr := slRotItemsP M Wb V' ((projectFirst recordData bvformBits).comp rj)
    ((projectSecond recordData bvformBits).comp rj)
  slCloseItemsP (addP nX (subP (slLettersP ws (piecesP.comp t₀)) (slLettersP ws V))) V'
    ((projectFirst recordData bvformBits).comp rr) ((projectSecond recordData bvformBits).comp rr)

theorem slRetireP_run (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb) (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb)
    (s : Program J Bool eJ BB) (t t₀ : Program J RTree eJ rtreeBits) (N : Program J ℕ eJ NB)
    (stubs : Program J (List (ℕ × ℕ × Bool)) eJ chainBits) (V : Program J (List (ℕ × Bool)) eJ itemsBits)
    (nX : Program J ℕ eJ NB) (cf : Program J (Option (List (ℕ × Bool))) eJ (optionBitEncoding itemsBits))
    (r : Program J Record eJ recordData) (f : Program J BVForm eJ bvformBits) (j : J) :
    (slRetireP M Wb s t t₀ N stubs V nX cf r f).run j =
      slRetire ops scale (s.run j) (t.run j) (t₀.run j) (N.run j) (stubs.run j) (V.run j) (nX.run j) (cf.run j)
        (r.run j, f.run j) := by
  unfold slRetire
  simp only [slRetireP, slCloseItemsP_run, Program.comp_run, Function.comp_apply, projectSecond_run,
    projectFirst_run, slRotItemsP_run M Wb hW hR, slJuxtStepP_run, cupChainP_run _ _ _ (r.run j).program,
    slBoxOfP_run, slStubCupsP_run, programP_run, addP_run, subP_run, slLettersP_run, piecesP_run,
    ← contour_eq_pieces, slRegroupP_run, revProgram_run, csContourP_run, rgNodesP_run, rgProgP_run, mapWithProgram_run,
    Program.fanout_run, entProgram_run, constant_run, withProgramP_run, slRegroupOutP_run]

end Retire

end SymPlGH.Paper.Section14Record
