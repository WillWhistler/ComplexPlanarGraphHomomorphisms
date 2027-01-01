module

public import SymPlGH.Paper.Section14PlusDiscFamilySeamAsm
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoLabels

/-!
# The seams of the disc of the map of a rotated form, as a program (Lemma 14.36)

The wire of a seam is the first candidate letter that is a wire of the seam (`seamWireP`); its inclusion and the adjoint,
symbolically, every part computed and the result selected (`seamAtSE`, `seamAtSP`); the seam of one symbolic side
(`sSeamSideP`), all seams (`seamsLP`, `optAllP`) and the symbolic data of the disc with the seams (`rotDataSP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run dropP dropP_run lengthProgram
  lengthProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## All options present, every part computed -/

section OptAll

variable {α β : Type}

theorem optAll_eq_if (dA : α) (dB : β) : ∀ l : List (Option α × Option β),
    optAll l = if l.all (fun p => p.1.isSome && p.2.isSome) then some (l.map fun p => (p.1.getD dA, p.2.getD dB))
      else none
  | [] => rfl
  | (a, b) :: l => by
      by_cases hl : l.all (fun p => p.1.isSome && p.2.isSome) = true <;> cases a <;> cases b <;>
        simp [optAll, optAll_eq_if dA dB l, hl]

variable {Z : Type} {eZ : BitEncoding Z} {eA : BitEncoding α} {eB : BitEncoding β}
  (l : Program Z (List (Option α × Option β)) eZ (listBitEncoding (prodBitEncoding (optionBitEncoding eA)
    (optionBitEncoding eB)))) (dA : α) (dB : β)

/-- One entry for a pair with an absent option. -/
def badPairP : Program ((Option α × Option β) × Z) (List ℕ) (prodBitEncoding (prodBitEncoding (optionBitEncoding eA)
    (optionBitEncoding eB)) eZ) (listBitEncoding NB) :=
  let p := entProgram (eI := eZ) (prodBitEncoding (optionBitEncoding eA) (optionBitEncoding eB))
  ifProgram (andP ((optionIsSome eA).comp ((projectFirst _ _).comp p)) ((optionIsSome eB).comp ((projectSecond _ _).comp p)))
    (constant _ (listBitEncoding NB) []) (singleProgram (natProgram 0))

/-- **The values of a list of pairs of options, where all of them are present**, as a program. -/
def optAllP : Program Z (Option (List (α × β))) eZ (optionBitEncoding (listBitEncoding (prodBitEncoding eA eB))) :=
  let p := entProgram (eI := eZ) (prodBitEncoding (optionBitEncoding eA) (optionBitEncoding eB))
  ifProgram (isNatProgram (lengthProgram (flatMapWithProgram l badPairP)) 0)
    ((optionSome _).comp (mapWithProgram l (((optionGetD eA dA).comp ((projectFirst _ _).comp p)).fanout
      ((optionGetD eB dB).comp ((projectSecond _ _).comp p)))))
    (constant _ _ none)

theorem optAllP_run (z : Z) : (optAllP l dA dB).run z = optAll (l.run z) := by
  rw [optAll_eq_if dA dB]
  have hlen : ∀ m : List (Option α × Option β),
      (m.flatMap fun p => (badPairP (eA := eA) (eB := eB) (eZ := eZ)).run (p, z)).length = 0 ↔
        m.all (fun p => p.1.isSome && p.2.isSome) = true := by
    intro m
    induction m with
    | nil => simp
    | cons p m ih =>
        rw [List.flatMap_cons, List.length_append, List.all_cons, Nat.add_eq_zero_iff, ih]
        rcases p with ⟨a, b⟩
        cases a <;> cases b <;> simp [badPairP, ifProgram_run, constant_run]
  simp only [optAllP, ifProgram_run, isNatProgram_run, lengthProgram_run, flatMapWithProgram_run]
  by_cases h : (l.run z).all (fun p => p.1.isSome && p.2.isSome) = true
  · have h0 := (hlen (l.run z)).mpr h
    simp only [h0, h, ite_true, decide_true, Program.comp_run, optionSome_run, mapWithProgram_run, Program.fanout_run,
      optionGetD_run, projectFirst_run, projectSecond_run, entProgram_run]
  · have h0 : ¬ (((l.run z).flatMap fun p => (badPairP (eA := eA) (eB := eB) (eZ := eZ)).run (p, z)).length = 0) :=
      fun h' => h ((hlen _).mp h')
    simp only [h0, h, ite_false, decide_false, constant_run]
    rfl

end OptAll

/-! ## The wire of a seam and its inclusion and adjoint -/

section Wire

variable (CP : Cat.Programs) (cands : Bool → List Letter) {Z : Type} {eZ : BitEncoding Z}

/-- The candidate letters of the side `s`. -/
def candsP (sP : Program Z Bool eZ BB) : Program Z (List Letter) eZ WB :=
  ifProgram sP (constant _ WB (cands true)) (constant _ WB (cands false))

@[simp] theorem candsP_run (sP : Program Z Bool eZ BB) (z : Z) : (candsP cands sP).run z = cands (sP.run z) := by
  cases h : sP.run z <;> simp [candsP, ifProgram_run, h, constant_run]

/-- Whether a letter is a wire of the seam of the side `s` at the current `M`. -/
def seamTestP (sP : Program Z Bool eZ BB) (MP : Program Z ℕ eZ NB) : Program (Letter × Z) Bool (prodBitEncoding PB eZ) BB :=
  let c := entProgram (eI := eZ) PB
  andP ((equalFramedLists PB).comp ((CP.wl.comp c).fanout (singleProgram ((inProgram MP).fanout (constant _ BB true)))))
    (andP ((optionIsSome NB).comp (CP.inclusion.comp ((inProgram sP).fanout c)))
      ((optionIsSome NB).comp (CP.inclusionAdj.comp ((inProgram sP).fanout c))))

theorem seamTestP_run (sP : Program Z Bool eZ BB) (MP : Program Z ℕ eZ NB) (c : Letter) (z : Z) :
    (seamTestP CP sP MP).run (c, z) = decide (SeamWire Cat (sP.run z) (MP.run z) c) := by
  simp only [seamTestP, SeamWire, andP_run, Program.comp_run, Program.fanout_run, equalFramedLists_run, CP.wl_run,
    entProgram_run, inProgram_run, singleProgram_run, constant_run, optionIsSome_run, CP.inclusion_run,
    CP.inclusionAdj_run, Option.isSome_map]
  by_cases h : Cat.wl c = [(MP.run z, true)] <;> simp [h]

/-- **The wire of a seam**, as a program. -/
def seamWireP (sP : Program Z Bool eZ BB) (MP : Program Z ℕ eZ NB) : Program Z (Option Letter) eZ (optionBitEncoding PB) :=
  findP (candsP cands sP) (seamTestP CP sP MP) dfltLetter

@[simp] theorem seamWireP_run (sP : Program Z Bool eZ BB) (MP : Program Z ℕ eZ NB) (z : Z) :
    (seamWireP CP cands sP MP).run z = seamWire Cat cands (sP.run z) (MP.run z) := by
  simp only [seamWireP, findP_run, candsP_run, seamTestP_run, seamWire]

variable (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

variable (Cat) in
/-- The symbolic side of a seam at the wire `c` with the inclusion `e` and the adjoint `a`. -/
def seamSideOf (s : Bool) (c : Letter) (e a : CExpr P.R.signature) : SRotSide P :=
  ⟨s, ⟨.local, some e, sLets Cat ws (Cat.wl c), sLets Cat ws (colourPair Cat s)⟩,
    ⟨.local, some a, sLets Cat ws (colourPair Cat s), sLets Cat ws (Cat.wl c)⟩⟩

variable (Cat) in
/-- **The inclusion and the adjoint at a seam**, symbolically, every part computed and the result selected. -/
noncomputable def seamAtSE (i ji ja : ℕ) (s : Bool) (M : ℕ) : Option (SRotSide P) :=
  let c := (seamWire Cat cands s M).getD dfltLetter
  let a := Cat.occAt ws leg i ja (Cat.inclusionAdj s c) (colourPair Cat s) (Cat.wl c)
  let e := Cat.occAt ws leg i ji (Cat.inclusion s c) (Cat.wl c) (colourPair Cat s)
  if (seamWire Cat cands s M).isSome ∧ a.isSome ∧ e.isSome then
    some (seamSideOf Cat ws s c (e.getD dfltExpr) (a.getD dfltExpr))
  else none

theorem seamAtSE_eq (i ji ja : ℕ) (s : Bool) (M : ℕ) :
    seamAtSE Cat cands ws leg i ji ja s M = (seamAt Cat ws leg cands i ji ja s M).map (sRotSideOf Cat ws) := by
  unfold seamAtSE seamAt
  rcases hw : seamWire Cat cands s M with _ | c
  · simp
  · simp only [Option.getD_some, Option.isSome_some, true_and, Option.bind_some]
    rcases ha : Cat.occAt ws leg i ja (Cat.inclusionAdj s c) (colourPair Cat s) (Cat.wl c) with _ | a <;>
      rcases he : Cat.occAt ws leg i ji (Cat.inclusion s c) (Cat.wl c) (colourPair Cat s) with _ | e <;>
      simp [seamSideOf, sRotSideOf, sPieceOf]

variable (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (wsZ : Program Z WordProgram eZ programBits) (rZ : Program Z Record eZ recordData) (iZ : Program Z ℕ eZ NB)

/-- The symbolic side of a seam, as a program. -/
def seamSideOfP (sP : Program Z Bool eZ BB) (cP : Program Z Letter eZ PB) (eP aP : Program Z (CExpr P.R.signature) eZ compressBits) :
    Program Z (SRotSide P) eZ (srotSideBits P) :=
  castP (srotSideBits P) (sP.fanout
      ((spieceP .local ((optionSome compressBits).comp eP) (sLetsP CP wsZ (CP.wl.comp cP))
        (sLetsP CP wsZ (colourPairP (Cat := Cat) sP))).fanout
      (spieceP .local ((optionSome compressBits).comp aP) (sLetsP CP wsZ (colourPairP (Cat := Cat) sP))
        (sLetsP CP wsZ (CP.wl.comp cP)))))
    (fun z => seamSideOf Cat (wsZ.run z) (sP.run z) (cP.run z) (eP.run z) (aP.run z))
    (fun z => by simp [srotSideBits, injBits, seamSideOf, CP.wl_run, optionSome_run])

@[simp] theorem seamSideOfP_run (sP : Program Z Bool eZ BB) (cP : Program Z Letter eZ PB)
    (eP aP : Program Z (CExpr P.R.signature) eZ compressBits) (z : Z) :
    (seamSideOfP CP wsZ sP cP eP aP).run z = seamSideOf Cat (wsZ.run z) (sP.run z) (cP.run z) (eP.run z) (aP.run z) :=
  rfl

/-- **The inclusion and the adjoint at a seam**, symbolically, as a program. -/
def seamAtSP (ji ja : ℕ) (sP : Program Z Bool eZ BB) (MP : Program Z ℕ eZ NB) :
    Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P)) :=
  let w := seamWireP CP cands sP MP
  let c := (optionGetD PB dfltLetter).comp w
  let a := occAtP CP legP legOf hleg wsZ rZ iZ (natProgram ja) (CP.inclusionAdj.comp (sP.fanout c))
    (fun z => Cat.inclusionAdj (sP.run z) (c.run z)) (fun z => by simp [CP.inclusionAdj_run])
    (colourPairP (Cat := Cat) sP) (CP.wl.comp c)
  let e := occAtP CP legP legOf hleg wsZ rZ iZ (natProgram ji) (CP.inclusion.comp (sP.fanout c))
    (fun z => Cat.inclusion (sP.run z) (c.run z)) (fun z => by simp [CP.inclusion_run])
    (CP.wl.comp c) (colourPairP (Cat := Cat) sP)
  ifProgram (andP ((optionIsSome PB).comp w) (andP ((optionIsSome compressBits).comp a) ((optionIsSome compressBits).comp e)))
    ((optionSome _).comp (seamSideOfP CP wsZ sP c ((optionGetD compressBits dfltExpr).comp e)
      ((optionGetD compressBits dfltExpr).comp a)))
    (constant _ _ none)

theorem seamAtSP_run (ji ja : ℕ) (sP : Program Z Bool eZ BB) (MP : Program Z ℕ eZ NB) (z : Z) :
    (seamAtSP CP cands legP legOf hleg wsZ rZ iZ ji ja sP MP).run z =
      seamAtSE Cat cands (wsZ.run z) (legOf (rZ.run z)) (iZ.run z) ji ja (sP.run z) (MP.run z) := by
  unfold seamAtSP seamAtSE
  simp only [ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, seamWireP_run, occAtP_run, optionGetD_run,
    natProgram_run, colourPairP_run, CP.wl_run, optionSome_run, seamSideOfP_run, constant_run, Bool.and_eq_true]

/-! ## The seam of one symbolic side -/

/-- The letter whose leaf has a given address, as a program. -/
def letterAtAddrP (nP : Program Z ℕ eZ NB) : Program Z Letter eZ PB :=
  getDP (subP nP (addP (emptyAddrP CP wsZ) (natProgram 1))) (constant _ WB Cat.letters) (0, false)

@[simp] theorem letterAtAddrP_run (nP : Program Z ℕ eZ NB) (z : Z) :
    (letterAtAddrP CP wsZ nP).run z = letterAtAddr Cat (wsZ.run z) (nP.run z) := by
  simp [letterAtAddrP, letterAtAddr, natProgram_run, constant_run, PlusCatalogue.emptyAddr]

/-- **The current of the wire of the target of a symbolic side**, as a program. -/
def sCurP (spP : Program Z (SRotSide P) eZ (srotSideBits P)) : Program Z ℕ eZ NB :=
  (projectFirst NB BB).comp (letterAtAddrP CP wsZ
    ((projectFirst NB BB).comp (getDP (natProgram 0) (pieceTgtP (sAdjP spP)) (0, false))))

theorem seamHeadD_eq_getD_zero {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

@[simp] theorem sCurP_run (spP : Program Z (SRotSide P) eZ (srotSideBits P)) (z : Z) :
    (sCurP CP wsZ spP).run z = sCur Cat (wsZ.run z) (spP.run z) := by
  simp [sCurP, sCur, natProgram_run, seamHeadD_eq_getD_zero, List.head?_eq_getElem?]

/-- **The seam `m` of one symbolic side**, as a program. -/
def sSeamSideP (ji ja : ℕ) (mP : Program Z ℕ eZ NB) (usP : Program Z (List (ℕ × Bool)) eZ RB)
    (soP : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) :
    Program Z (Option (Option (SRotSide P))) eZ (optionBitEncoding (optionBitEncoding (srotSideBits P))) :=
  let sp := spOf soP
  let sa := seamAtSP CP cands legP legOf hleg wsZ rZ iZ ji ja (sSideP sp)
    (trRP CP wsZ (dropP mP usP) (sCurP CP wsZ sp))
  ifProgram (isSideP soP)
    (ifProgram ((optionIsSome (srotSideBits P)).comp sa)
      ((optionSome _).comp ((optionSome _).comp ((optionGetD (srotSideBits P) dfltSide).comp sa)))
      (constant _ _ none))
    (constant _ _ (some none))

theorem sSeamSideP_run (ji ja : ℕ) (mP : Program Z ℕ eZ NB) (usP : Program Z (List (ℕ × Bool)) eZ RB)
    (soP : Program Z (Option (SRotSide P)) eZ (optionBitEncoding (srotSideBits P))) (z : Z) :
    (sSeamSideP CP cands legP legOf hleg wsZ rZ iZ ji ja mP usP soP).run z =
      sSeamSide Cat (wsZ.run z) (legOf (rZ.run z)) cands (iZ.run z) ji ja (mP.run z) (usP.run z) (soP.run z) := by
  unfold sSeamSideP
  cases h : soP.run z with
  | none => simp [ifProgram_run, h, sSeamSide, constant_run]
  | some sp =>
      have hs := seamAtSP_run CP cands legP legOf hleg wsZ rZ iZ ji ja (sSideP (spOf soP))
        (trRP CP wsZ (dropP mP usP) (sCurP CP wsZ (spOf soP))) z
      simp only [sSideP_run, Program.comp_run, optionGetD_run, h, Option.getD_some, trRP_run, dropP_run, sCurP_run,
        seamAtSE_eq] at hs
      simp only [ifProgram_run, Program.comp_run, optionIsSome_run, h, Option.isSome_some, ite_true, sSeamSide, hs]
      rcases seamAt Cat (wsZ.run z) (legOf (rZ.run z)) cands (iZ.run z) ji ja sp.side
        (Cat.trR (wsZ.run z) (List.drop (mP.run z) (usP.run z)) (sCur Cat (wsZ.run z) sp)) with _ | o
      · simp [constant_run]
      · simp [optionSome_run, optionGetD_run]

end Wire

/-! ## All seams and the data of the disc -/

section Data

variable (CP : Cat.Programs) (cands : Bool → List Letter)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (rP : Program Y Record eY recordData)
  (iP : Program Y ℕ eY NB)

/-- The encoding of a seam of one side, possibly undefined. -/
abbrev OSideB (P : PlusData) : BitEncoding (Option (Option (SRotSide P))) :=
  optionBitEncoding (optionBitEncoding (srotSideBits P))

/-- **The seams `1, …, n` of the two symbolic sides**, as a program, `n + 1` the number of the references. -/
def seamsLP (sRP sLP : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))
    (usP : Program Y (List (ℕ × Bool)) eY RB) :
    Program Y (List (Option (Option (SRotSide P)) × Option (Option (SRotSide P)))) eY
      (listBitEncoding (prodBitEncoding (OSideB P) (OSideB P))) :=
  let m := addP ((projectFirst NB PB).comp (entProgram (eI := eY) NQB)) (natProgram 1)
  mapWithProgram (enumProgram (dropP (natProgram 1) usP))
    ((sSeamSideP CP cands legP legOf hleg (inProgram wsP) (inProgram rP) (inProgram iP) 0 3 m (inProgram usP)
        (inProgram sRP)).fanout
      (sSeamSideP CP cands legP legOf hleg (inProgram wsP) (inProgram rP) (inProgram iP) 1 2 m (inProgram usP)
        (inProgram sLP)))

theorem seamMapIdx_pair_map_fst {α γ : Type} (l : List α) (f : ℕ → γ) :
    (l.mapIdx fun k a => (k, a)).map (fun p => f p.1) = (List.range l.length).map f := by
  apply List.ext_getElem <;> simp

theorem seamsLP_run (sRP sLP : Program Y (Option (SRotSide P)) eY (optionBitEncoding (srotSideBits P)))
    (usP : Program Y (List (ℕ × Bool)) eY RB) (y : Y) :
    (seamsLP CP cands legP legOf hleg wsP rP iP sRP sLP usP).run y =
      sSeamsL Cat (wsP.run y) (legOf (rP.run y)) cands (iP.run y) (sRP.run y) (sLP.run y) (usP.run y)
        ((usP.run y).length - 1) := by
  simp only [seamsLP, mapWithProgram_run, enumProgram_run, dropP_run, natProgram_run, Program.fanout_run,
    sSeamSideP_run, inProgram_run, addP_run, Program.comp_run, projectFirst_run, entProgram_run, sSeamsL]
  rw [← List.length_drop]
  exact seamMapIdx_pair_map_fst ((usP.run y).drop 1) fun t =>
    (sSeamSide Cat (wsP.run y) (legOf (rP.run y)) cands (iP.run y) 0 3 (t + 1) (usP.run y) (sRP.run y),
      sSeamSide Cat (wsP.run y) (legOf (rP.run y)) cands (iP.run y) 1 2 (t + 1) (usP.run y) (sLP.run y))

/-- The encoding of the symbolic data of the disc with the seams. -/
abbrev RotDataSB (P : PlusData) :
    BitEncoding (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item) :=
  prodBitEncoding (optionBitEncoding (srotSideBits P)) (prodBitEncoding (optionBitEncoding (srotSideBits P))
    (prodBitEncoding (listBitEncoding (SSeamB P)) (prodBitEncoding ItemsB ItemsB)))

variable (dataP : Program Y (Option (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item)) eY
  (optionBitEncoding (RotDataB P)))

/-- The data of the disc, or none. -/
abbrev dataOrS : Program Y (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item) eY (RotDataB P) :=
  (optionGetD (RotDataB P) (none, none, [], [])).comp dataP

/-- The first items of the data of the disc. -/
abbrev dataC1 : Program Y (List Item) eY ItemsB :=
  (projectFirst ItemsB ItemsB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (dataOrS dataP)))

/-- **All seams of the data of the disc, if all are defined**, as a program. -/
def seamsOptP : Program Y (Option (List (SSeam P))) eY (optionBitEncoding (listBitEncoding (SSeamB P))) :=
  optAllP (seamsLP CP cands legP legOf hleg wsP rP iP ((projectFirst _ _).comp (dataOrS dataP))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (dataOrS dataP))) (dualPortsP (refsP (dataC1 dataP)))) none none

theorem seamsOptP_run (y : Y) (sR sL : Option (SRotSide P)) (c1 c2 : List Item)
    (h : dataP.run y = some (sR, sL, c1, c2)) :
    (seamsOptP CP cands legP legOf hleg wsP rP iP dataP).run y =
      optAll (sSeamsL Cat (wsP.run y) (legOf (rP.run y)) cands (iP.run y) sR sL (dualPorts (c1.map itemRef))
        (c1.length - 1)) := by
  rw [seamsOptP, optAllP_run, seamsLP_run]
  simp [h, dualPorts]

/-- **The symbolic data of the disc with the seams**, from the symbolic data of the disc, as a program. -/
def rotDataSP : Program Y (Option (Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item))
    eY (optionBitEncoding (RotDataSB P)) :=
  let d := dataOrS dataP
  let sR := (projectFirst _ _).comp d
  let sL := (projectFirst _ _).comp ((projectSecond _ _).comp d)
  let c1 := dataC1 dataP
  let c2 := (projectSecond ItemsB ItemsB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp d))
  let ss := seamsOptP CP cands legP legOf hleg wsP rP iP dataP
  ifProgram (andP ((optionIsSome _).comp dataP) ((optionIsSome _).comp ss))
    ((optionSome _).comp (sR.fanout (sL.fanout (((optionGetD _ []).comp ss).fanout (c1.fanout c2)))))
    (constant _ _ none)

theorem rotDataSP_run (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (tR tL j k : ℕ) (y : Y)
    (hd : dataP.run y = rotMapData Cat (wsP.run y) (legOf (rP.run y)) K legs tR tL j k (iP.run y)) :
    (rotDataSP CP cands legP legOf hleg wsP rP iP dataP).run y =
      rotMapDataS2 Cat (wsP.run y) (legOf (rP.run y)) cands K legs (iP.run y) tR tL j k := by
  unfold rotDataSP rotMapDataS2
  rw [← hd]
  rcases h : dataP.run y with _ | d
  · simp [ifProgram_run, h, constant_run]
  · obtain ⟨sR, sL, c1, c2⟩ := d
    have hs := seamsOptP_run CP cands legP legOf hleg wsP rP iP dataP y sR sL c1 c2 h
    simp only [ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, h, Option.isSome_some, Bool.true_and,
      hs, Option.bind_some]
    rcases hx : optAll (sSeamsL Cat (wsP.run y) (legOf (rP.run y)) cands (iP.run y) sR sL
      (dualPorts (c1.map itemRef)) (c1.length - 1)) with _ | ss
    · simp [constant_run, hs, hx]
    · simp [optionSome_run, Program.fanout_run, optionGetD_run, h, hs, hx]

end Data

end SymPlGH.Paper.Section14Record
