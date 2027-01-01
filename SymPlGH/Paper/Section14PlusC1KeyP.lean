module

public import SymPlGH.Paper.Section14PlusC1KeyT
public import SymPlGH.Paper.Section14PlusDiscC1LeafName
public import SymPlGH.Paper.Section14PlusWrapOwnProgram
public import SymPlGH.Paper.Section14PlusTableReadH
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# The key with names of an entry of Rule 1, as a program (proof of Lemma 14.36)

From programs of the occurrences `(Y, x)` of the labelled leaves carrying the hidden turns of an entry of Rule 1 with the
variables `p.1` at the starts of their chains, of the pair indices of its legs and of the further variables of its
local tensor, its key with names is printed by one program (`c1KeyP`, `c1KeyP_run`): the label key lists the keys of
the bijections `a_x` and `w_Y` of every such turn (`c1Q1Atoms`), the name component the pair indices of the legs, the
further variables and the variables at the starts (`c1KeyT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run
  filterWithProgram filterWithProgram_run entProgram entProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run addP addP_run isNatProgram isNatProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot

/-- **The atoms of the hidden turns of an entry of Rule 1**: for every occurrence `(Y, x)` of a labelled leaf carrying a
turn, the keys of the bijections `a_x` and `w_Y`. -/
def c1Q1Atoms (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) : PlusLabKey X :=
  q1.flatMap fun e => aoKey (Sl := 𝐒𝐥) e.1 ++ c1LeafKey X e.1.1

variable {I : Type} {eI : BitEncoding I}

/-- The key of the bijection of a labelled leaf, as a program on the leaf. -/
def c1LeafKeyP : Program ℕ (PlusLabKey X) NB (lKeyB X) :=
  mapWithProgram (constant NB (listBitEncoding (finTypeBits 𝐒𝐥)) discSlotsL)
    (((natProgram 3).fanout ((projectSecond (finTypeBits 𝐒𝐥) NB).fanout ((constant _ (listBitEncoding
      (prodBitEncoding NB NB)) []).fanout ((natProgram 0).fanout (natProgram 0))))).fanout
      ((constant _ BB false).fanout ((natProgram 0).fanout (entProgram _))))

theorem c1LeafKeyP_run (Y : ℕ) : (c1LeafKeyP X).run Y = c1LeafKey X Y := by
  simp only [c1LeafKeyP, c1LeafKey, mapWithProgram_run, constant_run, Program.fanout_run, projectSecond_run,
    natProgram_run, entProgram_run]

variable (q1P : Program I (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) eI (listBitEncoding (prodBitEncoding OccB NB)))
  (tiP jsP : Program I (List ℕ) eI (listBitEncoding NB))

/-- The atoms of the hidden turns, as a program. -/
def c1Q1AtomsP : Program I (PlusLabKey X) eI (lKeyB X) :=
  flatMapWithProgram q1P (appP ((occAoKeyP 𝐒𝐥).comp ((projectFirst OccB NB).comp (entProgram _)))
    ((c1LeafKeyP X).comp ((projectFirst NB _).comp ((projectFirst OccB NB).comp (entProgram _)))))

theorem c1Q1AtomsP_run (x : I) : (c1Q1AtomsP X q1P).run x = c1Q1Atoms X (q1P.run x) := by
  simp only [c1Q1AtomsP, c1Q1Atoms, flatMapWithProgram_run, appP_run, Program.comp_run, projectFirst_run,
    entProgram_run, occAoKeyP_run, c1LeafKeyP_run]

theorem c1dec_beq (v k : ℕ) : decide (v = k) = (v == k) := by
  by_cases h : v = k <;> simp [h]

/-- The pair index of a variable. -/
def c1VarIdxP {J : Type} {eJ : BitEncoding J} : Program (ℕ × J) ℕ (prodBitEncoding NB eJ) NB :=
  addP (addP (entProgram NB) (entProgram NB)) (natProgram 1)

theorem c1VarIdxP_run {J : Type} {eJ : BitEncoding J} (j : ℕ) (y : J) :
    (c1VarIdxP (eJ := eJ)).run (j, y) = 2 * j + 1 := by
  simp [c1VarIdxP]; omega

/-- The remainder by two, as a program. -/
def c1Mod2P {J : Type} {eJ : BitEncoding J} (k : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  (projectSecond NB NB).comp (naturalDivMod.comp (k.fanout (constant eJ NB 2)))

theorem c1Mod2P_run {J : Type} {eJ : BitEncoding J} (k : Program J ℕ eJ NB) (y : J) :
    (c1Mod2P k).run y = k.run y % 2 := rfl

/-- **The key with names of an entry of Rule 1**, as a program: the atoms of its hidden turns, the even and the odd pair
indices of its legs (`tiP`), its further variables (`jsP`) and the variables at the starts of its hidden turns, as pair
indices. -/
def c1KeyP : Program I (PlusPairKey X) eI (pairKeyB X) :=
  let par := fun (k : ℕ) => isNatProgram (c1Mod2P (entProgram (eI := eI) NB)) k
  (c1Q1AtomsP X q1P).fanout
    (appP (filterWithProgram tiP (par 0)) (appP (filterWithProgram tiP (par 1))
      (appP (mapWithProgram jsP c1VarIdxP) (mapWithProgram q1P (c1VarIdxP.comp
        (((projectSecond OccB NB).comp (entProgram _)).fanout (projectSecond _ eI)))))))

/-- **The program prints the key with names from the pair indices**: the key `c1KeyT` at the atoms of the hidden
turns, the pair indices of the legs, and the further variables followed by the variables at the starts. -/
theorem c1KeyP_run (x : I) :
    (c1KeyP X q1P tiP jsP).run x = c1KeyT X (c1Q1Atoms X (q1P.run x)) (tiP.run x) (jsP.run x ++ (q1P.run x).map Prod.snd) := by
  simp only [c1KeyP, c1KeyT, Program.fanout_run, c1Q1AtomsP_run, appP_run, filterWithProgram_run, isNatProgram_run,
    c1Mod2P_run, entProgram_run, mapWithProgram_run, Program.comp_run, projectSecond_run, c1VarIdxP_run,
    List.map_append, List.map_map]
  try simp only [Function.comp_def]
  congr 2

/-! ## The data of the legs -/

section LegData

variable {J : Type} {eJ : BitEncoding J} (legPosP tiP js' : Program J (List ℕ) eJ (listBitEncoding NB))

/-- The kind of the leg at a position from the pair indices of the legs: a variable at an odd pair index. -/
def c1KindAt (legPos ti : List ℕ) (m : ℕ) : Bool :=
  (if legPos.idxOf m < legPos.length then ti[legPos.idxOf m]? else none).getD 0 % 2 == 1

/-- **The kinds of the legs at the positions below `Dn`**, as a program. -/
def c1KindsP (Dn : ℕ) : Program J (List Bool) eJ (listBitEncoding BB) :=
  mapWithProgram (constant eJ (listBitEncoding NB) (List.range Dn))
    (isNatProgram (c1Mod2P ((optionGetD NB 0).comp ((firstOptionalValueForExistingKey NB NB).comp
      ((entProgram NB).fanout ((legPosP.comp (projectSecond NB eJ)).fanout (tiP.comp (projectSecond NB eJ))))))) 1)

theorem c1KindsP_run (Dn : ℕ) (y : J) :
    (c1KindsP legPosP tiP Dn).run y = (List.range Dn).map (c1KindAt (legPosP.run y) (tiP.run y)) := by
  simp only [c1KindsP, mapWithProgram_run, constant_run, isNatProgram_run, c1Mod2P_run, Program.comp_run,
    optionGetD_run, firstOptionalValueForExistingKey_run, Program.fanout_run, entProgram_run, projectSecond_run]
  refine List.map_congr_left fun m _ => ?_
  unfold c1KindAt
  generalize ((if List.idxOf m (legPosP.run y) < (legPosP.run y).length then (tiP.run y)[List.idxOf m (legPosP.run y)]?
    else none).getD 0 % 2) = v
  cases v with
  | zero => rfl
  | succ v => cases v <;> rfl

/-- **The kind of a leg is its kind at the pair index of its coordinate**: a variable exactly at an odd pair index. -/
theorem c1KindAt_eq (legPos : List ℕ) (τ : ℕ → ℕ) {m : ℕ} (hm : m ∈ legPos) :
    c1KindAt legPos (legPos.map τ) m = (τ m % 2 == 1) := by
  have hl : legPos.idxOf m < legPos.length := List.idxOf_lt_length_iff.mpr hm
  simp [c1KindAt, hl, List.getElem_idxOf]

/-- The number of the legs at hidden readers: the even pair indices. -/
def c1NTP : Program J ℕ eJ NB :=
  SymPlGH.Record.Direct.CoreProg.lengthProgram (filterWithProgram tiP (isNatProgram (c1Mod2P (entProgram NB)) 0))

theorem c1NTP_run (y : J) : (c1NTP tiP).run y = ((tiP.run y).filter fun i => i % 2 == 0).length := by
  simp only [c1NTP, SymPlGH.Record.Direct.CoreProg.lengthProgram_run, filterWithProgram_run, isNatProgram_run,
    c1Mod2P_run, entProgram_run]
  congr 1

/-- The length of the name component: the legs and the further variables. -/
def c1LenP : Program J ℕ eJ NB :=
  addP (SymPlGH.Record.Direct.CoreProg.lengthProgram tiP) (SymPlGH.Record.Direct.CoreProg.lengthProgram js')

theorem c1LenP_run (y : J) : (c1LenP tiP js').run y = (tiP.run y).length + (js'.run y).length := by
  simp [c1LenP]

end LegData

end SymPlGH.Paper.Section14Record
