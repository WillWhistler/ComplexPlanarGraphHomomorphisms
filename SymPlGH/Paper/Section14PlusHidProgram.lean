module

public import SymPlGH.Paper.Section14PlusHidStart
public import SymPlGH.Paper.Section14PlusFoldQueryPrograms
public import SymPlGH.Paper.Section14PlusFoldLabelsQuery
public import SymPlGH.Paper.Section14PlusDiscNameKey

/-!
# The name of the run at a turn index as a program (Lemma 14.36, Lemma 14.55 (b))

The names of the runs at the turn indices are computed in polynomial time from the input, the turn index and the tuple
(`plusHidP`): the codes of the tuple, the full context of the values at the record of the outcome, the carrier of the
turn index from the numbers of the turn coordinates of the leaves (`carScanP`), the search for the normalised start of
the run through the carrier, the value of the chain from the start and the slot of the code of its variable at its
kind. At a read turn index of an input with a closed text (`PlusHidTurnOK`), on its domain, the program prints the turn
of the chains at the index (`plusHidP_read`), the name of the run at the turn coordinate of that index
(`plusDiscTurns_getD_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC getDP getDP_run isNatProgram isNatProgram_run addP addP_run
  subP subP_run ltP ltP_run leP leP_run optCaseE optCaseE_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run takeP takeP_run enumProgram enumProgram_run)

/-! ## The carrier by the prefix sums of the numbers of the leaves -/

section Scan

/-- The carrier of the turn index `m` at a leaf whose turn coordinates start at `tb`, if it lies there. -/
def carOpt (lens : List ℕ) (m tb : ℕ) (q : LInfo) : Option (ℕ × ℕ) :=
  if tb ≤ m ∧ m < tb + leafCnt lens q then some (leafCarAt lens q (m - tb)) else none

/-- **The carrier of a turn index by the prefix sums of the numbers of the turn coordinates of the leaves.** -/
theorem carAt_scan (lens : List ℕ) (m : ℕ) : ∀ (qs : List LInfo) (tb : ℕ), tb ≤ m →
    carAt lens qs (m - tb) =
      ((qs.mapIdx fun i q => carOpt lens m (tb + ((qs.take i).map (leafCnt lens)).sum) q).filterMap id).head?
  | [], _, _ => by simp [carAt]
  | q :: qs, tb, htb => by
      rw [List.mapIdx_cons, carAt]
      have e : (qs.mapIdx fun i q' => carOpt lens m (tb + (((q :: qs).take (i + 1)).map (leafCnt lens)).sum) q') =
          qs.mapIdx fun i q' => carOpt lens m ((tb + leafCnt lens q) + ((qs.take i).map (leafCnt lens)).sum) q' := by
        congr 1; funext i q'; rw [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
      rw [e]
      by_cases hm : m - tb < leafCnt lens q
      · have hc : carOpt lens m (tb + (([] : List LInfo).map (leafCnt lens)).sum) q = some (leafCarAt lens q (m - tb)) := by
          unfold carOpt; rw [if_pos (by simp; omega)]; simp
        simp only [List.take_zero] at hc ⊢
        rw [if_pos hm, List.filterMap_cons, hc]
        rfl
      · have hc : carOpt lens m (tb + (([] : List LInfo).map (leafCnt lens)).sum) q = none := by
          unfold carOpt; rw [if_neg (by simp; omega)]
        simp only [List.take_zero] at hc ⊢
        rw [if_neg hm, List.filterMap_cons, hc]
        have h2 := carAt_scan lens m qs (tb + leafCnt lens q) (by omega)
        rw [show m - tb - leafCnt lens q = m - (tb + leafCnt lens q) by omega, h2]
        rfl

theorem carAt_scan_zero (lens : List ℕ) (qs : List LInfo) (m : ℕ) :
    carAt lens qs m = ((qs.mapIdx fun i q => carOpt lens m (((qs.take i).map (leafCnt lens)).sum) q).filterMap id).head? := by
  have := carAt_scan lens m qs 0 (Nat.zero_le _)
  simpa using this

end Scan

/-! ## Programs of the carrier -/

section ScanP

variable {W : Type} {eW : BitEncoding W} (q : Program W LInfo eW LIB) (lens : Program W (List ℕ) eW LNB)

/-- The tag of the token of a leaf. -/
abbrev qTag : Program W ℕ eW NB := (projectFirst NB _).comp (qT q)
/-- The word of the first port of the token of a leaf. -/
abbrev qW1 : Program W ℕ eW NB :=
  (projectFirst NB BB).comp ((projectFirst _ _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (qT q))))
/-- The length of the first port of a leaf. -/
abbrev qLen : Program W ℕ eW NB := getDP (qW1 q) lens 0

/-- **The number of the turn coordinates of a leaf, as a program.** -/
def leafCntP : Program W ℕ eW NB :=
  ifProgram (isNatProgram (qTag q) 4) (addP (qLen q lens) (qLen q lens))
    (ifProgram (isNatProgram (qTag q) 5) (addP (qLen q lens) (qLen q lens))
      (ifProgram (isNatProgram (qTag q) 2) (natProgram 1) (natProgram 0)))

theorem leafCntP_run (w : W) : (leafCntP q lens).run w = leafCnt (lens.run w) (q.run w) := by
  unfold leafCntP leafCnt
  simp only [ifProgram_run, isNatProgram_run, addP_run, getDP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, natProgram_run]
  by_cases h4 : (q.run w).2.1.1 = 4 <;> by_cases h5 : (q.run w).2.1.1 = 5 <;> by_cases h2 : (q.run w).2.1.1 = 2 <;>
    simp_all

variable (k : Program W ℕ eW NB)

/-- **The carrier of the turn coordinate `k` of a leaf, as a program.** -/
def leafCarAtP : Program W (ℕ × ℕ) eW NNB :=
  (qO q).fanout
    (ifProgram (isNatProgram (qTag q) 4)
      (ifProgram (ltP k (qLen q lens)) k (subP (subP (addP (qLen q lens) (qLen q lens)) (natProgram 1)) k))
      (ifProgram (isNatProgram (qTag q) 5)
        (ifProgram (ltP k (qLen q lens)) (subP (subP (qLen q lens) (natProgram 1)) k) (subP k (qLen q lens)))
        (qLen q lens)))

theorem leafCarAtP_run (w : W) : (leafCarAtP q lens k).run w = leafCarAt (lens.run w) (q.run w) (k.run w) := by
  unfold leafCarAtP leafCarAt
  simp only [Program.fanout_run, ifProgram_run, isNatProgram_run, ltP_run, subP_run, addP_run, getDP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, natProgram_run]
  by_cases h4 : (q.run w).2.1.1 = 4 <;> by_cases h5 : (q.run w).2.1.1 = 5 <;> simp_all <;> split_ifs <;> simp_all

end ScanP

section CarP

variable {Z : Type} {eZ : BitEncoding Z} (leaves : Program Z (List LInfo) eZ (listBitEncoding LIB))
  (lens : Program Z (List ℕ) eZ LNB) (m : Program Z ℕ eZ NB)

/-- **The carrier of the turn index, as a program**, from the leaves with their tokens, the lengths of the words and the
turn index. -/
def carScanP : Program Z (Option (ℕ × ℕ)) eZ (optionBitEncoding NNB) :=
  let e : Program ((ℕ × LInfo) × Z) (ℕ × LInfo) (prodBitEncoding (prodBitEncoding NB LIB) eZ) (prodBitEncoding NB LIB) :=
    entProgram _
  let i := (projectFirst NB LIB).comp e
  let q := (projectSecond NB LIB).comp e
  let ln := inProgram lens
  let mm := inProgram m
  let tb : Program _ ℕ _ NB := sumP (mapWithProgram (takeP i (inProgram leaves)) (leafCntP (entProgram LIB) (inProgram ln)))
  firstSomeE (mapWithProgram (enumProgram leaves)
    (ifProgram (andP (leP tb mm) (ltP mm (addP tb (leafCntP q ln))))
      ((optionSome NNB).comp (leafCarAtP q ln (subP mm tb))) (constant _ _ none)))

theorem carScanP_run (z : Z) : (carScanP leaves lens m).run z = carAt (lens.run z) (leaves.run z) (m.run z) := by
  rw [carAt_scan_zero]
  simp only [carScanP, firstSomeE_run, mapWithProgram_run, enumProgram_run, ifProgram_run, andP_run, leP_run, ltP_run,
    addP_run, subP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    sumP_run, takeP_run, leafCntP_run, leafCarAtP_run, optionSome_run, constant_run]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, carOpt, Bool.and_eq_true, decide_eq_true_eq]

end CarP


/-! ## The name at a turn index as a program -/

section Route

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The slot width of the expansion. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))
/-- The input of the program: an input, a turn index and a tuple. -/
local notation "𝐉𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐬𝐰))

/-- The number of the image of a slot under the list of a value, among the label codes. -/
def hidOut (p : 𝔊 × 𝐆𝐒) : Fin 𝐝 :=
  ⟨((listHom (concHτ X).act (concHτ X).mul p.1) p.2).2.val % 𝐝, Nat.mod_lt _ (Fin.pos (𝐜𝐨𝐝𝐞 1))⟩

variable (KDP : Program (Input D) (List (Fin ((𝐓𝐃).letters + 1))) (InputBits D) (kindListBits (𝐓𝐃).letters))
  (x₀ : 𝐒𝐥)

/-- The input of the program. -/
abbrev hxP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Input D) 𝐉𝐁 (InputBits D) :=
  (projectFirst _ NB).comp (projectFirst _ _)
/-- The turn index of the program. -/
abbrev hmP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) ℕ 𝐉𝐁 NB := (projectSecond (InputBits D) NB).comp (projectFirst _ _)
/-- The tuple of the program. -/
abbrev hzP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (List (Fin 𝐬𝐰)) 𝐉𝐁 (listBitEncoding (finBitEncoding 𝐬𝐰)) :=
  projectSecond _ _

/-- The codes named by the tuple, as a program. -/
def plusHidYP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (List (Fin 𝐝)) 𝐉𝐁 (listBitEncoding (finBitEncoding 𝐝)) :=
  (routeCodesProgram (𝐂𝐋) (𝐜𝐨𝐝𝐞) KDP).comp ((hxP X).fanout (hzP X))

/-- The full context at the record of the outcome and the codes of the tuple, as a program. -/
def plusHidFcP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (FC (Equiv.Perm (ClassVariant D DL DR C)) 𝔊) 𝐉𝐁
    (fcB (Equiv.Perm (ClassVariant D DL DR C)) 𝔊) :=
  (plusFullCtxP X S).comp ((hxP X).fanout (plusHidYP X KDP))

/-- The carrier of the turn index, as a program. -/
def plusHidCarP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Option (ℕ × ℕ)) 𝐉𝐁 (optionBitEncoding NNB) :=
  carScanP (leafInfoP (cToks (sDC (fSr (plusHidFcP X S KDP)))))
    ((projectFirst LNB _).comp ((projectSecond programBits _).comp (sDC (fSr (plusHidFcP X S KDP))))) (hmP X)

/-- The search for the normalised start of the run through a carrier, as a program. -/
def plusHidSwP : Program ((ℕ × ℕ) × ((Input D × ℕ) × List (Fin 𝐬𝐰))) (Option ((ℕ × ℕ) × List SSC))
    (prodBitEncoding NNB 𝐉𝐁) (optionBitEncoding WCB) :=
  optCaseE (letterWalkS (P := plusDataKit X (routeBlocks X) (routeBanks X)) (inProgram (fSr (plusHidFcP X S KDP)))
      (entProgram NNB))
    (normStartS (inProgram (inProgram (fSr (plusHidFcP X S KDP)))) (entProgram WCB)) (constant _ _ none)

/-- The name from a chain from a start, as a program. -/
def plusHidOutP : Program (((ℕ × ℕ) × List SSC) × ((ℕ × ℕ) × ((Input D × ℕ) × List (Fin 𝐬𝐰)))) (Fin 𝐝)
    (prodBitEncoding WCB (prodBitEncoding NNB 𝐉𝐁)) (finBitEncoding 𝐝) :=
  let w2 : Program (((ℕ × ℕ) × List SSC) × ((ℕ × ℕ) × ((Input D × ℕ) × List (Fin 𝐬𝐰)))) ((ℕ × ℕ) × List SSC)
    (prodBitEncoding WCB (prodBitEncoding NNB 𝐉𝐁)) WCB := entProgram _
  let vP := startLabelS (inProgram (inProgram (fSr (plusHidFcP X S KDP)))) ((projectFirst NNB _).comp w2)
  let gP := startValP (concTL X) (concHτ X) (datumLetterOfP X) (datumLetterOfP_run X) ((projectSecond NNB _).comp w2)
    (inProgram (inProgram (plusHidFcP X S KDP)))
  let kindP := getDP vP (inProgram (inProgram (KDP.comp (hxP X)))) 0
  let codeP := getDP vP (inProgram (inProgram (plusHidYP X KDP))) (𝐜𝐨𝐝𝐞 1)
  let slotP := (ofFiniteDomain (prodBitEncoding (finBitEncoding _) (prodBitEncoding (finBitEncoding 𝐝) (finTypeBits 𝐒𝐥)))
    (finTypeBits 𝐆𝐒) (plusReaderSlot X)).comp (kindP.fanout (codeP.fanout (constant _ _ x₀)))
  (ofFiniteDomain (prodBitEncoding (valB 𝔊) (finTypeBits 𝐆𝐒)) (finBitEncoding 𝐝) (hidOut X)).comp (gP.fanout slotP)

/-- **The name of the run at a turn index, as a program** (Lemma 14.55 (b)): from the codes of the tuple, the full
context at the record of the outcome, the carrier of the turn index, the search for the normalised start of the run
through the carrier, the value of the chain from the start and the slot of the code of its variable at its kind. -/
def plusHidP : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Fin 𝐝) 𝐉𝐁 (finBitEncoding 𝐝) :=
  optCaseE (plusHidCarP X S KDP) (optCaseE (plusHidSwP X S KDP) (plusHidOutP X S KDP x₀)
    (constant _ _ ⟨0, Fin.pos (𝐜𝐨𝐝𝐞 1)⟩)) (constant _ _ (𝐜𝐨𝐝𝐞 1))

section Runs

variable {X S KDP x₀} {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
  {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps))
  (hKD : KDP.run x = List.ofFn fun j : Fin ps.length =>
    ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex)
  (words : List GroupWordNode)
  {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
    (CExpr.selectOf 𝐗 (runWs X Cp r) hE) j) → Fin 𝐬𝐰}
  (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) hE words z)

set_option maxHeartbeats 8000000 in
include hKD hz in
theorem plusHidYP_run (m : ℕ) :
    (plusHidYP X KDP).run ((x, m), List.ofFn z) = List.ofFn (plusCodes (runWs X Cp r) hE z) := by
  unfold plusHidYP
  rw [Program.comp_run, Program.fanout_run]
  exact plusCodesP_run KDP x hKD hz

set_option maxHeartbeats 8000000 in
include h hKD hz in
theorem plusHidFcP_run (m : ℕ) : (plusHidFcP X S KDP).run ((x, m), List.ofFn z) =
    Record.fullCtx 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r (List.ofFn (plusCodes (runWs X Cp r) hE z)) := by
  have e := Program.comp_run (plusFullCtxP X S) ((hxP X).fanout (plusHidYP X KDP)) ((x, m), List.ofFn z)
  have hx : (hxP X).run ((x, m), List.ofFn z) = x := rfl
  rw [Program.fanout_run, plusHidYP_run hE hKD words hz, hx, plusFullCtxP_run X S h] at e
  rw [show plusHidFcP X S KDP = (plusFullCtxP X S).comp ((hxP X).fanout (plusHidYP X KDP)) from rfl]
  exact e

set_option maxHeartbeats 8000000 in
include h hKD hz in
theorem plusHidSr_run (m : ℕ) : (fSr (plusHidFcP X S KDP)).run ((x, m), List.ofFn z) = Record.srCtx 𝐂 𝐊 r := by
  rw [Program.comp_run, Program.comp_run, plusHidFcP_run h hE hKD words hz m]
  rfl

set_option maxHeartbeats 8000000 in
include h hKD hz in
theorem plusHidCarP_run (m : ℕ) : (plusHidCarP X S KDP).run ((x, m), List.ofFn z) = plusHidCarR X Cp r m := by
  have hs := plusHidSr_run h hE hKD words hz m
  have e : (plusHidCarP X S KDP).run ((x, m), List.ofFn z) =
      carAt ((fSr (plusHidFcP X S KDP)).run ((x, m), List.ofFn z)).2.1.2.1
        ((leafInfoP (cToks (sDC (fSr (plusHidFcP X S KDP))))).run ((x, m), List.ofFn z)) m := by
    unfold plusHidCarP
    rw [carScanP_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run]
    rfl
  have ht : (cToks (sDC (fSr (plusHidFcP X S KDP)))).run ((x, m), List.ofFn z) = (runText X Cp r).tokens := by
    rw [Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, hs]
    rfl
  rw [e, leafInfoP_run _ (runText X Cp r) _ ht, hs]
  rfl

set_option maxHeartbeats 8000000 in
include h hKD hz in
theorem plusHidSwP_run (m : ℕ) (x₁ : ℕ × ℕ) :
    (plusHidSwP X S KDP).run (x₁, ((x, m), List.ofFn z)) = (plusHidSW X Cp r x₁).map chainCode := by
  have hs := plusHidSr_run h hE hKD words hz m
  unfold plusHidSwP plusHidSW
  rw [optCaseE_run, letterWalkS_record 𝐂 𝐊 r _ _ _ (by rw [inProgram_run]; exact hs)]
  rw [entProgram_run]
  cases hw : Record.letterWalk 𝐂 𝐊 r x₁ with
  | none => rfl
  | some w =>
      simp only [Option.map_some, Option.bind_some]
      exact normStartS_record 𝐂 𝐊 r _ _ _ (by rw [inProgram_run, inProgram_run]; exact hs) w rfl

set_option maxHeartbeats 8000000 in
include h hKD hz in
theorem plusHidOutP_run (m : ℕ) (x₁ x₀' : ℕ × ℕ) (steps : List StartStep) :
    (plusHidOutP X S KDP x₀).run (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z))) =
      hidOut X (Record.startVal 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r (List.ofFn (plusCodes (runWs X Cp r) hE z)) steps,
        plusReaderSlot X ((KDP.run x).getD (Record.startLabel 𝐂 𝐊 r x₀') 0,
          (List.ofFn (plusCodes (runWs X Cp r) hE z)).getD (Record.startLabel 𝐂 𝐊 r x₀') (𝐜𝐨𝐝𝐞 1), x₀)) := by
  have hs := plusHidSr_run h hE hKD words hz m
  have hfc := plusHidFcP_run h hE hKD words hz m
  have hy := plusHidYP_run hE hKD words hz m
  have hv : (startLabelS (inProgram (eA := WCB) (inProgram (eA := NNB) (fSr (plusHidFcP X S KDP))))
      ((projectFirst NNB (listBitEncoding SSCB)).comp (entProgram WCB))).run
        (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z))) = Record.startLabel 𝐂 𝐊 r x₀' := by
    rw [startLabelS_record 𝐂 𝐊 r _ _ _ (by rw [inProgram_run, inProgram_run]; exact hs)]
    rfl
  have hg : (startValP (concTL X) (concHτ X) (datumLetterOfP X) (datumLetterOfP_run X)
      ((projectSecond NNB (listBitEncoding SSCB)).comp (entProgram WCB))
      (inProgram (eA := WCB) (inProgram (eA := NNB) (plusHidFcP X S KDP)))).run (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z))) =
        Record.startVal 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r (List.ofFn (plusCodes (runWs X Cp r) hE z)) steps := by
    rw [startValP_run 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 (datumLetterOfP X) (datumLetterOfP_run X) _ _ _ r _
      ((inProgram_run _ _ _).trans ((inProgram_run _ _ _).trans hfc))]
    exact startValK_eq 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r _ steps
  have e : (plusHidOutP X S KDP x₀).run (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z))) =
      hidOut X ((startValP (concTL X) (concHτ X) (datumLetterOfP X) (datumLetterOfP_run X)
      ((projectSecond NNB (listBitEncoding SSCB)).comp (entProgram WCB))
      (inProgram (eA := WCB) (inProgram (eA := NNB) (plusHidFcP X S KDP)))).run (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z))),
        plusReaderSlot X ((KDP.run x).getD ((startLabelS (inProgram (eA := WCB) (inProgram (eA := NNB) (fSr (plusHidFcP X S KDP))))
          ((projectFirst NNB (listBitEncoding SSCB)).comp (entProgram WCB))).run
            (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z)))) 0,
          ((plusHidYP X KDP).run ((x, m), List.ofFn z)).getD ((startLabelS (inProgram (eA := WCB) (inProgram (eA := NNB)
            (fSr (plusHidFcP X S KDP)))) ((projectFirst NNB (listBitEncoding SSCB)).comp (entProgram WCB))).run
              (chainCode (x₀', steps), (x₁, ((x, m), List.ofFn z)))) (𝐜𝐨𝐝𝐞 1), x₀)) := rfl
  rw [e, hv, hg, hy]

end Runs

set_option maxHeartbeats 8000000 in
/-- **The program computes the name from the search** at an input whose run ends at a closed record with a closed
text, on `Inv`. -/
theorem plusHidP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps))
    (hKD : KDP.run x = List.ofFn fun j : Fin ps.length =>
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex)
    (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf 𝐗 (runWs X Cp r) hE) j) → Fin 𝐬𝐰}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) hE words z) (m : ℕ) :
    (plusHidP X S KDP x₀).run ((x, m), List.ofFn z) =
      plusHidValR X Cp r (List.ofFn (plusCodes (runWs X Cp r) hE z))
        (List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex) x₀ m := by
  unfold plusHidP plusHidValR
  rw [optCaseE_run, plusHidCarP_run h hE hKD words hz m]
  cases hc : plusHidCarR X Cp r m with
  | none => rfl
  | some x₁ =>
      simp only
      rw [optCaseE_run, plusHidSwP_run h hE hKD words hz m x₁]
      cases hw : plusHidSW X Cp r x₁ with
      | none => rfl
      | some w =>
          obtain ⟨x₀', steps⟩ := w
          simp only [Option.map_some]
          rw [plusHidOutP_run h hE hKD words hz m x₁ x₀' steps, hKD]
          rfl

/-- **The name of the run at a turn index of a closed text** (the turn of the chains at the index): the name at the
turn coordinate of the index (`plusDiscTurns_getD_eq`), the code of `1` beyond them. -/
def plusHidM (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) t.E
      (CExpr.selectOf 𝐗 (runWs X Cp r₀) t.hE) j) → Fin 𝐬𝐰) (m : ℕ) : Fin 𝐝 :=
  ((plusDiscTurns (runWs X Cp r₀) t.hE z)[m]?).getD (𝐜𝐨𝐝𝐞 1)

/-- **The name of the run at a turn index from the search** at a closed text and a tuple (`plusHidValR` at the codes of
the tuple and the kinds of the variables): the name of the run at every read turn index (`plusHidR_eq`). -/
def plusHidR (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) t.E
      (CExpr.selectOf 𝐗 (runWs X Cp r₀) t.hE) j) → Fin 𝐬𝐰) (m : ℕ) : Fin 𝐝 :=
  plusHidValR X Cp r₀ (List.ofFn (plusCodes (runWs X Cp r₀) t.hE z))
    (List.ofFn fun j : Fin t.ps.length =>
      ((𝐓𝐋𝐔).liftKindAt 1 t.E (CExpr.selectOf 𝐗 (runWs X Cp r₀) t.hE j)).kindIndex) x₀ m

/-- **The program prints the name from the search at every turn index** (the fact `hhid` of the query of the fold),
on the domain of every closed text of an outcome. -/
theorem plusHidP_hhid
    (hKD : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps)),
        KDP.run x = List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex)
    (words : List GroupWordNode) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ →
      ∀ z, plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z →
        ∀ j, (plusHidP X S KDP x₀).run ((x, j), List.ofFn z) = plusHidR X x₀ r t z j := by
  intro x r t ho z hz j
  obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
  exact plusHidP_run X S KDP x₀ hout t.hE (hKD x r root hout t.hE) words hz j

/-- **The name from the search at a read turn index is the name of the run** (Lemma 14.55 (b)): at a closed text of an
outcome whose runs have one start, on `Inv`. -/
theorem plusHidR_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (hone : PlusOneStart X (runWs X Cp r) (runText X Cp r)) (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) t.E
      (CExpr.selectOf 𝐗 (runWs X Cp r) t.hE) j) → Fin 𝐬𝐰}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) t.hE words z) {m : ℕ} (hok : PlusHidTurnOK X Cp r m) :
    plusHidR X x₀ r t z m = plusHidM X r t z m :=
  plusHidValR_eq S h t.hE hone words hz x₀ hok

variable {M r₂ : ℕ} (hM : 𝐝 ^ M ≤ r₂)
  (jsP : Program (Input D) (List (List ℕ)) (InputBits D) (listBitEncoding (listBitEncoding NB)))
  (hasTextP : Program (Input D) Bool (InputBits D) BB)

/-- **The code of the names at the turn indices of a key with names, as a program**: at an input with a closed text,
the code of the names at the list of the turn indices of the key at the place `i` (`jsP`), for at most `M` indices;
`0` without a closed text. -/
def plusHidLQ : Program ((Input D × ℕ) × List (Fin 𝐬𝐰)) (Fin r₂) 𝐉𝐁 (finBitEncoding r₂) :=
  let xP : Program _ (Input D) 𝐉𝐁 (InputBits D) := (projectFirst _ NB).comp (projectFirst _ _)
  let iP : Program _ ℕ 𝐉𝐁 NB := (projectSecond (InputBits D) NB).comp (projectFirst _ _)
  let zlP : Program _ (List (Fin 𝐬𝐰)) 𝐉𝐁 _ := projectSecond _ _
  let jsI := getDP iP (jsP.comp xP) []
  let names := mapWithProgram jsI ((plusHidP X S KDP x₀).comp
    (((inProgram xP).fanout (entProgram NB)).fanout (inProgram zlP)))
  ifProgram (hasTextP.comp xP) ((finListCodeP (Fin.pos (𝐜𝐨𝐝𝐞 1)) hM).comp names)
    (constant _ _ ⟨0, lt_of_lt_of_le (Nat.pow_pos (Fin.pos (𝐜𝐨𝐝𝐞 1))) hM⟩)


set_option maxHeartbeats 8000000 in
/-- **The program reads the codes of the names at the turn indices of the keys with names** (Lemma 14.36, the field
`hhid` of the query of the fold): on the domain of the fold, at an input whose runs have one start and the turn indices
of whose key at the place `i` are read (`PlusHidTurnOK`), the program prints the code of the names at the turn indices
of the key (`plusTextHidLab` at the names `plusHidM`). -/
theorem plusHidLQ_read (nk : Input D → List (PlusPairKey X)) (hjs : ∀ x, jsP.run x = (nk x).map Prod.snd)
    (hhas : ∀ x, hasTextP.run x = (plusFoldText X S x).isSome)
    (hKD : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps)),
        KDP.run x = List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex)
    (words : List GroupWordNode) (x : Input D) (i : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐬𝐰)
    (hz : plusFoldDom X S words x z)
    (hok : ∀ r t, plusFoldText X S x = some ⟨r, t⟩ → PlusOneStart X (runWs X Cp r) (runText X Cp r) ∧
      ∀ j ∈ ((nk x).getD i ([], [])).2, PlusHidTurnOK X Cp r j) :
    (plusHidLQ X S KDP x₀ hM jsP hasTextP).run ((x, i), List.ofFn z) =
      plusTextHidLab X hM (plusHidM X) (nk x) (plusFoldText X S x) i z := by
  have hjsI : (jsP.run x).getD i [] = ((nk x).getD i ([], [])).2 := by
    rw [hjs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (nk x)[i]? <;> rfl
  simp only [plusHidLQ, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, constant_run, hhas, mapWithProgram_run, inProgram_run, entProgram_run, hjsI]
  have aux : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)), plusFoldText X S x = o →
      ∀ (z : Fin (plusTextArity X o) → Fin 𝐬𝐰), plusTextDom X words o z →
      (∀ r t, o = some ⟨r, t⟩ → PlusOneStart X (runWs X Cp r) (runText X Cp r) ∧
        ∀ j ∈ ((nk x).getD i ([], [])).2, PlusHidTurnOK X Cp r j) →
      (if o.isSome = true then
          (finListCodeP (Fin.pos (𝐜𝐨𝐝𝐞 1)) hM).run (((nk x).getD i ([], [])).2.map fun j =>
            (plusHidP X S KDP x₀).run ((x, j), List.ofFn z))
        else ⟨0, lt_of_lt_of_le (Nat.pow_pos (Fin.pos (𝐜𝐨𝐝𝐞 1))) hM⟩) =
        plusTextHidLab X hM (plusHidM X) (nk x) o i z := by
    intro o ho z hz hok
    rcases o with _ | ⟨r, t⟩
    · rfl
    · obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      obtain ⟨hone, hturn⟩ := hok r t rfl
      simp only [Option.isSome_some, ite_true]
      have e : (((nk x).getD i ([], [])).2.map fun j => (plusHidP X S KDP x₀).run ((x, j), List.ofFn z)) =
          List.ofFn fun k : Fin ((nk x).getD i ([], [])).2.length =>
            plusHidM X r t z (((nk x).getD i ([], [])).2.get k) := by
        apply List.ext_getElem (by simp)
        intro k h1 h2
        simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem]
        rw [plusHidP_run X S KDP x₀ hout t.hE (hKD x r root hout t.hE) words hz]
        exact plusHidValR_eq S hout t.hE hone words hz x₀ (hturn _ (List.getElem_mem _))
      rw [e]
      simp only [plusTextHidLab, plusHidLab]
      by_cases hj : ((nk x).getD i ([], [])).2.length ≤ M
      · rw [dif_pos hj]
        exact finListCodeP_run _ hM hj _
      · rw [dif_neg hj]
        exact finListCodeP_long _ hM (by rw [List.length_ofFn]; exact hj)
  exact aux (plusFoldText X S x) rfl z hz hok

end Route

end SymPlGH.Paper.Section14Record
