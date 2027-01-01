module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumSpec
public import SymPlGH.Decision.Compile.Bal.OddCol.SumEx
public import SymPlGH.Decision.Compile.Bal.OddCol.DecQueries
public import SymPlGH.Decision.Compile.Bal.Graded.SupplyT

/-!
# The slots of the completion of a skeleton by the column table and the graded table (Section 44)

Sections 43 and 44 and Theorem 44.4: a skeleton of the odd branch
is completed by the slots of the column part of the column table of the inputs (`colPre`), the decoding slots of the
columns and of the tested word (`decPart`), padded to `N₀` and followed by the slots of the graded table (`tlOf`); the
further identities are the header and the identities of the column part, then the identities of the decoding checks,
of the decoding slots and of the grading part (`exOf`), which do not read the further identities (`SumEx`).

* `slotsAt_colPre`: the completion holds the slots of the column part after the slots of the skeleton, so it has the
  basis columns, the decoding slot and the column slots of the table (`basisOK_tab`, `dec_facts`, `col_facts`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Padded slots -/

section GenSlots

/-- Padding a split slot list keeps both parts in front of the padding. -/
theorem padSlots_split (n N : ℕ) (a b c : List DSlot) :
    padSlots n N (a ++ b) c = [] ++ a ++ (b ++ List.replicate (N - n - (a ++ b).length) DSlot.empty ++ c) := by
  simp [padSlots, List.append_assoc]

end GenSlots

/-! ### The codes of the layout of the column part -/

section GenCodes

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota)

/-- **The codes of the layout of the column part** are carrier codes or codes of the columns. -/
theorem origCodes_colLay (P : ℕ → Prop) (hc_l : ∀ b, P (cL b)) (hcols : ∀ a ∈ T.cols, ∀ c ∈ a.1, P c)
    (f : Shape) (N k : ℕ) : ∀ c ∈ origCodes (colLay T f N k), P c := by
  have hgetD : ∀ q, ∀ c ∈ (T.cols.getD q ([], 0)).1, P c := fun q c hc => by
    by_cases hq : q < T.cols.length
    · rw [List.getD_eq_getElem _ _ hq] at hc
      exact hcols _ (List.getElem_mem hq) c hc
    · rw [List.getD_eq_default _ _ (by omega)] at hc
      exact absurd hc List.not_mem_nil
  have hrow : ∀ dd : RowD, ∀ c ∈ rowCodes cc cL T.cols dd, P c := by
    intro dd c hc
    rcases dd with _ | ab | ya | l
    · exact absurd hc List.not_mem_nil
    · rcases List.mem_append.1 hc with hc | hc
      · exact hgetD _ c hc
      · exact hgetD _ c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hc_l _
      · rcases List.mem_append.1 hc with hc | hc
        · exact hgetD _ c hc
        · rw [List.mem_singleton.1 hc]; exact hc_l _
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
      exact hc_l b
  intro c hc
  simp only [origCodes, List.mem_append, List.mem_flatMap] at hc
  rcases hc with (⟨x, hx, hc⟩ | ⟨a, ha, hc⟩) | ⟨y, hy, hc⟩
  · rcases mem_origGens_colLay T hx with ⟨dd, p, j, hpl, hrows, hj, rfl⟩ | ⟨b, rfl⟩
    · rcases hc with hc | hc
      · exact hgetD _ c hc
      · have hdd : dd ∈ T.rows := hrows ▸ getD_mem_of_lt (Sum.inl ()) hpl
        rw [rowLhs_codes f N k cc cL T.cols dd (fun _ hl => leaf_lt_of_mem_rowDs (hl ▸ hdd))] at hc
        exact hrow dd c hc
    · rcases hc with hc | hc
      · exact absurd hc List.not_mem_nil
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hc_l b
        · rw [List.mem_singleton.1 hc]; exact hc_l _
  · obtain ⟨q, -, rfl⟩ := mem_layColsC ha
    exact hgetD q c hc
  · have hy' : y ∈ litLC cL N k := hy
    simp only [litLC, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl
    · rw [List.mem_singleton.1 hc]; exact hc_l false
    · rw [List.mem_singleton.1 hc]; exact hc_l true

/-- Reading a list at `M + q - M` is reading it at `q`. -/
theorem getD_sub_snd (l : List (List ℕ × FM)) (M q : ℕ) :
    (l.getD (M + q - M) ([], 0)).2 = (l.getD q ([], 0)).2 := by
  rw [Nat.add_sub_cancel_left]

end GenCodes

/-! ### The completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "CT" => CarrierLetters.flatTab RT (LL) hk
local notation "MS" => ([] : List MemC)
local notation "GP" => GradTab.gpartOf T hz F.k N₀ []
local notation "GT" => GradTab.gtlOf T hz F.k []

/-- **The slots of the column part** at a skeleton. -/
abbrev colPre : List DSlot := (CT).colTl s₀.kdim (s₀.trL A₀)

/-- **The layout of the column part** at a skeleton and the grading part of the table. -/
abbrev colLayOf : Cols.ColsLayout := (CT).layAt s₀ (GP)

/-- The values of the column slots. -/
def colVal (i : ℕ) : FM := ((CT).cols.getD (i - (s₀.mats.length + s₀.kdim + 6)) ([], 0)).2

/-- The column slots are stored at the end of the matrices of the extended skeleton. -/
theorem slotsAt_colPre₀ : (s₀.extend (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) []).SlotsAt
    (s₀.extendA A₀ (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀)) s₀.mats.length
    (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) := by
  have h := Shape.slotsAt_extend s₀ A₀ [] (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.add_zero] at h
  exact h

/-- The basis columns of the column part, at the extension by the column part alone. -/
theorem basisOK_colPre : RowsEnc.BasisOK (s := s₀.extend (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) [])
    (A := s₀.extendA A₀ (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀))
    (basIdx s₀.mats.length s₀.kdim) :=
  basisOK_tab (CT) (slotsAt_colPre₀ Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀)

/-- **The decoding slots** of the columns and of the tested word of the column part. -/
def decPart (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) : List DSlot :=
  T.decTl hz hci hF hk (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) (litQ I.cc * litQ I.cc)
    (CT).dec (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀)
    (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀).2.1
    (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀).toRows.2.2.1

/-- **The appended slots of the completion**: the column part and the decoding slots, padded to `N₀`, then the slots
of the graded table. -/
def tlOf (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) : List DSlot :=
  padSlots s₀.mats.length N₀ (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀ ++
    decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) (GT)

/-- **The identities of the decoding and of the grading part** of the completion, computed at the completion
without further identities. -/
def gexOf (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) :
    List (List MTok × List MTok) :=
  T.decEx hz (s₀.extend (tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) []).fillUniv
      F.k N₀ (MS)
      (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀) ++
    decIds (s₀.extend (tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) []).fillUniv
      (s₀.extendA A₀ (tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)) (GP)
      (colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
      (s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀).length)
      (decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF).length ++
    T.gradEx hz (s₀.extend (tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) []).fillUniv
      F.k N₀ (MS)

/-- **The further identities of the completion**: the header and the identities of the column part, then those of
the decoding and of the grading part, then the slot identities of the generators of the plain calculus. -/
def exOf (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) :
    List (List MTok × List MTok) :=
  (CT).exAt s₀ (GP) ++ (gexOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF ++ coverIds s₀ A₀)

variable (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "EX" => exOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀

/-- **The completion holds the slots of the column part** after the slots of the skeleton. -/
theorem slotsAt_colPre (ex : List (List MTok × List MTok)) :
    (s₀.extend (TL) ex).SlotsAt (s₀.extendA A₀ (TL)) s₀.mats.length (CP) := by
  have h := Shape.slotsAt_extend s₀ A₀ [] (CP)
    ((DP) ++ List.replicate (N₀ - s₀.mats.length - ((CP) ++ (DP)).length) DSlot.empty ++ (GT)) ex
  rw [← padSlots_split] at h
  exact h

/-- **The column checks of the completion pass**, and the identities of the column part hold. -/
theorem colPass_completion (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) :
    ColPass I.cc (s₀.extend (TL) (EX)).fillUniv (GP) (LAY) ∧
      ∀ e ∈ (CT).exAt s₀ (GP), (s₀.extend (TL) (EX)).fillUniv.IdOK (s₀.extendA A₀ (TL)) e :=
  colSupply_inputs (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I RT hF hk
    (T.outer_sizes_gpartOf hz F.k N₀ (MS)) hO2 rfl rfl hN (T.outerSlots_gpartOf hz F.k [] N₀ (MS) rfl)
 (gexOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF ++ coverIds s₀ A₀)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (TL) (EX))
local notation "AA" => Shape.extendA s₀ A₀ (TL)
local notation "FC" => BalData.flatCat (extData (tcSymReal Od G₀ e) R D hz (OO))
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z
local notation "WR" => real (gl (woR (tcSymReal Od G₀ e) R D z (OO)) (woD (tcSymReal Od G₀ e) R D z (OO)))

/-- Every original code of the completed layout is the carrier code of a letter. -/
theorem hcs_completion : ∀ c ∈ origCodes (LAY), ∃ x, carrierCode (tcSymReal Od G₀ e) R D z x = c :=
  origCodes_colLay (CT) (fun c => ∃ x, carrierCode (tcSymReal Od G₀ e) R D z x = c)
    (fun b => ⟨.inl b, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 b⟩)
    (fun a ha c hc => by
      rcases carrierCodes_col Od G₀ e R D z Gs gc inp I UB hz hO2 RT ha c hc with rfl | rfl
      · exact ⟨.inl false, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 false⟩
      · exact ⟨.inl true, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 true⟩) _ _ _

/-- Every original generator of the completed layout comes from a cut generator with the same
    opened code lists. -/
theorem hgens_completion :
    ∀ x ∈ origGens (LAY), ∃ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT,
      og.lx.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc x.1 ∧
      og.ly.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc x.2.1 ∧
      Reads (FC) ((SS).mat (AA)) (SS).rows (SS).cols (LTab.tslot (olc x.1) (olc x.2.1) x.2.2) og.φ :=
  cutGens_reads Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk (S := SS)
    (slotsAt_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (EX)) _

/-- Every decoding identity of the completion is a listed further identity. -/
theorem hexDec_completion :
    ∀ x ∈ T.decEx hz (SS) F.k N₀ (MS) (LAY), x ∈ EX := by
  intro x hx
  have hx' := (T.decEx_ex hz s₀ (TL) (EX) F.k N₀ (MS) (LAY)) ▸ hx
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx')))

/-- Every decomposition identity of the completed shape is among its extra identities. -/
theorem hexd_completion :
    ∀ x ∈ decIds (SS) (AA) (GP) (LAY) (s₀.mats.length + (CP).length) (DP).length, x ∈ EX := by
  intro x hx
  have hx' := (decIds_ex s₀ (TL) (EX) (AA) (GP) (LAY) (s₀.mats.length + (CP).length) (DP).length) ▸ hx
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx')))

/-- Every grading identity of the completion is a listed further identity. -/
theorem hexGrad_completion : ∀ x ∈ T.gradEx hz (SS) F.k N₀ (MS), x ∈ EX := by
  intro x hx
  have hx' := (T.gradEx_ex hz s₀ (TL) (EX) F.k N₀ (MS)) ▸ hx
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx'))

/-- Every slot identity of the generators of the plain calculus is a listed further identity. -/
theorem hexCov_completion : ∀ x ∈ coverIds s₀ A₀, x ∈ EX :=
  fun _ hx => List.mem_append_right _ (List.mem_append_right _ hx)

/-- The completed shape has literal basis columns. -/
theorem hb_completion : RowsEnc.BasisOK (s := s₀.extend (TL) (EX)) (A := AA) (basIdx s₀.mats.length s₀.kdim) :=
  basisOK_tab (CT) (slotsAt_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (EX))

/-- A list of copies of the code of the first carrier consists of carrier codes. -/
theorem carrierCodes_yw :
    CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 (List.replicate (2 * 2 ^ (I.cc.1 + 1)) ((LL).cL false)) :=
  fun _ hc => Or.inl (List.eq_of_mem_replicate hc)

/-- The decomposition slot of the completed shape has as many columns as the size of the realized
    literal word. -/
theorem hℓc_completion :
    (SS).cols (LAY).1.2.1 = (FC).osz (WR (rnest (CW (LAY).toRows.2.2.1))) := by
  have h1 := (dec_facts (CT) (slotsAt_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
    (EX))).2.1
  have hne : List.replicate (2 * 2 ^ (I.cc.1 + 1)) ((LL).cL false) ≠ [] := by
    simp only [ne_eq, List.replicate_eq_nil_iff]
    positivity
  have h2 := ol_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 (carrierCodes_yw Od G₀ e R D z Gs gc inp I UB hz hO2)
  have h3 := toRows_colLay (CT) (f := s₀.withOuter (GP).outer) (N := s₀.mats.length) (k := s₀.kdim)
  refine h1.trans ?_
  refine (congrArg (szL (FC).dim) (olc_of_ne hne)).symm.trans ?_
  refine (congrArg (szL (FC).dim) h2).symm.trans ?_
  exact congrArg (fun l => (FC).osz (WR (rnest (CW l)))) h3.symm

/-- The column value at slot `kdim + 6 + q` after the matrices is the flat matrix of the `q`-th
    column of the table. -/
theorem colVal_eq (q : ℕ) :
    colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ (s₀.mats.length + s₀.kdim + 6 + q) =
      ((CT).cols.getD q ([], 0)).2 :=
  getD_sub_snd (CT).cols (s₀.mats.length + s₀.kdim + 6) q

/-- The slot of column `q` in the extended skeleton has the size of its opened word, one column and
    its column matrix. -/
theorem hcol_at₁ {q : ℕ} (hq : q < (CT).cols.length) :
    (s₀.extend (TL) (EX)).rows (s₀.mats.length + (s₀.extend (TL) (EX)).kdim + 6 + q) =
        szL (FC).dim (olc ((CT).cols.getD q ([], 0)).1) ∧
      (s₀.extend (TL) (EX)).cols (s₀.mats.length + (s₀.extend (TL) (EX)).kdim + 6 + q) = 1 ∧
      (s₀.extend (TL) (EX)).mat (AA) (s₀.mats.length + (s₀.extend (TL) (EX)).kdim + 6 + q) =
        ((CT).cols.getD q ([], 0)).2 :=
  col_facts (CT) (slotsAt_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (EX)) hq

/-- The size of the realized word of a column is the size of its opened list. -/
theorem osz_col (q : ℕ) :
    (FC).osz (WR (rnest (CW ((CT).cols.getD q ([], 0)).1))) = szL (FC).dim (olc ((CT).cols.getD q ([], 0)).1) :=
  congrArg (szL (FC).dim) (ol_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2
    (carrierCodes_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT q))

/-- The slot of column `q` has the size of its realized word, one column and its column value. -/
theorem hcol_at {q : ℕ} (hq : q < (CT).cols.length) :
    (SS).rows (s₀.mats.length + s₀.kdim + 6 + q) = (FC).osz (WR (rnest (CW ((CT).cols.getD q ([], 0)).1))) ∧
      (SS).cols (s₀.mats.length + s₀.kdim + 6 + q) = 1 ∧
      (SS).mat (AA) (s₀.mats.length + s₀.kdim + 6 + q) =
        colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ (s₀.mats.length + s₀.kdim + 6 + q) :=
  have h := hcol_at₁ Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hq
  ⟨h.1.trans (osz_col Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk q).symm, h.2.1,
    h.2.2.trans (colVal_eq Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ q).symm⟩

/-- Every column slot of the completed layout has the size of its realized word, one column, and
    the column value as matrix. -/
theorem hcol_completion : ∀ y ∈ (LAY).2.1, (SS).rows y.1 = (FC).osz (WR (rnest (CW y.2))) ∧
    (SS).cols y.1 = 1 ∧ (SS).mat (AA) y.1 = colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ y.1 := by
  intro y hy
  have hy' : y ∈ layColsC s₀.mats.length s₀.kdim (CT).cols := hy
  obtain ⟨q, hq, rfl⟩ := mem_layColsC hy'
  exact hcol_at Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hq

/-- The decomposition slot of the completed shape has `q²` rows, with `q` the literal count. -/
theorem hℓr_completion : (SS).rows (LAY).1.2.1 = litQ I.cc * litQ I.cc :=
  (dec_facts (CT) (slotsAt_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (EX))).1

/-- The decomposition slot of the completed shape holds the decoding matrix of the column table. -/
theorem hℓm_completion : (SS).mat (AA) (LAY).1.2.1 = (CT).dec :=
  (dec_facts (CT) (slotsAt_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF (EX))).2.2

/-- Every code of every column of the completed layout is the carrier code of a letter. -/
theorem hcw_completion : ∀ y ∈ (LAY).2.1, ∀ c ∈ y.2, ∃ x, carrierCode (tcSymReal Od G₀ e) R D z x = c := by
  intro y hy c hc
  have hy' : y ∈ layColsC s₀.mats.length s₀.kdim (CT).cols := hy
  obtain ⟨q, -, rfl⟩ := mem_layColsC hy'
  rcases carrierCodes_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT q c hc with rfl | rfl
  · exact ⟨.inl false, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 false⟩
  · exact ⟨.inl true, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 true⟩

/-- Every code of the row words of the completed layout is the carrier code of a letter. -/
theorem hcy_completion : ∀ c ∈ (LAY).toRows.2.2.1, ∃ x, carrierCode (tcSymReal Od G₀ e) R D z x = c := by
  intro c hc
  have hc' : c ∈ List.replicate (2 * 2 ^ (I.cc.1 + 1)) ((LL).cL false) :=
    (toRows_colLay (CT) (f := s₀.withOuter (GP).outer) (N := s₀.mats.length) (k := s₀.kdim)) ▸ hc
  rw [List.eq_of_mem_replicate hc']
  exact ⟨.inl false, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 false⟩

/-- **The decoding checks of the completion pass** (for Theorem 44.4). -/
theorem decOK_completion
    (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hT : T.Fits) (hv0 : ∀ i, T.inp.v (hci.ιc (.inr (i, i))) = [])
    (hvan : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest og.lx)).length - 1 → q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest og.ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 →
      GradRd.tildeI T.br i k p q
        (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (OO))) og.φ) = 0)
    (hl : (SS).layout Cols.ColsLayout = some (LAY)) (hbr : (GP).brg ≠ [])
    (hlenA : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ prm.2.2.2.1) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ prm.2.2.2.1) :
    decOK (SS) (fillReq (SS) (GP)) (LAY) = true := by
  rw [T.fillReq_gpartOf hz (SS) F.k N₀]
  have hqp := T.queries_decEntsLay hz [] hN (EX) [] hF hk hT hci rfl rfl
    (hcw_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
    (hcy_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀) hlenA
  refine T.decOK_slots hz hN (EX) (reqTable (SS) (GP)) hF hk hT hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)
    (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀)
    (hcs_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀)
    (hgens_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) hv0 hvan
    (fun _ ht _ hm => List.mem_map_of_mem ?_) ?_
    (hb_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) rfl rfl rfl rfl
    (hℓr_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (hℓc_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (hℓm_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF)
    (hcol_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF) ?_ ?_
  · have h := mem_reqList_ansTests hl hbr ht hm
    rwa [T.reqList_mems hz _ F.k N₀] at h
  · rw [T.decEx_mems hz _ F.k N₀]
    exact hexDec_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  · rw [T.decIds_mems hz _ _ F.k N₀]
    exact hexd_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
  · rw [T.decEntsLay_mems hz _ F.k N₀]
    exact hqp

/-- **The grading part with its requests passes its test at the completion.** -/
theorem gpOK_completion
    (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hT : T.Fits) :
    gpOK (SS) (fillReq (SS) (GP)) = true := by
  rw [T.fillReq_gpartOf hz (SS) F.k N₀]
  refine T.gpOK_gpart hz hN (EX) (reqTable (SS) (GP)) hF hk hT (fun m hm => List.mem_map_of_mem ?_) ?_
  · rwa [T.reqList_mems hz _ F.k N₀] at hm
  · rw [T.gradEx_mems hz _ F.k N₀]
    exact hexGrad_completion Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
