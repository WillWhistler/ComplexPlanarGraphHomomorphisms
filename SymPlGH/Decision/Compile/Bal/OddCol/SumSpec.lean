module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumGens
public import SymPlGH.Decision.Compile.Bal.OddCol.ColSupply
public import SymPlGH.Decision.Compile.Bal.OddCol.ColInputs

/-!
# The original generators of the decoding read the coefficients of the column table (Section 44)

Sections 43 and 44 and Theorem 44.4: every term of every row of the column
table of the inputs has its original generator (`ogAt`) from the carrier word of the codes of its column to the
carrier word of the codes of its row, reading the coefficient of the term (`ogAt_spec`); the images of the cups of
the carriers read the image slots. At a shape holding the slots of the column part, every original generator of the
layout of the column part is read by one of the original generators of the decoding (`cutGens_reads`).

* `rowLhs_codes`: the codes of the left side of a row of the layout are the codes of the row (by `oddLeafD_codes`);
* `ol_carrierWord`: the word of carrier letters of a list of carrier codes reads that list.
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

/-! ### The codes of the rows -/

section Codes

/-- The code list of a laid-out column is the code list of the column. -/
theorem layColsC_getD_snd (N k : ℕ) (cols : List (List ℕ × FM)) (a : ℕ) :
    ((layColsC N k cols).getD a (0, [])).2 = (cols.getD a ([], 0)).1 := by
  unfold layColsC
  by_cases ha : a < cols.length
  · rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ ha]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- **The codes of the left side of a row of the layout are the codes of the row.** -/
theorem rowLhs_codes (s : Shape) (N k : ℕ) (cc : CycCode) [NeZero cc.2.2.1] (cL : Bool → ℕ)
    (cols : List (List ℕ × FM)) : ∀ dd : RowD, (∀ l, dd = .inr (.inr (.inr l)) → l < (oddLeafD cc).length) →
      (rowLhs s N k cc cL cols dd).2 = rowCodes cc cL cols dd
  | .inl _, _ => rfl
  | .inr (.inl ab), _ => by
    simp only [rowLhs, rowCodes, layColsC_getD_snd]
  | .inr (.inr (.inl ya)), _ => by
    rcases ya with ⟨y, a⟩
    cases y <;> simp only [rowLhs, rowCodes, layColsC_getD_snd] <;> rfl
  | .inr (.inr (.inr l)), hl => by
    simp only [rowLhs, rowCodes]
    rw [oddLeafD_codes (hl l rfl), litCodes_litLC]

end Codes

/-! ### The layout of the column part -/

section GenLay

/-- A leaf row description in `rowDs nc nL` has index below `nL`. -/
theorem leaf_lt_of_mem_rowDs {nc nL l : ℕ} (h : (Sum.inr (Sum.inr (Sum.inr l)) : RowD) ∈ rowDs nc nL) :
    l < nL := by
  simpa [rowDs] using h

/-- An in-range lookup in a list gives a member of the list. -/
theorem getD_mem_of_lt {α : Type} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} {r : FlatCat d} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota)

/-- **The original generators of the layout of the column part**: the terms of the rows, at the coefficient slots,
and the images of the cups of the carriers, at the image slots. -/
theorem mem_origGens_colLay {f : Shape} {N k : ℕ} {x : List ℕ × List ℕ × ℕ}
    (hx : x ∈ origGens (colLay T f N k)) :
    (∃ dd p j, p < T.rows.length ∧ T.rows.getD p (Sum.inl ()) = dd ∧ j < T.M ∧
      x = ((T.cols.getD (T.rowT dd j).2 ([], 0)).1, (rowLhs f N k cc cL T.cols dd).2,
        N + (k + 6 + T.cols.length + (p * T.M + j)))) ∨
    ∃ b : Bool, x = ([], [cL b, cL (!b)], N + (k + 4 + b.toNat)) := by
  rcases List.mem_append.1 hx with hx | hx
  · left
    obtain ⟨rr, hrr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨tt, htt, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with hat
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨⟨dd, p⟩, hp, rfl⟩ := List.mem_map.1 hrr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 htt
      obtain ⟨⟨col, q⟩, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hq1, hq2⟩ := List.mem_zipIdx' hq
      have hcol : T.cols.getD q ([], 0) = col := (List.getD_eq_getElem _ _ hq1).trans hq2.symm
      obtain ⟨hpl, hp2⟩ := List.mem_zipIdx' hp
      have hrows : T.rows.getD p (Sum.inl ()) = dd := (List.getD_eq_getElem _ _ hpl).trans hp2.symm
      dsimp only at hat
      have hqe : q = (T.rowT dd j).2 := by omega
      subst hqe hcol
      refine ⟨dd, p, j, hpl, hrows, List.mem_range.1 hj, Prod.ext rfl (Prod.ext rfl ?_)⟩
      show T.cBase N k + p * T.M + j = N + (k + 6 + T.cols.length + (p * T.M + j))
      simp only [FlatTab.cBase]
      omega
    · exact absurd hx List.not_mem_nil
  · right
    have hx' : x ∈ [(litCodes (litLC cL N k) [], litCodes (litLC cL N k) [0, 1], N + k + 4),
        (litCodes (litLC cL N k) [], litCodes (litLC cL N k) [1, 0], N + k + 5)] := hx
    rcases List.mem_cons.1 hx' with rfl | hx'
    · refine ⟨false, ?_⟩
      rw [show litCodes (litLC cL N k) [0, 1] = [cL false, cL true] from litCodes_litLC cL N k [false, true]]
      simp [Nat.add_assoc, litCodes]
    · rcases List.mem_singleton.1 hx' with rfl
      refine ⟨true, ?_⟩
      rw [show litCodes (litLC cL N k) [1, 0] = [cL true, cL false] from litCodes_litLC cL N k [true, false]]
      simp [Nat.add_assoc, litCodes]

/-- The image slots of the cups lie within the column slots. -/
theorem colTl_img_len_gen (k : ℕ) (t : ℕ → ℂ) (b : Bool) : k + 4 + b.toNat < (T.colTl k t).length := by
  rw [T.length_colTl]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The coefficient slots of the rows lie within the column slots. -/
theorem colTl_coef_len_gen (k : ℕ) (t : ℕ → ℂ) {p j : ℕ} (hpl : p < T.rows.length) (hj : j < T.M) :
    k + 6 + T.cols.length + (p * T.M + j) < (T.colTl k t).length := by
  have := T.mul_add_lt hpl hj
  rw [T.length_colTl]
  omega

/-- The image slot of a cup holds the cup matrix with the size of its two literals. -/
theorem colTl_img_eq_gen (k : ℕ) (t : ℕ → ℂ) (b : Bool) {y : List ℕ} (hy : y = [cL b, cL (!b)]) {u' : ℕ}
    (hu : r.dim r.u = u') {m : FM} (hm : m = T.cup b) :
    (T.colTl k t).getD (k + 4 + b.toNat) DSlot.empty = (szL r.dim (olc y), u', none, m) := by
  subst hy hu hm
  rw [T.colTl_img k t b, olc_of_ne (List.cons_ne_nil _ _)]
  rfl

/-- The coefficient slot of a row term holds its term matrix with the sizes of its row and column. -/
theorem colTl_coef_eq_gen (k : ℕ) (t : ℕ → ℂ) {p j : ℕ} {dd : RowD} (hpl : p < T.rows.length)
    (hrows : T.rows.getD p (Sum.inl ()) = dd) (hj : j < T.M) {ly : List ℕ} (hly : ly = rowCodes cc cL T.cols dd)
    {m : FM} (hm : m = (T.rowT dd j).1) :
    (T.colTl k t).getD (k + 6 + T.cols.length + (p * T.M + j)) DSlot.empty =
      (szL r.dim (olc ly), szL r.dim (olc (T.cols.getD (T.rowT dd j).2 ([], 0)).1), none, m) := by
  subst hly hm hrows
  rw [T.colTl_coef k t hpl hj]
  rfl

end GenLay

/-! ### The generators read the terms -/

section Spec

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

local notation "OO" => natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))
local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "FC" => BalData.flatCat (extData (tcSymReal Od G₀ e) R D hz (OO))
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z
local notation "WR" => real (gl (woR (tcSymReal Od G₀ e) R D z (OO)) (woD (tcSymReal Od G₀ e) R D z (OO)))

/-- **A generator reads a term of a row with codes `l`**: its source is the carrier word of the codes of the column
of the term, its target the carrier word of `l`, and its flat reading is the coefficient of the term. -/
def OgSpec (l : List ℕ) (og : OrigGen (tcSymReal Od G₀ e) R D z (OO)) (t : FM × ℕ) : Prop :=
  og.lx = CW (((LL).colsOf RT).getD t.2 ([], 0)).1 ∧ og.ly = CW l ∧ (FC).read og.φ = t.1

/-- The zero original generator meets its specification at every code list. -/
theorem ogZero_spec (l : List ℕ) :
    OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT l (ogZero Od G₀ e R D z Gs gc inp I UB [] l) (0, 0) :=
  ⟨rfl, rfl, (FC).read_zero⟩

/-- **The generator of a map from a representative reads its term.** -/
theorem ogMap_spec (a : Fin RT.reps.length) {W : List Bool} (f : I.D.wordObj (RT.reps.get a).2.wd ⟶ I.D.wordObj W)
    (l : List ℕ) (hl : l = (LL).codes W) :
    OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT l (ogMap Od G₀ e R D z Gs gc inp I UB hz hO2 f)
      ((LL).readMap f, a.1 + 1) := by
  subst hl
  exact ⟨(congrArg (fun p : List ℕ × FM => CW p.1) ((LL).colsOf_succ RT a)).symm, rfl,
    read_eqToHom_conj _ (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 _).symm
      (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 W).symm ((LL).wordHom f)⟩

/-- The leaf original generators meet their specifications. -/
theorem ogLeaf_spec (ρ : Option (OddLeafRow I.cc)) (j : ℕ) :
    OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT ((LL).codes (leafWordD I.cc ρ))
      (ogLeaf Od G₀ e R D z Gs gc inp I UB hz hO2 RT ρ j) ((LL).rowT RT ρ j) :=
  ogLeaf_cases Od G₀ e R D z Gs gc inp I UB hz hO2 RT
    (OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT ((LL).codes (leafWordD I.cc ρ))) ρ
    (ogZero_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT _)
    (fun a _ f hW _ => ogMap_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT a f _ (by rw [hW])) j

/-- The join original generators meet their specifications. -/
theorem ogJoin_spec (a b j : ℕ) :
    OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inl (a, b))))
      (ogJoin Od G₀ e R D z Gs gc inp I UB hz hO2 RT a b j) ((LL).joinT RT a b j) :=
  ogJoin_cases Od G₀ e R D z Gs gc inp I UB hz hO2 RT
    (OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inl (a, b)))))
    a b j (ogZero_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT _)
    (fun a₁ b₁ a' ha hb f _ => ogMap_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT a' f _ (by
      subst ha hb
      simp only [rowCodes, CarrierLetters.colsOf_succ, CarrierLetters.codes, List.map_append]))

/-- The bend original generators meet their specifications. -/
theorem ogBend_spec (y : Bool) (a j : ℕ) :
    OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inr (.inl (y, a)))))
      (ogBend Od G₀ e R D z Gs gc inp I UB hz hO2 RT y a j) ((LL).bendT RT y a j) :=
  ogBend_cases Od G₀ e R D z Gs gc inp I UB hz hO2 RT
    (OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT
      (rowCodes I.cc (LL).cL ((LL).colsOf RT) (.inr (.inr (.inl (y, a)))))) y a j
    (ogZero_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT _)
    (fun a₁ a' ha f _ => ogMap_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT a' f _ (by
      subst ha
      simp only [rowCodes, CarrierLetters.colsOf_succ, CarrierLetters.codes, List.map_cons, List.map_append,
        List.map_nil]
      rfl))

/-- **The generator of every term of every row reads the term.** -/
theorem ogAt_spec (hk : 0 < F.k) : ∀ (dd : RowD) (j : ℕ),
    OgSpec Od G₀ e R D z Gs gc inp I UB hz hO2 RT (rowCodes I.cc (LL).cL ((LL).colsOf RT) dd)
      (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j) (((LL).flatTab RT hk).rowT dd j)
  | .inl _, j => ogLeaf_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT none j
  | .inr (.inl ab), j => ogJoin_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT ab.1 ab.2 j
  | .inr (.inr (.inl ya)), j => ogBend_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT ya.1 ya.2 j
  | .inr (.inr (.inr l)), j => ogLeaf_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT (some (leafRowOf I.cc l)) j

/-! ### The generators read the slots -/

/-- The codes of the two carriers differ. -/
theorem cL_ne : (LL).cL false ≠ (LL).cL true := by
  rw [ofOuter_cL, ofOuter_cL]
  simp

/-- The carrier code of the letter `b` is the literal code `cL b`. -/
theorem carrierCode_cL (b : Bool) : carrierCode (tcSymReal Od G₀ e) R D z (.inl b) = (LL).cL b := by
  rw [ofOuter_cL]
  cases b <;> simp [carrierCode]

/-- A list of codes of the carriers. -/
def CarrierCodes (l : List ℕ) : Prop := ∀ c ∈ l, c = (LL).cL false ∨ c = (LL).cL true

/-- The code list of every sign list consists of carrier codes. -/
theorem carrierCodes_codes (T : List Bool) : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 ((LL).codes T) := by
  intro c hc
  rw [CarrierLetters.codes_eq] at hc
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The codes of every column of the table are carrier codes. -/
theorem carrierCodes_col {a : List ℕ × FM} (ha : a ∈ (LL).colsOf RT) :
    CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 a.1 := by
  rcases CarrierLetters.col_mem RT _ ha with rfl | ⟨r, _, rfl⟩
  · intro c hc
    exact absurd hc List.not_mem_nil
  · exact carrierCodes_codes Od G₀ e R D z Gs gc inp I UB hz hO2 _

/-- The codes of the `q`-th column of the table are carrier codes. -/
theorem carrierCodes_colsOf_getD (q : ℕ) :
    CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 (((LL).colsOf RT).getD q ([], 0)).1 := by
  by_cases hq : q < ((LL).colsOf RT).length
  · rw [List.getD_eq_getElem _ _ hq]
    exact carrierCodes_col Od G₀ e R D z Gs gc inp I UB hz hO2 RT (List.getElem_mem hq)
  · rw [List.getD_eq_default _ _ (by omega)]
    intro c hc
    exact absurd hc List.not_mem_nil

/-- The code list of every row consists of carrier codes. -/
theorem carrierCodes_rowCodes (dd : RowD) :
    CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 (rowCodes I.cc (LL).cL ((LL).colsOf RT) dd) := by
  have hcol := carrierCodes_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT
  rcases dd with _ | ab | ya | l
  · intro c hc
    exact absurd hc List.not_mem_nil
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hcol _ c hc
    · exact hcol _ c hc
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · cases ya.1
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases List.mem_append.1 hc with hc | hc
      · exact hcol _ c hc
      · rw [List.mem_singleton.1 hc]
        cases ya.1
        · exact Or.inr rfl
        · exact Or.inl rfl
  · exact carrierCodes_codes Od G₀ e R D z Gs gc inp I UB hz hO2 _

/-- The codes of the carrier word of a list of carrier codes are its opened list. -/
theorem carrierWord_codes_of {l : List ℕ} (hl : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 l) :
    (CW l).map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc l :=
  carrierWord_codes fun c hc => by
    rcases hl c hc with rfl | rfl
    · exact ⟨.inl false, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 false⟩
    · exact ⟨.inl true, carrierCode_cL Od G₀ e R D z Gs gc inp I UB hz hO2 true⟩

/-- **A list of carrier codes is read by its word of carrier letters.** -/
theorem ol_carrierWord {l : List ℕ} (hl : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 l) :
    (FC).ol (WR (rnest (CW l))) = olc l := by
  have hT : (LL).codes (l.map fun c => decide (c = (LL).cL true)) = l := by
    rw [CarrierLetters.codes_eq, List.map_map]
    refine (List.map_congr_left fun c hc => ?_).trans (List.map_id l)
    rcases hl c hc with rfl | rfl
    · simp [cL_ne Od G₀ e R D z Gs gc inp I UB hz hO2]
    · simp
  refine (congrArg (fun l' => (FC).ol (WR (rnest (CW l')))) hT).symm.trans ?_
  refine (congrArg (FC).ol (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2
    (l.map fun c => decide (c = (LL).cL true)))).trans ?_
  exact ((LL).ol_bw (l.map fun c => decide (c = (LL).cL true))).trans (congrArg olc hT)

/-- The letter list of the realized carrier word of a list of carrier codes is its opened list. -/
theorem ol_word {wd : List (Option (Bool ⊕ Empty))} {l : List ℕ} (h : wd = CW l)
    (hl : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 l) : (FC).ol (WR (rnest wd)) = olc l :=
  (congrArg (fun t => (FC).ol (WR (rnest t))) h).trans (ol_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 hl)

/-- **The reading of a generator with carrier codes is boxed in the sizes of its codes.** -/
theorem boxed_og {og : OrigGen (tcSymReal Od G₀ e) R D z (OO)} {lx ly : List ℕ}
    (hx : og.lx = CW lx) (hy : og.ly = CW ly) (hlx : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 lx)
    (hly : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 ly) :
    Boxed (szL (FC).dim (olc ly)) (szL (FC).dim (olc lx)) ((FC).read og.φ) :=
  (congrArg₂ (fun a b : List ℕ => Boxed (szL (FC).dim b) (szL (FC).dim a) ((FC).read og.φ))
    (ol_word Od G₀ e R D z Gs gc inp I UB hz hO2 hx hlx) (ol_word Od G₀ e R D z Gs gc inp I UB hz hO2 hy hly)).mp
    ((FC).boxed og.φ)

/-- **A generator with carrier codes reads a slot holding its reading.** -/
theorem reads_of_slot {og : OrigGen (tcSymReal Od G₀ e) R D z (OO)} {lx ly : List ℕ}
    (hx : og.lx = CW lx) (hy : og.ly = CW ly) (hlx : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 lx)
    (hly : CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 ly) {S : Shape} {A : ℕ → FM} {k : ℕ}
    (hk : RowsTok.Ev (S.mat A) S.rows S.cols [(0, k, 0)]
      (szL (FC).dim (olc ly), szL (FC).dim (olc lx), (FC).read og.φ)) :
    og.lx.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc lx ∧
      og.ly.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc ly ∧
      Reads (FC) (S.mat A) S.rows S.cols (LTab.tslot (olc lx) (olc ly) k) og.φ := by
  have ox := ol_word Od G₀ e R D z Gs gc inp I UB hz hO2 hx hlx
  have oy := ol_word Od G₀ e R D z Gs gc inp I UB hz hO2 hy hly
  have key := (congrArg₂ (fun a b : List ℕ => RowsTok.Ev (S.mat A) S.rows S.cols [(0, k, 0)]
    (szL (FC).dim a, szL (FC).dim b, (FC).read og.φ)) oy ox).mpr hk
  refine ⟨(congrArg (fun t => t.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z))) hx).trans
      (carrierWord_codes_of Od G₀ e R D z Gs gc inp I UB hz hO2 hlx),
    (congrArg (fun t => t.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z))) hy).trans
      (carrierWord_codes_of Od G₀ e R D z Gs gc inp I UB hz hO2 hly), ?_⟩
  unfold Reads
  exact ⟨ox.symm, oy.symm, key⟩

/-- The reading of the image of the cup of a carrier is the image slot of the table. -/
theorem read_ogCup (hk : 0 < F.k) (b : Bool) :
    (FC).read (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).φ = ((LL).flatTab RT hk).cup b :=
  (read_eqToHom_conj _ (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 []).symm
    (real_rnest_carrierWord Od G₀ e R D z Gs gc inp I UB hz hO2 [b, !b]).symm
    ((LL).wordHom (cupWordOf I.D b))).trans (congrArg (FC).read (cupHom_realCup (LL) b).symm)

/-- The source word of a cup generator is the empty carrier word. -/
theorem ogCup_lx (b : Bool) : (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).lx = CW [] := rfl

/-- The target word of a cup generator is the carrier word of its two literals. -/
theorem ogCup_ly (b : Bool) :
    (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).ly = CW [(LL).cL b, (LL).cL (!b)] := rfl

/-- The image slots of the cups lie within the column slots of the flat table. -/
theorem colTl_img_len (hk : 0 < F.k) (k : ℕ) (t : ℕ → ℂ) (b : Bool) :
    k + 4 + b.toNat < (((LL).flatTab RT hk).colTl k t).length :=
  colTl_img_len_gen ((LL).flatTab RT hk) k t b

/-- The image slot of a cup holds the reading of the cup generator. -/
theorem colTl_img_eq (hk : 0 < F.k) (k : ℕ) (t : ℕ → ℂ) (b : Bool) :
    (((LL).flatTab RT hk).colTl k t).getD (k + 4 + b.toNat) DSlot.empty =
      (szL (FC).dim (olc [(LL).cL b, (LL).cL (!b)]), szL (FC).dim (olc []), none,
        (FC).read (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).φ) :=
  colTl_img_eq_gen ((LL).flatTab RT hk) k t b rfl (szL_unit _).symm
    (read_ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk b)

/-- The single token at the image slot of a cup evaluates to the reading of the cup generator. -/
theorem ogCup_ev (hk : 0 < F.k) {S : Shape} {A : ℕ → FM} {N : ℕ} {t : ℕ → ℂ}
    (hsl : S.SlotsAt A N (((LL).flatTab RT hk).colTl S.kdim t)) (b : Bool) :
    RowsTok.Ev (S.mat A) S.rows S.cols [(0, N + (S.kdim + 4 + b.toNat), 0)]
      (szL (FC).dim (olc [(LL).cL b, (LL).cL (!b)]), szL (FC).dim (olc []),
        (FC).read (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).φ) :=
  ev_slot hsl (colTl_img_len Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk S.kdim t b)
    (colTl_img_eq Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk S.kdim t b)
    (boxed_og Od G₀ e R D z Gs gc inp I UB hz hO2 (og := ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b)
      (ogCup_lx Od G₀ e R D z Gs gc inp I UB hz hO2 b) (ogCup_ly Od G₀ e R D z Gs gc inp I UB hz hO2 b)
      (fun _ hc => absurd hc List.not_mem_nil) (carrierCodes_codes Od G₀ e R D z Gs gc inp I UB hz hO2 [b, !b]))

/-- **The image of the cup of a carrier reads its image slot.** -/
theorem ogCup_reads (hk : 0 < F.k) {S : Shape} {A : ℕ → FM} {N : ℕ} {t : ℕ → ℂ}
    (hsl : S.SlotsAt A N (((LL).flatTab RT hk).colTl S.kdim t)) (b : Bool) :
    (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).lx.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) =
        olc [] ∧
      (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).ly.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) =
        olc [(LL).cL b, (LL).cL (!b)] ∧
      Reads (FC) (S.mat A) S.rows S.cols (LTab.tslot (olc []) (olc [(LL).cL b, (LL).cL (!b)])
        (N + (S.kdim + 4 + b.toNat))) (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).φ :=
  reads_of_slot Od G₀ e R D z Gs gc inp I UB hz hO2 (og := ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b)
    (ogCup_lx Od G₀ e R D z Gs gc inp I UB hz hO2 b) (ogCup_ly Od G₀ e R D z Gs gc inp I UB hz hO2 b)
    (fun _ hc => absurd hc List.not_mem_nil) (carrierCodes_codes Od G₀ e R D z Gs gc inp I UB hz hO2 [b, !b])
    (ogCup_ev Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hsl b)

/-- Every row read by index from the rows of the flat table is a listed row. -/
theorem mem_rows_of_getD (hk : 0 < F.k) {dd : RowD} {p : ℕ} (hpl : p < ((LL).flatTab RT hk).rows.length)
    (hrows : ((LL).flatTab RT hk).rows.getD p (Sum.inl ()) = dd) : dd ∈ ((LL).flatTab RT hk).rows :=
  hrows ▸ getD_mem_of_lt (Sum.inl ()) hpl

/-- The code list of the left side of a listed row is its row code list. -/
theorem rowLhs_codes_tab (hk : 0 < F.k) (f : Shape) (N k : ℕ) {dd : RowD} (hdd : dd ∈ ((LL).flatTab RT hk).rows) :
    (rowLhs f N k I.cc (LL).cL ((LL).colsOf RT) dd).2 = rowCodes I.cc (LL).cL ((LL).colsOf RT) dd :=
  rowLhs_codes f N k I.cc (LL).cL ((LL).colsOf RT) dd (fun _ hl => leaf_lt_of_mem_rowDs (hl ▸ hdd))

/-- Every original generator of a listed row is a cut generator. -/
theorem ogAt_mem (hk : 0 < F.k) {dd : RowD} (hdd : dd ∈ ((LL).flatTab RT hk).rows) {j : ℕ}
    (hj : j < ((LL).flatTab RT hk).M) :
    ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨dd, ?_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
  have e1 : ((LL).flatTab RT hk).rows = rowDs (RT.reps.length + 1) (oddLeafD I.cc).length :=
    congrArg (fun n => rowDs n (oddLeafD I.cc).length) ((LL).length_colsOf RT)
  exact e1 ▸ hdd

/-- The target word of an original generator of a row is the carrier word of its left side. -/
theorem ogAt_ly (hk : 0 < F.k) (f : Shape) (N k : ℕ) {dd : RowD} (hdd : dd ∈ ((LL).flatTab RT hk).rows) (j : ℕ) :
    (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).ly = CW (rowLhs f N k I.cc (LL).cL ((LL).colsOf RT) dd).2 :=
  (ogAt_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk dd j).2.1.trans
    (congrArg CW (rowLhs_codes_tab Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N k hdd).symm)

/-- The left side of every listed row consists of carrier codes. -/
theorem carrierCodes_rowLhs (hk : 0 < F.k) (f : Shape) (N k : ℕ) {dd : RowD} (hdd : dd ∈ ((LL).flatTab RT hk).rows) :
    CarrierCodes Od G₀ e R D z Gs gc inp I UB hz hO2 (rowLhs f N k I.cc (LL).cL ((LL).colsOf RT) dd).2 :=
  fun c hc => carrierCodes_rowCodes Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd c
    ((rowLhs_codes_tab Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N k hdd) ▸ hc)

/-- The coefficient slots of the rows lie within the column slots of the flat table. -/
theorem colTl_coef_len (hk : 0 < F.k) (k : ℕ) (t : ℕ → ℂ) {p j : ℕ} (hpl : p < ((LL).flatTab RT hk).rows.length)
    (hj : j < ((LL).flatTab RT hk).M) :
    k + 6 + ((LL).flatTab RT hk).cols.length + (p * ((LL).flatTab RT hk).M + j) <
      (((LL).flatTab RT hk).colTl k t).length :=
  colTl_coef_len_gen ((LL).flatTab RT hk) k t hpl hj

/-- The coefficient slot of a row term holds the reading of its original generator. -/
theorem colTl_coef_eq (hk : 0 < F.k) (f : Shape) (N k : ℕ) (t : ℕ → ℂ) {dd : RowD} {p j : ℕ}
    (hpl : p < ((LL).flatTab RT hk).rows.length) (hrows : ((LL).flatTab RT hk).rows.getD p (Sum.inl ()) = dd)
    (hj : j < ((LL).flatTab RT hk).M) :
    (((LL).flatTab RT hk).colTl k t).getD (k + 6 + ((LL).flatTab RT hk).cols.length + (p * ((LL).flatTab RT hk).M + j))
        DSlot.empty =
      (szL (FC).dim (olc (rowLhs f N k I.cc (LL).cL ((LL).colsOf RT) dd).2),
        szL (FC).dim (olc (((LL).colsOf RT).getD (((LL).flatTab RT hk).rowT dd j).2 ([], 0)).1), none,
        (FC).read (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).φ) :=
  colTl_coef_eq_gen ((LL).flatTab RT hk) k t hpl hrows hj
    (rowLhs_codes_tab Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N k
      (mem_rows_of_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hpl hrows))
    (ogAt_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk dd j).2.2

/-- The single token at a coefficient slot evaluates to the reading of the original generator. -/
theorem coef_ev (hk : 0 < F.k) {S : Shape} {A : ℕ → FM} {N : ℕ} {t : ℕ → ℂ}
    (hsl : S.SlotsAt A N (((LL).flatTab RT hk).colTl S.kdim t)) (f : Shape) {dd : RowD} {p j : ℕ}
    (hpl : p < ((LL).flatTab RT hk).rows.length) (hrows : ((LL).flatTab RT hk).rows.getD p (Sum.inl ()) = dd)
    (hj : j < ((LL).flatTab RT hk).M) :
    RowsTok.Ev (S.mat A) S.rows S.cols
      [(0, N + (S.kdim + 6 + ((LL).flatTab RT hk).cols.length + (p * ((LL).flatTab RT hk).M + j)), 0)]
      (szL (FC).dim (olc (rowLhs f N S.kdim I.cc (LL).cL ((LL).colsOf RT) dd).2),
        szL (FC).dim (olc (((LL).colsOf RT).getD (((LL).flatTab RT hk).rowT dd j).2 ([], 0)).1),
        (FC).read (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).φ) :=
  have hdd := mem_rows_of_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hpl hrows
  ev_slot hsl (colTl_coef_len Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk S.kdim t hpl hj)
    (colTl_coef_eq Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N S.kdim t hpl hrows hj)
    (boxed_og Od G₀ e R D z Gs gc inp I UB hz hO2 (og := ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j)
      (ogAt_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk dd j).1
      (ogAt_ly Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N S.kdim hdd j)
      (carrierCodes_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT _)
      (carrierCodes_rowLhs Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N S.kdim hdd))

/-- **The generator of a term of a row reads the coefficient slot of the term.** -/
theorem coef_reads (hk : 0 < F.k) {S : Shape} {A : ℕ → FM} {N : ℕ} {t : ℕ → ℂ}
    (hsl : S.SlotsAt A N (((LL).flatTab RT hk).colTl S.kdim t)) (f : Shape) {dd : RowD} {p j : ℕ}
    (hpl : p < ((LL).flatTab RT hk).rows.length) (hrows : ((LL).flatTab RT hk).rows.getD p (Sum.inl ()) = dd)
    (hj : j < ((LL).flatTab RT hk).M) :
    (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).lx.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) =
        olc (((LL).colsOf RT).getD (((LL).flatTab RT hk).rowT dd j).2 ([], 0)).1 ∧
      (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).ly.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) =
        olc (rowLhs f N S.kdim I.cc (LL).cL ((LL).colsOf RT) dd).2 ∧
      Reads (FC) (S.mat A) S.rows S.cols (LTab.tslot
        (olc (((LL).colsOf RT).getD (((LL).flatTab RT hk).rowT dd j).2 ([], 0)).1)
        (olc (rowLhs f N S.kdim I.cc (LL).cL ((LL).colsOf RT) dd).2)
        (N + (S.kdim + 6 + ((LL).flatTab RT hk).cols.length + (p * ((LL).flatTab RT hk).M + j))))
        (ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j).φ :=
  have hdd := mem_rows_of_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hpl hrows
  reads_of_slot Od G₀ e R D z Gs gc inp I UB hz hO2 (og := ogAt Od G₀ e R D z Gs gc inp I UB hz hO2 RT dd j)
    (ogAt_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk dd j).1
    (ogAt_ly Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N S.kdim hdd j)
    (carrierCodes_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT _)
    (carrierCodes_rowLhs Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk f N S.kdim hdd)
    (coef_ev Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hsl f hpl hrows hj)

/-- **The original generators of the layout of the column part are read by the generators of the decoding**: at a
shape holding the slots of the column part after `N` slots, every original generator of the layout (a term of a row,
or the image of the cup of a carrier) has a generator of the decoding with its codes reading its slot. -/
theorem cutGens_reads (hk : 0 < F.k) {S : Shape} {A : ℕ → FM} {N : ℕ} {t : ℕ → ℂ}
    (hsl : S.SlotsAt A N (((LL).flatTab RT hk).colTl S.kdim t)) (f : Shape) :
    ∀ x ∈ origGens (colLay ((LL).flatTab RT hk) f N S.kdim),
      ∃ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT,
        og.lx.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc x.1 ∧
        og.ly.map (optCode (carrierCode (tcSymReal Od G₀ e) R D z)) = olc x.2.1 ∧
        Reads (FC) (S.mat A) S.rows S.cols (LTab.tslot (olc x.1) (olc x.2.1) x.2.2) og.φ := by
  intro x hx
  rcases mem_origGens_colLay _ hx with ⟨dd, p, j, hpl, hrows, hj, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨_, ogAt_mem Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk
      (mem_rows_of_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hpl hrows) hj,
      coef_reads Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hsl f hpl hrows hj⟩
  · refine ⟨_, ?_, ogCup_reads Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk hsl b⟩
    cases b
    · exact List.mem_append_right _ (List.mem_cons.2 (Or.inl rfl))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))

end Spec

end SymPlGH.Decision.Compile.Bal.OddCol
