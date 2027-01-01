module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumSpec
public import SymPlGH.Decision.Compile.Bal.OddCol.DecQueries

/-!
# The lengths of the words of the original generators of the decoding (Section 44)

Section 43 (all representative words have length at most `2^n w`) with Theorems 44.3 and 44.4:
the words of the original generators of the decoding (`cutGens`) are words of carrier letters of the codes of a column
and of a row of the column table, so the cut paths of their words have at most `u = 2^n w` letters at the source and
at most `2u + 2` at the target (`cutGens_len`).

* `length_flatW_rnest_le`: the letters of a right-nested word are at most its leaves;
* `max_flatW_carrierWord_le`: the word of carrier letters of a code list has at most as many letters as codes;
* `length_cutLsI_le`: the cut letters along a word are at most its letters (one at the empty word);
* `GradTab.wleaves_ans_cut`: the summands of the answer tests at the cut paths of two words of at most `d + 4`
  letters have at most `(d + 4) (2 + redB X) (W + 2)^(X + 2)` leaves, `X = (d + 4) (S + 2)` (Section 44);
* `GradTab.leaves_decMaps`: the membership maps of the answer tests of the decoding are maps between words of at most
  twice that many leaves.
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

/-! ### Letters of words -/

section Gen

/-- The letters of a right-nested word are at most its leaves. -/
theorem length_flatW_rnest_le {Λ κ : Type} : ∀ l : List (Option (Λ ⊕ κ)), (Cut.flatW (rnest l)).length ≤ l.length
  | [] => le_rfl
  | [x] => by cases x <;> simp [rnest, leafO, Cut.flatW]
  | x :: y :: l => by
    have ih := length_flatW_rnest_le (y :: l)
    have hx : (Cut.flatW (leafO x)).length ≤ 1 := by cases x <;> simp [leafO, Cut.flatW]
    simp only [rnest, Cut.flatW, List.length_append, List.length_cons] at ih ⊢
    omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- The carrier word of a code list has `max 1 |l|` entries. -/
theorem length_carrierWord (l : List ℕ) : (carrierWord G R D z l).length = max 1 l.length := by
  unfold carrierWord
  by_cases h : l = []
  · subst h
    rfl
  · rw [ite_eq_right h, List.length_map]
    have : 0 < l.length := List.length_pos_of_ne_nil h
    omega

/-- **The word of carrier letters of a code list has at most as many letters as codes** (one at the empty list). -/
theorem max_flatW_carrierWord_le (l : List ℕ) :
    max 1 (Cut.flatW (rnest (carrierWord G R D z l))).length ≤ max 1 l.length := by
  have h := length_flatW_rnest_le (carrierWord G R D z l)
  rw [length_carrierWord] at h
  omega

/-- **The cut letters along a word are at most its letters** (one at the empty word). -/
theorem length_cutLsI_le {κo Λo : Type} {Ro : κo → C} {Do : Λo → C} (br : Bridges d Ro Do) :
    ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), (GradRd.cutLsI br w i k p).length ≤ max 1 w.length
  | [], _, _, _ => by simp [GradRd.cutLsI]
  | [_], _, _, _ => by simp [GradRd.cutLsI]
  | _ :: _ :: _, _, _, [] => by simp [GradRd.cutLsI]
  | _ :: x' :: w, _, k, j :: p => by
    have ih := length_cutLsI_le br (x' :: w) j k p
    simp only [GradRd.cutLsI, List.length_cons] at ih ⊢
    omega

/-- **A column of a layout of a column table**: its codes are those of a column of the table, at the index after the
basis, the reference, the decoding and the carrier slots. -/
theorem exists_of_mem_layColsC {N k : ℕ} {cols : List (List ℕ × FM)} {y : ℕ × List ℕ}
    (hy : y ∈ layColsC N k cols) : ∃ j, ∃ hj : j < cols.length, y = (N + k + 6 + j, cols[j].1) := by
  unfold layColsC at hy
  obtain ⟨⟨a, j⟩, hp, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hj, ha⟩ := List.mem_zipIdx' hp
  exact ⟨j, hj, Prod.ext rfl (congrArg Prod.fst ha)⟩

/-- **The tested word of the layout of a column table** is the codes of `2 · 2^(t+1)` letters `W`. -/
theorem toRows_colLay_eq_map {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    {d' : MonoidalDagger C'} {r : FlatCat d'} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (f : Shape) (N k : ℕ) :
    (colLay T f N k).toRows.2.2.1 = (List.replicate (2 * 2 ^ (cc.1 + 1)) false).map cL := by
  rw [toRows_colLay T, List.map_replicate]

/-- **A function of the tested word of the layout of a column table** bounded by the letters of its argument (one
at the empty list) is at most `2 · 2^(t+1)`. -/
theorem le_of_toRows_colLay {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    {d' : MonoidalDagger C'} {r : FlatCat d'} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
    {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab r eta cc cL iota) (f : Shape) (N k : ℕ) (Φ : List ℕ → ℕ)
    (hΦ : ∀ l, Φ l ≤ max 1 l.length) : Φ (colLay T f N k).toRows.2.2.1 ≤ max 1 (2 * 2 ^ (cc.1 + 1)) := by
  rw [toRows_colLay T]
  have h := hΦ (List.replicate (2 * 2 ^ (cc.1 + 1)) (cL false))
  rwa [List.length_replicate] at h

end Gen

/-! ### The summands of the answer tests at cut paths -/

section Ans

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hci : T.CutIns)

/-- **The summands of the answer tests at the cut paths of two words of at most `d + 4` letters** (Section 44):
at most `(d + 4) (2 + redB X) (W + 2)^(X + 2)` leaves, `X = (d + 4) (S + 2)`, when the wraps of the grading letters,
the objects of the rules and the presented objects of the input letters have summands of at most `W` leaves and the
strings of the input letters at most `S` letters. -/
theorem wleaves_ans_cut {W S n : ℕ} (hW : 1 ≤ W) (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((T.gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h))
    (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S)
    {lx ly : List (Option (Bool ⊕ Empty))} (hlx : (Cut.flatW (rnest lx)).length ≤ n + 4)
    (hly : (Cut.flatW (rnest ly)).length ≤ n + 4) (i k : T.br.I) (p q : List T.br.I)
    (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2) :
    (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤
        (n + 4) * (2 + Loops.Cut.redB ((n + 4) * (S + 2))) * (W + 2) ^ ((n + 4) * (S + 2) + 2)) ∧
      ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤
        (n + 4) * (2 + Loops.Cut.redB ((n + 4) * (S + 2))) * (W + 2) ^ ((n + 4) * (S + 2) + 2) := by
  have h1 := length_cutLsI_le T.br (Cut.flatW (rnest lx)) i k p
  have h2 := length_cutLsI_le T.br (Cut.flatW (rnest ly)) i k q
  refine T.wleaves_ans_le (T.ansPaths h) hW hU hL hB hA hv ?_ ?_
  · rw [List.length_map]
    omega
  · rw [List.length_map]
    omega

/-- **The membership maps of the answer test of a map between two words of at most `n + 4` input letters** are maps
between summands of at most `(n + 4) (2 + redB X) (W + 2)^(X + 2)` leaves each, `X = (n + 4) (S + 2)`. -/
theorem leaves_ansMemMaps {W S n : ℕ} (hW : 1 ≤ W) (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((T.gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h))
    (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S) {es es' : List T.inp.ι}
    (hes : es.length ≤ n + 4) (hes' : es'.length ≤ n + 4)
    (φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')) :
    ∀ μ ∈ T.ansMemMaps es es' φ, wleaves μ.1 + wleaves μ.2.1 ≤
      2 * ((n + 4) * (2 + Loops.Cut.redB ((n + 4) * (S + 2))) * (W + 2) ^ ((n + 4) * (S + 2) + 2)) := by
  intro μ hμ
  unfold ansMemMaps at hμ
  split_ifs at hμ with h
  · obtain ⟨hs, ht⟩ := T.wleaves_ans_le (T.ansPaths h) hW hU hL hB hA hv hes hes'
    unfold bentMaps memMaps at hμ
    obtain ⟨pq, -, rfl⟩ := List.mem_map.1 hμ
    have h1 := hs pq.1
    have h2 := ht pq.2
    show wleaves ((T.ansSrc (T.ansPaths h)).P pq.1) + wleaves ((T.ansTgt (T.ansPaths h)).P pq.2) ≤ _
    omega
  · exact absurd hμ List.not_mem_nil

/-- **The membership maps of the answer tests of the decoding** (Section 44) are maps between words of at most
twice the bound of the answer summands, when the cut paths of the words of the original generators have at most
`n + 4` letters. -/
theorem leaves_decMaps {W S n : ℕ} (hW : 1 ≤ W) (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((T.gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h))
    (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S) (gens : List (OrigGen G R D z O))
    (hgl : ∀ og ∈ gens, (Cut.flatW (rnest og.lx)).length ≤ n + 4 ∧ (Cut.flatW (rnest og.ly)).length ≤ n + 4) :
    ∀ μ ∈ T.decMaps hci gens, wleaves μ.1 + wleaves μ.2.1 ≤
      2 * ((n + 4) * (2 + Loops.Cut.redB ((n + 4) * (S + 2))) * (W + 2) ^ ((n + 4) * (S + 2) + 2)) := by
  have h2 : ∀ {m : ℕ}, m ≤ 2 → m ≤ n + 4 := fun h => by omega
  intro μ hμ
  rcases List.mem_append.1 hμ with hμ | hμ
  · obtain ⟨og, hog, hμ⟩ := List.mem_flatMap.1 hμ
    unfold tildeMems at hμ
    obtain ⟨ik, -, hμ⟩ := List.mem_flatMap.1 hμ
    obtain ⟨p, -, hμ⟩ := List.mem_flatMap.1 hμ
    obtain ⟨q, -, hμ⟩ := List.mem_flatMap.1 hμ
    have h1 := length_cutLsI_le T.br (Cut.flatW (rnest og.lx)) ik.1 ik.2 p
    have h1' := length_cutLsI_le T.br (Cut.flatW (rnest og.ly)) ik.1 ik.2 q
    obtain ⟨hx, hy⟩ := hgl og hog
    exact T.leaves_ansMemMaps hW hU hL hB hA hv (by rw [List.length_map]; omega) (by rw [List.length_map]; omega)
      _ μ hμ
  · unfold cmpMems at hμ
    rcases List.mem_append.1 hμ with hμ | hμ
    · rcases List.mem_append.1 hμ with hμ | hμ
      · obtain ⟨x, -, hμ⟩ := List.mem_flatMap.1 hμ
        exact T.leaves_ansMemMaps hW hU hL hB hA hv (h2 (by simp)) (h2 (by simp)) _ μ hμ
      · obtain ⟨x, -, hμ⟩ := List.mem_flatMap.1 hμ
        rcases List.mem_append.1 hμ with hμ | hμ
        · exact T.leaves_ansMemMaps hW hU hL hB hA hv (h2 (by simp)) (h2 (by simp)) _ μ hμ
        · exact T.leaves_ansMemMaps hW hU hL hB hA hv (h2 (by simp)) (h2 (by simp)) _ μ hμ
    · obtain ⟨x, -, hμ⟩ := List.mem_flatMap.1 hμ
      exact T.leaves_ansMemMaps hW hU hL hB hA hv (h2 (by simp)) (h2 (by simp)) _ μ hμ

/-- **The value of the decoding at the zero column vanishes.** -/
theorem decVal_zero (hz : 𝟙 z = 0) (rℓ : ℕ) (Mℓ : FM) (lx ly : List (Option (Bool ⊕ Empty))) (i k : T.br.I)
    (p q : List T.br.I) (P : T.AnsPaths ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc)
      ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))
    (u : (T.ansSrc P).ι) (v : (T.ansTgt P).ι)
    (g : real (gl R D) ((T.ansSrc P).P u) ⟶ real (gl R D) ((T.ansTgt P).P v)) :
    T.decVal hz hci rℓ Mℓ 0 lx ly i k p q P u v g = 0 := by
  unfold decVal
  rw [fmul_zero_right, fmul_zero_right]

end GradTab

end Ans

/-! ### The words of the original generators -/

section Len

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

local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "UU" => oddTableU (oddTableQ (Prod.fst x) (Prod.fst (Prod.snd x))) (Prod.fst (Prod.snd x))
  (Prod.fst (Prod.snd (Prod.snd x)))

/-- The words of the representatives have at most `u = 2^n w` letters. -/
theorem wd_length_rep {r : Σ g, LineExpr I.tab g} (hr : r ∈ RT.reps) : r.2.wd.length ≤ UU :=
  (I.wd_length_le r.2).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (RT.depth_le r hr)))

/-- The length bound of the table is at most the stated bound `UU`. -/
theorem le_oddTableU : x.2.2.1 ≤ UU := by
  show x.2.2.1 ≤ 2 ^ oddTableN (oddTableQ x.1 x.2.1) x.2.1 * x.2.2.1
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- **The codes of a column have at most `u` letters.** -/
theorem length_colsOf_getD (q : ℕ) : (((LL).colsOf RT).getD q ([], 0)).1.length ≤ UU := by
  by_cases hq : q < ((LL).colsOf RT).length
  · rw [List.getD_eq_getElem _ _ hq]
    rcases CarrierLetters.col_mem RT _ (List.getElem_mem hq) with h | ⟨r, hr, h⟩
    · rw [h]
      exact Nat.zero_le _
    · rw [h, CarrierLetters.codes_eq, List.length_map]
      exact wd_length_rep Od G₀ I RT hr
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- **The codes of a column of the table have at most `u` letters.** -/
theorem length_of_mem_colsOf {a : List ℕ × FM} (ha : a ∈ (LL).colsOf RT) : a.1.length ≤ UU := by
  rcases CarrierLetters.col_mem RT _ ha with h | ⟨r, hr, h⟩
  · rw [h]
    exact Nat.zero_le _
  · rw [h, CarrierLetters.codes_eq, List.length_map]
    exact wd_length_rep Od G₀ I RT hr

/-- **The cut paths of the column words of a layout of the table** have at most `u + 1` letters. -/
theorem length_flatW_of_mem_layColsC {N k : ℕ} {y : ℕ × List ℕ} (hy : y ∈ layColsC N k ((LL).colsOf RT)) :
    (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length ≤ UU + 1 := by
  obtain ⟨j, hj, rfl⟩ := exists_of_mem_layColsC hy
  dsimp only
  have h1 := length_of_mem_colsOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT (List.getElem_mem hj)
  have h2 := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z ((LL).colsOf RT)[j].1
  omega

/-- **The cut path of the tested word of a layout of the table** has at most `2 · 2^(t+1)` letters. -/
theorem length_flatW_toRows (hk : 0 < F.k) (f : Shape) (N k : ℕ) :
    (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
      (colLay ((LL).flatTab RT hk) f N k).toRows.2.2.1))).length ≤ max 1 (2 * 2 ^ (I.cc.1 + 1)) :=
  le_of_toRows_colLay ((LL).flatTab RT hk) f N k
    (fun l => (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z l))).length) fun l => by
      have h := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z l
      omega

/-- **The codes of a row have at most `2u + 2` letters.** -/
theorem length_rowCodes (dd : RowD) : (rowCodes I.cc (LL).cL ((LL).colsOf RT) dd).length ≤ 2 * UU + 2 := by
  have hcol := length_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT
  have hw := le_oddTableU (x := x)
  rcases dd with _ | ⟨a, b⟩ | ⟨y, a⟩ | l
  · simp [rowCodes]
  · simp only [rowCodes, List.length_append]
    have h1 := hcol a
    have h2 := hcol b
    omega
  · simp only [rowCodes, List.length_cons, List.length_append, List.length_nil]
    have h1 := hcol a
    omega
  · simp only [rowCodes, List.length_map]
    have h1 := I.leaf_len (some (leafRowOf I.cc l))
    omega

/-- **The words of the original generators of the decoding are short**: at most `u` letters at the source and
`2u + 2` at the target, so together at most `3u + 3`. -/
theorem cutGens_len (hk : 0 < F.k) : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT,
    max 1 (Cut.flatW (rnest og.lx)).length + max 1 (Cut.flatW (rnest og.ly)).length ≤ 3 * UU + 3 := by
  have hcol := length_colsOf_getD Od G₀ e R D z Gs gc inp I UB hz hO2 RT
  have hrow := length_rowCodes Od G₀ e R D z Gs gc inp I UB hz hO2 RT
  intro og hog
  rcases List.mem_append.1 hog with hog | hog
  · obtain ⟨dd, -, hog⟩ := List.mem_flatMap.1 hog
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hog
    obtain ⟨hlx, hly, -⟩ := ogAt_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk dd j
    have h1 := (congrArg (fun t => max 1 (Cut.flatW (rnest t)).length) hlx).le.trans
      (max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z _)
    have h2 := (congrArg (fun t => max 1 (Cut.flatW (rnest t)).length) hly).le.trans
      (max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z _)
    have h3 := hcol ((((LL).flatTab RT hk).rowT dd j).2)
    have h4 := hrow dd
    have h5 : max 1 (((LL).colsOf RT).getD (((LL).flatTab RT hk).rowT dd j).2 ([], 0)).1.length ≤ UU + 1 := by
      omega
    have h6 : max 1 (rowCodes I.cc (LL).cL ((LL).colsOf RT) dd).length ≤ 2 * UU + 2 := by omega
    omega
  · have hcup : ∀ b, max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).lx)).length +
        max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).ly)).length ≤ 3 * UU + 3 := by
      intro b
      have h1 := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z ((LL).codes [])
      have h2 := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z ((LL).codes [b, !b])
      simp only [CarrierLetters.codes_eq, List.map_nil, List.map_cons, List.length_nil, List.length_cons] at h1 h2
      have h1' : max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).lx)).length ≤ 1 := h1
      have h2' : max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).ly)).length ≤ 2 := h2
      omega
    rcases List.mem_cons.1 hog with rfl | hog
    · exact hcup false
    · rw [List.mem_singleton.1 hog]
      exact hcup true

end Len

end SymPlGH.Decision.Compile.Bal.OddCol
