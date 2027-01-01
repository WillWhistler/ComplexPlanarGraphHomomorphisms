module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumAsm

/-!
# The answer row of the lengths of the memberships

The memberships of the answer tests of the decoding, counted for the two strings of a map together: when at most
`l + 4` carried wires occur in the two strings, their grade words have at most `S` letters each, and the presented
summands have at most `W` leaves, the two words of a membership map have at most
`(l + 4) (2 + r(X)) (W + 1)^(X + 2)` leaves together, `X = (l + 4) (S + 2)`. With `W = W₀ + 1` this is the bound
`(l_pre + 4)(2 + r(S))(W₀ + 2)^(S + 2)` of the answers in Step 5 of the proof of Theorem 44.4.

* `wleaves_ans_joint`: the summands of the source and of the target of the bent normal forms, together;
* `leaves_ansMemMaps_joint`, `leaves_decMaps_joint`: the membership maps of one answer test and of all answer tests
  of the decoding;
* `leaves_decMaps_cutTab_paper`: at the cut table, with `l = l_pre = 3u` for the representative length `u`.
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

/-- **The answer row of the lengths of the memberships** (Step 5 of the proof of Theorem 44.4):
`(l_pre + 4) (2 + r(S)) (W₀ + 2)^(S + 2)` with `S = (l_pre + 4)(l_gw + 2)`. -/
def ansLenPaper (lpre lgw W₀ : ℕ) : ℕ :=
  (lpre + 4) * (2 + Loops.Cut.redB ((lpre + 4) * (lgw + 2))) * (W₀ + 2) ^ ((lpre + 4) * (lgw + 2) + 2)

section Ans

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hci : T.CutIns)

/-- The number of steps of a complete reduction of a word of a positive number of letters is positive. -/
theorem one_le_redB {n : ℕ} (h : 1 ≤ n) : 1 ≤ Loops.Cut.redB n := by
  unfold Loops.Cut.redB
  nlinarith

/-- **The summands of the source and of the target of the bent normal forms, together**: when the two words of input
letters have at most `l + 4` letters together, a summand of the source and a summand of the target have at most
`(l + 4) (2 + redB X) (W + 1)^(X + 2)` leaves together, `X = (l + 4) (S + 2)`. -/
theorem wleaves_ans_joint {es es' : List T.inp.ι} (P : T.AnsPaths es es') {W S l : ℕ} (hW : 1 ≤ W)
    (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj) (hL : ∀ a l', LeavesLe W ((T.gc.ltr a).W.letter l').obj)
    (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h)) (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S)
    (hes : es.length + es'.length ≤ l + 4) (u : (T.ansSrc P).ι) (v : (T.ansTgt P).ι) :
    wleaves ((T.ansSrc P).P u) + wleaves ((T.ansTgt P).P v) ≤
      (l + 4) * (2 + Loops.Cut.redB ((l + 4) * (S + 2))) * (W + 1) ^ ((l + 4) * (S + 2) + 2) := by
  set X := (l + 4) * (S + 2) with hX
  set Q := W ^ (X + 2) with hQ
  set rB := Loops.Cut.redB X with hrB
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hQQ : Q ≤ (W + 1) ^ (X + 2) := Nat.pow_le_pow_left (by omega) _
  have hr1 : 1 ≤ rB := one_le_redB (by rw [hX]; nlinarith)
  have hpowQ : ∀ e : ℕ, e ≤ X + 2 → W ^ e ≤ Q := fun e he => Nat.pow_le_pow_right (by omega) he
  have hl1 : es.length ≤ l + 4 := by omega
  have hl2 : es'.length ≤ l + 4 := by omega
  have hs : (nstr T.gc T.inp (inWord T.gc T.inp es)).length ≤ S * (l + 4) :=
    (length_nstr_inWord T.gc T.inp hv es).trans (Nat.mul_le_mul_left S hl1)
  have hs' : (nstr T.gc T.inp (inWord T.gc T.inp es')).length ≤ S * (l + 4) :=
    (length_nstr_inWord T.gc T.inp hv es').trans (Nat.mul_le_mul_left S hl2)
  have hSX : S * (l + 4) + 1 ≤ X + 2 := by rw [hX]; nlinarith
  have hN : ∀ {es₀ : List T.inp.ι}, es₀.length ≤ l + 4 →
      LeavesLe ((es₀.length + 1) * Q) (GradRd.flatNobj T.gc T.inp es₀).obj := fun {es₀} h₀ i => by
    have h := leavesLe_flatNobj T.gc T.inp hW hU hL hA hv es₀ i
    have hp : W ^ (S * es₀.length + 1) ≤ Q := hpowQ _ (le_trans (by nlinarith) hSX)
    exact h.trans (Nat.mul_le_mul_left _ hp)
  have hR : ∀ {w : List (GLetter T.gc.Φ.n)} (Pw : SPath T.gc.Φ w), w.length ≤ S * (l + 4) →
      LeavesLe (rB * Q + 1) (GradRd.flatPath T.gc.Rs Pw).obj := fun {w} Pw hw i => by
    have h := leavesLe_flatPath T.gc.ltr T.gc.Rs hW hU hL hB Pw i
    have h1 : Loops.Cut.pathSteps Pw ≤ rB :=
      (Loops.Cut.pathSteps_le Pw).trans (Loops.Cut.redB_mono (by rw [hX]; nlinarith))
    have h2 : W ^ w.length * W ≤ Q := by
      rw [← pow_succ]; exact hpowQ _ (le_trans (by omega) hSX)
    calc _ ≤ Loops.Cut.pathSteps Pw * (W ^ w.length * W) + 1 := h
      _ ≤ rB * Q + 1 := by gcongr
  have hsrc : wleaves ((T.ansSrc P).P u) ≤ (es.length + 1) * Q + (rB * Q + 1) := by
    show wleaves ((GradRd.flatNobj T.gc T.inp es).obj.P u.1) +
        wleaves ((GradRd.flatPath T.gc.Rs P.PM).obj.P u.2) ≤ _
    exact Nat.add_le_add (hN hl1 u.1) (hR P.PM hs u.2)
  have htgt : wleaves ((T.ansTgt P).P v) ≤ (es'.length + 1) * Q + (rB * Q + 1) + Q := by
    show wleaves ((GradRd.flatNobj T.gc T.inp es').obj.P v.1.1) +
        wleaves ((GradRd.flatPath T.gc.Rs P.PL).obj.P v.1.2) +
        wleaves ((GradRd.flatPv T.gc.ltr P.PM.last).obj.P v.2) ≤ _
    have h3 := leavesLe_flatPv T.gc.ltr hU hL P.PM.last v.2
    have h4 : W ^ P.PM.last.length ≤ Q :=
      hpowQ _ (le_trans (le_trans (Loops.Cut.length_last_le P.PM) hs) (by omega))
    exact Nat.add_le_add (Nat.add_le_add (hN hl2 v.1.1) (hR P.PL hs' v.1.2)) (h3.trans h4)
  have hsum : (es.length + 1) * Q + (rB * Q + 1) + ((es'.length + 1) * Q + (rB * Q + 1) + Q) ≤
      (l + 4) * (2 + rB) * Q := by
    have e1 : (l + 4) * (2 + rB) * Q = (l + 7) * Q + 2 * (rB * Q) + ((l + 1) * Q + (l + 2) * (rB * Q)) := by ring
    have e2 : (es.length + 1) * Q + (rB * Q + 1) + ((es'.length + 1) * Q + (rB * Q + 1) + Q) =
        (es.length + es'.length + 3) * Q + 2 * (rB * Q) + 2 := by ring
    have h5 : (es.length + es'.length + 3) * Q ≤ (l + 7) * Q := Nat.mul_le_mul_right _ (by omega)
    have h6 : 1 ≤ (l + 1) * Q := le_trans hQ1 (Nat.le_mul_of_pos_left Q (by omega))
    have h7 : 1 ≤ (l + 2) * (rB * Q) := le_trans (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
      (Nat.mul_ne_zero (by omega) (by omega)))) le_rfl
    omega
  exact (Nat.add_le_add hsrc htgt).trans (hsum.trans (Nat.mul_le_mul_left _ hQQ))

/-- **The membership maps of the answer test of a map between two words of at most `l + 4` input letters together**
are maps between words of at most `(l + 4) (2 + redB X) (W + 1)^(X + 2)` leaves together, `X = (l + 4) (S + 2)`. -/
theorem leaves_ansMemMaps_joint {W S l : ℕ} (hW : 1 ≤ W) (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l', LeavesLe W ((T.gc.ltr a).W.letter l').obj) (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h))
    (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S) {es es' : List T.inp.ι}
    (hes : es.length + es'.length ≤ l + 4)
    (φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')) :
    ∀ μ ∈ T.ansMemMaps es es' φ, wleaves μ.1 + wleaves μ.2.1 ≤
      (l + 4) * (2 + Loops.Cut.redB ((l + 4) * (S + 2))) * (W + 1) ^ ((l + 4) * (S + 2) + 2) := by
  intro μ hμ
  unfold ansMemMaps at hμ
  split_ifs at hμ with h
  · unfold bentMaps memMaps at hμ
    obtain ⟨pq, -, rfl⟩ := List.mem_map.1 hμ
    exact T.wleaves_ans_joint (T.ansPaths h) hW hU hL hB hA hv hes pq.1 pq.2
  · exact absurd hμ List.not_mem_nil

/-- **The membership maps of the answer tests of the decoding, the two strings together**: when the cut paths of the
two words of every original generator have at most `l + 4` letters together, every membership map of the answer
tests is a map between words of at most `(l + 4) (2 + redB X) (W + 1)^(X + 2)` leaves together,
`X = (l + 4) (S + 2)`. -/
theorem leaves_decMaps_joint {W S l : ℕ} (hW : 1 ≤ W) (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l', LeavesLe W ((T.gc.ltr a).W.letter l').obj) (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h))
    (hA : ∀ z, LeavesLe W (T.inp.A z)) (hv : ∀ z, (T.inp.v z).length ≤ S) (gens : List (OrigGen G R D z O))
    (hgl : ∀ og ∈ gens, max 1 (Cut.flatW (rnest og.lx)).length + max 1 (Cut.flatW (rnest og.ly)).length ≤ l + 4) :
    ∀ μ ∈ T.decMaps hci gens, wleaves μ.1 + wleaves μ.2.1 ≤
      (l + 4) * (2 + Loops.Cut.redB ((l + 4) * (S + 2))) * (W + 1) ^ ((l + 4) * (S + 2) + 2) := by
  have h2 : ∀ {m m' : ℕ}, m ≤ 2 → m' ≤ 2 → m + m' ≤ l + 4 := fun h h' => by omega
  intro μ hμ
  rcases List.mem_append.1 hμ with hμ | hμ
  · obtain ⟨og, hog, hμ⟩ := List.mem_flatMap.1 hμ
    unfold tildeMems at hμ
    obtain ⟨ik, -, hμ⟩ := List.mem_flatMap.1 hμ
    obtain ⟨p, -, hμ⟩ := List.mem_flatMap.1 hμ
    obtain ⟨q, -, hμ⟩ := List.mem_flatMap.1 hμ
    have h1 := length_cutLsI_le T.br (Cut.flatW (rnest og.lx)) ik.1 ik.2 p
    have h1' := length_cutLsI_le T.br (Cut.flatW (rnest og.ly)) ik.1 ik.2 q
    have hg := hgl og hog
    exact T.leaves_ansMemMaps_joint hW hU hL hB hA hv (by rw [List.length_map, List.length_map]; omega) _ μ hμ
  · unfold cmpMems at hμ
    rcases List.mem_append.1 hμ with hμ | hμ
    · rcases List.mem_append.1 hμ with hμ | hμ
      · obtain ⟨x, -, hμ⟩ := List.mem_flatMap.1 hμ
        exact T.leaves_ansMemMaps_joint hW hU hL hB hA hv (h2 (by simp) (by simp)) _ μ hμ
      · obtain ⟨x, -, hμ⟩ := List.mem_flatMap.1 hμ
        rcases List.mem_append.1 hμ with hμ | hμ
        · exact T.leaves_ansMemMaps_joint hW hU hL hB hA hv (h2 (by simp) (by simp)) _ μ hμ
        · exact T.leaves_ansMemMaps_joint hW hU hL hB hA hv (h2 (by simp) (by simp)) _ μ hμ
    · obtain ⟨x, -, hμ⟩ := List.mem_flatMap.1 hμ
      exact T.leaves_ansMemMaps_joint hW hU hL hB hA hv (h2 (by simp) (by simp)) _ μ hμ

end GradTab

end Ans

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section Asm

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
  (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph I.W.toLetterData Us).Reachable a (org a))
  (hfix : ∀ a, org (org a) = org a)
  [DecidablePred fun t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix) =>
    NZc I.W.toLetterData Us τ org horg hfix t]
  (eJ : inp.ι ≃ {t // NZc I.W.toLetterData Us τ org horg hfix t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) (eJ y).1 ≅
    natLetter Od G₀ e R D z (natCarrier I) (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org
      horg hfix))) (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc I.W.toLetterData Us τ org horg hfix t → 𝟙 (LcN Od G₀ e R D z Gs gc inp (natCarrier I)
    (allBridges I.W.toLetterData Us τ org horg hfix) t) = 0)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
      (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)) (natCarrierIso I) (natCarrierIso_unitary I)) .inl
      (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp (fun b => I.Gw.obj (I.D.letter b))
        (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix))) (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))

local notation "TT" => cutTab Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
  (allBridges I.W.toLetterData Us τ org horg hfix) (natCarrierIso I) (natCarrierIso_unitary I)
  (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG
local notation "HC" => cutTabCutIns Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
  (allBridges I.W.toLetterData Us τ org horg hfix) (natCarrierIso I) (natCarrierIso_unitary I)
  (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG
local notation "UBa" => allBridges I.W.toLetterData Us τ org horg hfix
local notation "UU" => oddTableU (oddTableQ (Prod.fst x) (Prod.fst (Prod.snd x))) (Prod.fst (Prod.snd x))
  (Prod.fst (Prod.snd (Prod.snd x)))


variable (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
    (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))).length)
  (RT : I.RealTable)


/-! ### The answer summands at the words of the layout and the memberships of the decoding -/


/-- **The memberships of the answer tests of the decoding at the cut table, the two strings together** (the answer
row of Step 5 of the proof of Theorem 44.4): the two words of an original generator have cut paths of at most
`3u + 3` letters together (`cutGens_len`), so with `l_pre = 3u` every membership map of the answer tests is a map
between words of at most `(l_pre + 4) (2 + redB X) (W + 1)^(X + 2)` leaves together, `X = (l_pre + 4) (S + 2)`. -/
theorem leaves_decMaps_cutTab_paper (hk : 0 < F.k) {W S : ℕ} (hW1 : 1 ≤ W)
    (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe W (gc.Rs.B r h)) (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S) :
    ∀ μ ∈ (TT).decMaps (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤
      (3 * UU + 4) * (2 + Loops.Cut.redB ((3 * UU + 4) * (S + 2))) * (W + 1) ^ ((3 * UU + 4) * (S + 2) + 2) := by
  obtain ⟨hU', hL', hB', hA', hv'⟩ := cutTab_leaves Od G₀ e R D z Gs gc inp (natCarrier I)
    (fun b => I.Gw.obj (I.D.letter b)) (UBa) (natCarrierIso I) (natCarrierIso_unitary I)
    (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG hW1 hU hL hB hA hv
  refine (TT).leaves_decMaps_joint (HC) (l := 3 * UU) hW1 hU' hL' hB' hA' hv' _ fun og hog => ?_
  have h := cutGens_len Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk og hog
  omega

/-- **The answer row at the printed bounds**: with presented summands of at most `W₀` plain wires (`W₀ + 1` leaves)
and reduced grade words of at most `l_gw` letters, every membership map of the answer tests of the decoding is a map
between words of at most `ansLenPaper l_pre l_gw W₀` leaves together, `l_pre = 3u`. -/
theorem leaves_decMaps_cutTab_ansLenPaper (hk : 0 < F.k) {W₀ lgw : ℕ}
    (hU : ∀ a, LeavesLe (W₀ + 1) (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe (W₀ + 1) ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe (W₀ + 1) (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe (W₀ + 1) (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ lgw) :
    ∀ μ ∈ (TT).decMaps (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤
      ansLenPaper (3 * UU) lgw W₀ :=
  leaves_decMaps_cutTab_paper Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk
    (Nat.le_add_left 1 W₀) hU hL hB hA hv

end Asm

end SymPlGH.Decision.Compile.Bal.OddCol
