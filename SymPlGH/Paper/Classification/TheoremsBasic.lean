module

public import SymPlGH.Paper.Classification.BridgesForm
public import SymPlGH.Paper.Statement.Lettered
public import SymPlGH.Paper.Statement.Recognition
public import SymPlGH.Paper.FiniteType.Tractability
public import SymPlGH.Paper.NormalForm.ValueExplicit

/-!
# Theorem B (2) and Theorems C, D and E

Theorem C is the dichotomy for twinned Hadamard matrices and blocks, Theorem D
the recognition of finite type, Theorem E finite type of the matrix giving a
polynomial-time algorithm, and Theorem B (2) the value formula of a block in
normal form with any Hadamard part, together with the existence of Hadamard
parts. Each is the corresponding result of the working definitions read
through the bridges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Paper
open SymPlGH.Structure.Grid

/-! ### Values -/

theorem graphValue_eq_homSum {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype C]
    (G : MultiGraph V E) (A : C → C → Qbar) : SymPlGH.Classification.graphValue G A = homSum G A := by
  unfold SymPlGH.Classification.graphValue homSum
  convert rfl

theorem sidedValue_eq_bipartiteSum {VL VR E L R : Type} [Fintype VL] [Fintype VR] [Fintype E]
    [DecidableEq VL] [DecidableEq VR] [Fintype L] [Fintype R] (left : E → VL) (right : E → VR)
    (B : L → R → Qbar) : sidedValue left right B = bipartiteSum left right B := by
  unfold sidedValue bipartiteSum
  convert rfl

theorem signedIsingSum_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E) (S : V → Bool) (κ : Qbar) :
    signedIsingSum G S κ = siteInsertedIsingSum G (fun _ => κ) S := by
  unfold signedIsingSum siteInsertedIsingSum
  congr 1
  · convert rfl
  funext σ
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    generalize σ v = c
    generalize S v = b
    fin_cases c <;> cases b <;> simp only [Bool.false_eq_true, false_and, ite_false, pow_zero,
      ite_true, pow_one, true_and] <;> rfl

theorem sidedGraph_eq {VL VR E : Type} (left : E → VL) (right : E → VR) :
    sidedGraph left right = bipartiteGraph left right := rfl

theorem degree_eq {V E : Type} [Fintype E] (G : MultiGraph V E) (v : V) :
    degree G v = G.degree v := rfl

namespace Twins

variable {bits order : ℕ} (T : Twins bits order)

theorem vanishes_iff (d : ℕ) :
    T.Vanishes d ↔ ∀ a, phaseProfile T.phase T.magnitude 0 a d = 0 := by
  refine ⟨fun h a => h 0 a, fun h s a => ?_⟩
  have h0 := h a
  rw [← profile_eq_phaseProfile, T.laws, sign_zero, one_mul] at h0
  rw [T.laws, mul_smul, h0, smul_zero]

theorem localFactor_eq_explicitFactor (p : ℕ → Qbar) (d : ℕ) :
    T.localFactor p d = explicitFactor T.phase T.magnitude T.profileVector p d := by
  unfold localFactor explicitFactor
  by_cases h : T.Vanishes d
  · rw [ite_eq_left h, ite_eq_left ((T.vanishes_iff d).1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (T.vanishes_iff d).2 h)]

theorem phaseProfile_zero (a : Fin order) (d : ℕ) :
    phaseProfile T.phase T.magnitude 0 a d = T.multiplier d a • T.profileVector d := by
  rw [← profile_eq_phaseProfile, T.laws, sign_zero, one_mul]

theorem phaseProfile_sign (d : ℕ) (s : Fin bits → Fin 2) (a : Fin order) :
    phaseProfile T.phase T.magnitude s a d =
      signCharacter (K := Qbar) (T.signVector d) s • phaseProfile T.phase T.magnitude 0 a d := by
  rw [← profile_eq_phaseProfile, T.laws, T.phaseProfile_zero, smul_smul, sign_eq_signCharacter]

end Twins

/-! ### Theorem B (2) -/

theorem indexPowerSum_twinned {m : ℕ} {H : Fin m → Fin m → Qbar} {C : Type} [Fintype C]
    {D : C → C → Qbar} (T : Twinned H D) (a : Fin m) (d : ℕ) :
    indexPowerSum (fun x => (T.colour x).1) (fun x => T.phase (T.colour x).1 (T.colour x).2) a d =
      ∑ k, T.phase a k ^ d :=
  sum_filter_fst T.colour (fun a k => T.phase a k ^ d) a

theorem indexPowerSum_rows {m : ℕ} {H : Fin m → Fin m → Qbar} {L R : Type} [Fintype L]
    [Fintype R] {D : L → R → Qbar} (T : TwinnedBlock H D) (a : Fin m) (d : ℕ) :
    indexPowerSum (fun x => (T.rowColour x).1)
        (fun x => T.rowPhase (T.rowColour x).1 (T.rowColour x).2) a d =
      ∑ k, T.rowPhase a k ^ d :=
  sum_filter_fst T.rowColour (fun a k => T.rowPhase a k ^ d) a

theorem indexPowerSum_cols {m : ℕ} {H : Fin m → Fin m → Qbar} {L R : Type} [Fintype L]
    [Fintype R] {D : L → R → Qbar} (T : TwinnedBlock H D) (a : Fin m) (d : ℕ) :
    indexPowerSum (fun y => (T.colColour y).1)
        (fun y => T.colPhase (T.colColour y).1 (T.colColour y).2) a d =
      ∑ k, T.colPhase a k ^ d :=
  sum_filter_fst T.colColour (fun a k => T.colPhase a k ^ d) a

/-- **The value formula**, nonbipartite blocks. -/
theorem value_formula {X : Type} [Fintype X] {A : X → X → Qbar} (F : SymPlGH.Classification.NormalForm A) {C : Type}
    [Fintype C] {D : C → C → Qbar} (S : HadamardPart F D) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph V E) :
    SymPlGH.Classification.graphValue G A =
      F.scale ^ Fintype.card E * (∏ v, F.twins.localFactor S.factor (degree G v)) *
        (∏ j, signedIsingSum G (fun v => F.twins.signVector (degree G v) j) (F.coupling j)) *
        SymPlGH.Classification.graphValue G D := by
  classical
  have entry : ∀ y y', D y y' = 1 * S.twinned.phase (S.twinned.colour y).1 (S.twinned.colour y).2 *
      S.twinned.phase (S.twinned.colour y').1 (S.twinned.colour y').2 *
      F.toPaper.hadamard (S.twinned.colour y).1 (S.twinned.colour y').1 := by
    intro y y'
    have := S.twinned.toExpansion.entry y y'
    rw [show S.twinned.toExpansion.scale = 1 from S.scale_eq_one] at this
    exact this
  have key := F.toPaper.homSum_eq_explicit (D := D) one_ne_zero entry
    (ε := fun a d => F.twins.multiplier d a) (π := F.twins.profileVector) (c := S.factor)
    (Z := {d | F.twins.Vanishes d}) (fun a d => F.twins.phaseProfile_zero a d)
    (fun d hd a => hd 0 a) (fun d hd => S.powerSums.1 d hd)
    (fun a d => (indexPowerSum_twinned S.twinned a d).trans (S.powerSums.2 d a))
    F.twins.signVector (fun d s a => F.twins.phaseProfile_sign d s a) G
  rw [mul_right_comm _ _ (SymPlGH.Classification.graphValue G D), graphValue_eq_homSum, graphValue_eq_homSum G D, key,
    div_one]
  simp only [SymPlGH.Classification.NormalForm.toPaper, signedIsingSum_eq, degree_eq, Twins.localFactor_eq_explicitFactor]
  convert rfl using 3
  exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)

/-- **The value formula**, bipartite blocks. -/
theorem value_formula_bipartite {L R : Type} [Fintype L] [Fintype R] {B : L → R → Qbar}
    (F : SymPlGH.Classification.BipartiteNormalForm B) {L' R' : Type} [Fintype L'] [Fintype R'] {D : L' → R' → Qbar}
    (S : BipartiteHadamardPart F D) {VL VR E : Type} [Fintype VL] [Fintype VR] [Fintype E]
    (left : E → VL) (right : E → VR) :
    sidedValue left right B =
      F.scale ^ Fintype.card E *
        (∏ u, F.rows.localFactor S.rowFactor (degree (sidedGraph left right) (.inl u))) *
        (∏ w, F.cols.localFactor S.colFactor (degree (sidedGraph left right) (.inr w))) *
        (∏ j, signedIsingSum (sidedGraph left right)
          (fun v => Sum.elim
            (fun _ => F.rows.signVector (degree (sidedGraph left right) v) j)
            (fun _ => F.cols.signVector (degree (sidedGraph left right) v) j)
            v)
          (F.coupling j)) *
        sidedValue left right D := by
  classical
  have entry : ∀ y y', D y y' =
      1 * S.twinned.rowPhase (S.twinned.rowColour y).1 (S.twinned.rowColour y).2 *
      S.twinned.colPhase (S.twinned.colColour y').1 (S.twinned.colColour y').2 *
      F.toPaper.hadamard (S.twinned.rowColour y).1 (S.twinned.colColour y').1 := by
    intro y y'
    have := S.twinned.toExpansion.entry y y'
    rw [show S.twinned.toExpansion.scale = 1 from S.scale_eq_one] at this
    exact this
  have key := F.toPaper.bipartiteSum_eq_explicit (D := D) one_ne_zero entry
    (ε := fun a d => F.rows.multiplier d a) (π := F.rows.profileVector) (c := S.rowFactor)
    (Z := {d | F.rows.Vanishes d}) (fun a d => F.rows.phaseProfile_zero a d)
    (fun d hd a => hd 0 a) (fun d hd => S.rowPowerSums.1 d hd)
    (fun a d => (indexPowerSum_rows S.twinned a d).trans (S.rowPowerSums.2 d a))
    (ε' := fun a d => F.cols.multiplier d a) (π' := F.cols.profileVector) (c' := S.colFactor)
    (Z' := {d | F.cols.Vanishes d}) (fun a d => F.cols.phaseProfile_zero a d)
    (fun d hd a => hd 0 a) (fun d hd => S.colPowerSums.1 d hd)
    (fun a d => (indexPowerSum_cols S.twinned a d).trans (S.colPowerSums.2 d a))
    F.rows.signVector F.cols.signVector (fun d s a => F.rows.phaseProfile_sign d s a)
    (fun d s a => F.cols.phaseProfile_sign d s a) left right
  rw [mul_right_comm _ _ (sidedValue left right D), sidedValue_eq_bipartiteSum,
    sidedValue_eq_bipartiteSum left right D, key, div_one]
  have hsign : ∀ j, (fun v => Sum.elim
        (fun _ => F.rows.signVector ((bipartiteGraph left right).degree v) j)
        (fun _ => F.cols.signVector ((bipartiteGraph left right).degree v) j) v) =
      fun v => Sum.elim (fun _ => F.rows.signVector) (fun _ => F.cols.signVector) v
        ((bipartiteGraph left right).degree v) j := by
    intro j
    funext v
    cases v <;> rfl
  simp only [SymPlGH.Classification.BipartiteNormalForm.toPaper, signedIsingSum_eq, sidedGraph_eq, degree_eq,
    Twins.localFactor_eq_explicitFactor]
  simp only [hsign]
  convert rfl using 3
  exact congrArg (fun i => @Finset.univ _ i) (Subsingleton.elim _ _)

/-- **Theorem B (2).** -/
theorem theorem_b2 : TheoremB2 :=
  ⟨fun _ _ F => F.exists_hadamardPart, fun _ _ _ F => F.exists_hadamardPart,
    fun _ _ _ F _ _ _ S _ _ _ _ G => value_formula F S G,
    fun _ _ _ _ _ F _ _ _ _ _ S _ _ _ _ _ _ left right => value_formula_bipartite F S left right⟩

/-! ### Theorems C, D and E -/

/-- **Theorem C.** -/
theorem theoremC : TheoremC := by
  refine ⟨fun q P h => ?_, fun l r B P h hT => ?_⟩
  · obtain ⟨fp, hd⟩ := SymPlGH.Paper.twinned_hadamard_dichotomy.1 q P
      ((isTwinnedHadamard_iff _).1 h)
    rw [finiteType_iff_hasFiniteType]
    exact ⟨fp, hd⟩
  · have hP := eq_bipartiteDouble h
    obtain rfl := intoQbar_blockOfDouble h
    obtain ⟨fp, hd⟩ := SymPlGH.Paper.twinned_hadamard_dichotomy.2 l r P.field (blockOfDouble P)
      ((isTwinnedHadamardBlock_iff _).1 hT)
    rw [← hP] at fp hd
    rw [finiteTypeBlock_iff_hasFiniteTypeBlock]
    exact ⟨fp, hd⟩

/-- **Theorem D.** -/
theorem theoremD : TheoremD := by
  obtain ⟨test, htest, hc⟩ := SymPlGH.Paper.recognition_symmetric
  obtain ⟨test', htest', hc'⟩ := SymPlGH.Paper.recognition_block
  refine ⟨⟨test, htest, fun _ P h => ?_⟩, ⟨test', htest', fun l r B P h hT => ?_⟩⟩
  · rw [finiteType_iff_hasFiniteType]
    exact hc _ P ((isTwinnedHadamard_iff _).1 h)
  · have hP := eq_bipartiteDouble h
    obtain rfl := intoQbar_blockOfDouble h
    have := hc' l r P.field (blockOfDouble P) ((isTwinnedHadamardBlock_iff _).1 hT)
    rw [← hP] at this
    rw [finiteTypeBlock_iff_hasFiniteTypeBlock]
    exact this

/-- **Theorem E.** -/
theorem theoremE : TheoremE := fun _ P h =>
  SymPlGH.Paper.FiniteType.hasPolynomialTimeAlgorithm_of_denotation_frt P.denotation
    ((SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 ((finiteType_iff_paper _).1 h)) P rfl

end SymPlGH.Classification
