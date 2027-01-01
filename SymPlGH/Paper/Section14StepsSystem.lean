module

public import SymPlGH.Paper.Section14StepsSystemTypes
public import SymPlGH.Paper.Section14StepsDiagReadoutRight
public import SymPlGH.Paper.Section14WireSystemDualReadout
public import SymPlGH.Paper.Section14StepsWeightMatrices

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire system of Lemma 14.19 (Section 14.6, `The wire types and (W1) to (W4)')

The base wire types are the two strings `ℂ = 𝕎^{(1)} ℕ_R` and `ℂ' = 𝕎^{(1)} ℕ_L`, where `ℕ_s` is the algebra of
the side `s` as a displacement wire with the passage of the other colour formed with the exponents `-1, 1`; for
each weight its string `𝕏_f` taken as one wire; and the displacement wires of Step 4 of each side with the
passage of the other colour formed with the exponents `1, 1`. With their duals they are the wire types of the
system. The listed readouts are the readouts `k_f` of the weights, the diagonals of the displacement wires and the
unit readouts. The displacement wires of Step 4 are closed under `𝕄 ↦ 𝕄^*`, and `𝕄^∨` is identified with `𝕄^*` by
the pairing `tr(Z X)`; so the diagonal of each displacement wire `𝕄` of Step 4 is listed on `𝕄` (`diagForm`) and,
as the diagonal of `𝕄^*` in the dual basis, on `𝕄^∨` (`dualDiagForm`, the readout of law (B2)).

* `SystemInputs` : the data of Lemmas 14.15, 14.17 and 14.18 that the system uses: the square classes with the
  passages of `𝕎^{(e)}` and their matched vectors, the algebras of the two sides as displacement wires, and for
  each weight its displacement wire `𝕄̂_f`, its projection `P_Y` and its isometry `J` with (14.Jleft) and the
  matched vectors;
* `SystemInputs.system` : the wire system, with (W1)–(W4) (`unitL_isReadoutL`, `unitR_isReadoutR` for the unit
  readouts, `diag_isReadoutL`, `diag_isReadoutR`, `dualDiag_isReadoutL`, `dualDiag_isReadoutR` for the diagonals).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsFiveWire
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Pab_one_mulVec [Nonempty ι] {C : Matrix ι ι ℂ} (h1 : (pw C 1).IsHadamard) (z x : ι) :
    Pab C 1 1 z x *ᵥ (fun _ => (1 : ℂ)) = if z = x then (fun _ => (1 : ℂ)) else (0 : ι → ℂ) := by
  have hn := card_ne_zero_of_had (ι := ι) x
  funext y
  have e : (Pab C 1 1 z x *ᵥ fun _ => (1 : ℂ)) y =
      (Fintype.card ι : ℂ)⁻¹ * rho C 1 1 x z y * ∑ i, star (rho C 1 1 x z i) := by
    simp only [Pab, rankOne, mulVec, dotProduct, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_one,
      Pi.star_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : ∑ i, star (rho C 1 1 x z i) = if x = z then (Fintype.card ι : ℂ) else 0 := by
    simp only [rho, star_mul', star_star]
    rw [← had_row h1 x z]
    rfl
  rw [e, hs]
  by_cases h : z = x
  · subst h
    simp only [ite_true]
    have := had_abs h1 z y
    simp only [rho]
    rw [show star (pw C 1 z y) = conj (pw C 1 z y) from rfl, mul_comm _ (Fintype.card ι : ℂ), ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul, this]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem unitL_isReadoutL [Nonempty ι] {C : Matrix ι ι ℂ} (h1 : (pw C 1).IsHadamard) :
    IsReadoutL C WireType.empty (fun _ _ => (1 : ℂ)) := by
  refine ⟨fun z x => ?_, fun yh y => ?_⟩
  · change (fun _ : Unit => (1 : ℂ)) ᵥ* (if z = x then (1 : Matrix Unit Unit ℂ) else 0) =
      if x = z then (fun _ => (1 : ℂ)) else (0 : Unit → ℂ)
    by_cases h : z = x
    · subst h; simp
    · simp [h, Ne.symm h]
  · change Pp C 1 1 yh y * (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℂ)) =
      (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℂ)) * (if yh = y then (1 : Matrix Unit Unit ℂ) else 0)
    ext x u
    have := congrFun (SymPlGH.Paper.StepsBaseVector.Pp_mulVec_one h1 yh y) x
    simp only [mulVec, dotProduct, mul_one] at this
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_one, Fintype.sum_unique, one_mul, this]
    split_ifs <;> simp

theorem unitR_isReadoutR [Nonempty ι] {C : Matrix ι ι ℂ} (h1 : (pw C 1).IsHadamard) :
    IsReadoutR C WireType.empty (fun _ _ => (1 : ℂ)) := by
  refine ⟨fun yh y => ?_, fun z x => ?_⟩
  · change (fun _ : Unit => (1 : ℂ)) ᵥ* (if yh = y then (1 : Matrix Unit Unit ℂ) else 0) =
      if y = yh then (fun _ => (1 : ℂ)) else (0 : Unit → ℂ)
    by_cases h : yh = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · change Pab C 1 1 z x * (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℂ)) =
      (Matrix.of fun (_ : ι) (_ : Unit) => (1 : ℂ)) * (if z = x then (1 : Matrix Unit Unit ℂ) else 0)
    ext y u
    have := congrFun (Pab_one_mulVec h1 z x) y
    simp only [mulVec, dotProduct, mul_one] at this
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_one, Fintype.sum_unique, one_mul, this]
    split_ifs <;> simp

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The data of Lemmas 14.15, 14.17 and 14.18 used by the system**: the square classes `Q` with the passages
of `𝕎^{(e)}` (odd `e`) and their matched vectors; the algebras of the two sides as displacement wires `ℕ_L`,
`ℕ_R` with the passages formed with the exponents `-1, 1`; and for each weight of the right side (at the
half-degree `jR w`) and of the left side (at `jL w`) its displacement wire, projection and isometry, with the
facts of Lemma 14.18. -/
structure SystemInputs (C : Matrix ι ι ℂ) (Q : SquareClasses C Cl) {WL WR : Type} (jL : WL → ℕ)
    (jR : WR → ℕ) where
  hne : Nonempty ι
  hC : C.IsHadamard
  h1 : (pw C 1).IsHadamard
  /-- `𝕎^{(e)}` for odd `e`. -/
  hadW : ∀ e : ℤ, Odd e → (pw C e).IsHadamard
  passW : ∀ e : ℤ, Odd e → (sqType Q e).IsPassed
  runsW : ∀ e : ℤ, Odd e → RunsFrom C (Q.Lsq e) (Q.Rsq e) e (e - 2)
  commW : ∀ e : ℤ, Odd e → ∀ x z, Q.eW * Q.eWᴴ * Pab C e (e - 2) x z = Pab C e (e - 2) x z * (Q.eW * Q.eWᴴ)
  commW' : ∀ e : ℤ, Odd e → ∀ yh y, Q.T * Q.Tᴴ * Pab' C e (e - 2) yh y = Pab' C e (e - 2) yh y * (Q.T * Q.Tᴴ)
  matchedR : ∀ e : ℤ, Odd e → ∀ y, Matched (Q.Rsq e) (phiR Q y) y
  matchedL : ∀ e : ℤ, Odd e → ∀ x, Matched (Q.Lsq e) (Q.pv x) x
  /-- The algebras of the sides. -/
  rL : ℕ
  dL : ℕ
  rR : ℕ
  dR : ℕ
  [nzL : NeZero rL]
  [nzR : NeZero rR]
  AL : SideAlgebra ι rL dL
  AR : SideAlgebra ι rR dR
  NL : DisplacementWire AL
  NR : DisplacementWire AR
  passNL : (dispType NL C (-1) 1).IsPassed
  runsNL : RunsFrom C (dispType NL C (-1) 1).L (dispType NL C (-1) 1).R (-1) 1
  passNR : (dispTypeR NR C 1 (-1)).IsPassed
  runsNR : RunsFrom C (dispTypeR NR C 1 (-1)).L (dispTypeR NR C 1 (-1)).R (-1) (-(-1))
  /-- The weights of the right side, read off displacement wires of the left side. -/
  MR : WR → DisplacementWire AL
  JR : ∀ w, Matrix (Fin rL) ι ℂ
  PYR : WR → Matrix ι ι ℂ
  passMR : ∀ w, (dispType (MR w) C (3 + 2 * jR w - 2) 1).IsPassed
  memMR : ∀ w yh y g, kap C (3 + 2 * jR w - 2) 1 yh y (basis (MR w) g) ∈
    Submodule.span ℂ (Set.range (basis (MR w)))
  hPHR : ∀ w, (PYR w)ᴴ = PYR w
  hPIR : ∀ w, PYR w * PYR w = PYR w
  hJR : ∀ w, (JR w)ᴴ * JR w = PYR w
  commR : ∀ w z x, PYR w * Pab C (3 + 2 * jR w - 2) 1 z x = Pab C (3 + 2 * jR w - 2) 1 z x * PYR w
  leftR : ∀ w z x, StepsDisplacement.pass (MR w) z x * JR w =
    JR w * (PYR w * Pab C (3 + 2 * jR w - 2) 1 z x * PYR w)
  matchR : ∀ w y, Matched (compression (MR w) C (3 + 2 * jR w - 2) 1) (JR w *ᵥ (PYR w *ᵥ Pi.single y 1)) y
  /-- The weights of the left side, read off displacement wires of the right side. -/
  ML : WL → DisplacementWire AR
  JL : ∀ w, Matrix (Fin rR) ι ℂ
  PYL : WL → Matrix ι ι ℂ
  passML : ∀ w, (dispTypeR (ML w) C (2 * jL w - 1) (-1)).IsPassed
  memML : ∀ w yh y g, kap Cᵀ (2 * jL w - 1) (-1) yh y (basis (ML w) g) ∈
    Submodule.span ℂ (Set.range (basis (ML w)))
  hadTL : ∀ w, (pw Cᵀ (2 * jL w - 1)).IsHadamard ∧ (pw Cᵀ (-1)).IsHadamard
  runsML : ∀ w, RunsFrom C (dispTypeR (ML w) C (2 * jL w - 1) (-1)).L (dispTypeR (ML w) C (2 * jL w - 1) (-1)).R
    (1 - 2 * jL w) 1
  hPHL : ∀ w, (PYL w)ᴴ = PYL w
  hPIL : ∀ w, PYL w * PYL w = PYL w
  hJL : ∀ w, (JL w)ᴴ * JL w = PYL w
  hermL : ∀ w yh y, (Pab' C (1 - 2 * jL w) 1 yh y)ᴴ = Pab' C (1 - 2 * jL w) 1 yh y
  commL : ∀ w yh y, PYL w * Pab' C (1 - 2 * jL w) 1 yh y = Pab' C (1 - 2 * jL w) 1 yh y * PYL w
  leftL : ∀ w yh y, StepsDisplacement.pass (ML w) yh y * JL w =
    JL w * (PYL w * Pab' C (1 - 2 * jL w) 1 yh y * PYL w)
  matchL : ∀ w x, Matched (compression (ML w) Cᵀ (2 * jL w - 1) (-1)) (JL w *ᵥ (PYL w *ᵥ Pi.single x 1)) x
  /-- The right weights run back: `𝕄̂_f` runs from `2j+1` to `1`. -/
  runsMR : ∀ w, RunsFrom C (dispType (MR w) C (3 + 2 * jR w - 2) 1).L (dispType (MR w) C (3 + 2 * jR w - 2) 1).R
    (3 + 2 * jR w - 2) 1
  /-- The displacement wires of Step 4 of the two sides, finitely many, with the passage of the other colour
  formed with the exponents `1, 1` (for the right side in the transposed form, the exponents `-1, -1` of `Cᵀ`). -/
  kL : ℕ
  kR : ℕ
  DL : Fin kL → DisplacementWire AL
  DR : Fin kR → DisplacementWire AR
  memDL : ∀ i yh y g, kap C 1 1 yh y (basis (DL i) g) ∈ Submodule.span ℂ (Set.range (basis (DL i)))
  memDR : ∀ i yh y g, kap Cᵀ (-1) (-1) yh y (basis (DR i) g) ∈ Submodule.span ℂ (Set.range (basis (DR i)))
  runsDR : ∀ i, RunsFrom C (dispTypeR (DR i) C (-1) (-1)).L (dispTypeR (DR i) C (-1) (-1)).R 1 1
  /-- The algebras of the sides are carried into themselves by the passages of the other colour formed with the
  exponents `-1, 1`. -/
  memNL : ∀ yh y g, kap C (-1) 1 yh y (basis NL g) ∈ Submodule.span ℂ (Set.range (basis NL))
  memNR : ∀ yh y g, kap Cᵀ 1 (-1) yh y (basis NR g) ∈ Submodule.span ℂ (Set.range (basis NR))
  /-- The weights: `P_Y f = f`, and `J e_y = c conj V_y` with `c ≠ 0` in the basis of `𝕄̂_f`. -/
  fL : WL → ι → ℂ
  fR : WR → ι → ℂ
  hPL : ∀ w, PYL w *ᵥ fL w = fL w
  hPR : ∀ w, PYR w *ᵥ fR w = fR w
  colL : ∀ w, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, elt (ML w) (fun g => JL w g x) =
    c • (StepsWeight.Vm (pw Cᵀ (2 * jL w - 1)) (pw Cᵀ (-1)) (fL w) x).map conj
  colR : ∀ w, ∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt (MR w) (fun g => JR w g y) =
    c • (StepsWeight.Vm (pw C (3 + 2 * jR w - 2)) (pw C 1) (fR w) y).map conj

attribute [instance] SystemInputs.nzL SystemInputs.nzR

namespace SystemInputs

variable {C : Matrix ι ι ℂ} {Q : SquareClasses C Cl} {WL WR : Type} [Fintype WL] [Fintype WR]
  {jL : WL → ℕ} {jR : WR → ℕ} (I : SystemInputs C Q jL jR)

/-- The base wire types: the class wires and the strings of the weights, each taken as one wire. -/
def baseType : Bool ⊕ (WL ⊕ WR) ⊕ (Fin I.kL ⊕ Fin I.kR) → WireType ι
  | Sum.inl false => classTypeL Q I.NR
  | Sum.inl true => classTypeR Q I.NL
  | Sum.inr (Sum.inl (Sum.inl w)) => chainL Q 1 (jL w) (dispTypeR (I.ML w) C (2 * jL w - 1) (-1))
  | Sum.inr (Sum.inl (Sum.inr w)) => chainR Q 3 (jR w) (dispType (I.MR w) C (3 + 2 * jR w - 2) 1)
  | Sum.inr (Sum.inr (Sum.inl i)) => dispType (I.DL i) C 1 1
  | Sum.inr (Sum.inr (Sum.inr i)) => dispTypeR (I.DR i) C (-1) (-1)

theorem odd_add (i : ℕ) : Odd ((3 : ℤ) + 2 * i) := ⟨i + 1, by ring⟩
theorem odd_sub (i : ℕ) : Odd ((1 : ℤ) - 2 * i) := ⟨-i, by ring⟩

theorem baseType_isPassed : ∀ t, (I.baseType t).IsPassed
  | Sum.inl false => WireType.isPassed_join (I.passW 1 odd_one) I.passNR
  | Sum.inl true => WireType.isPassed_join (I.passW 1 odd_one) I.passNL
  | Sum.inr (Sum.inl (Sum.inl w)) => chainL_isPassed Q (jL w) 1 (fun i _ => I.passW _ (odd_sub i)) (I.passML w)
  | Sum.inr (Sum.inl (Sum.inr w)) => chainR_isPassed Q (jR w) 3 (fun i _ => I.passW _ (odd_add i)) (I.passMR w)
  | Sum.inr (Sum.inr (Sum.inl i)) => by
    have := I.hne; exact dispType_isPassed (I.DL i) I.h1 I.h1 (I.memDL i)
  | Sum.inr (Sum.inr (Sum.inr i)) => by
    have := I.hne
    have hm : (pw Cᵀ (-1)).IsHadamard := by rw [pw_transpose]; exact (I.hadW _ ⟨-1, by norm_num⟩).transpose
    exact dispTypeR_isPassed (M := I.DR i) hm hm (I.memDR i)

theorem baseType_runsFrom : ∀ t, RunsFrom C (I.baseType t).L (I.baseType t).R 1 1
  | Sum.inl false => classTypeL_runsFrom Q I.NR (I.runsW 1 odd_one) I.runsNR
  | Sum.inl true => classTypeR_runsFrom Q I.NL (I.runsW 1 odd_one) I.runsNL
  | Sum.inr (Sum.inl (Sum.inl w)) => chainL_runsFrom Q (jL w) 1 (fun i _ => I.runsW _ (odd_sub i)) (I.runsML w)
  | Sum.inr (Sum.inr (Sum.inl i)) => by
    have := I.hne; exact dispType_runsFrom (I.DL i) I.h1 I.h1 (I.memDL i)
  | Sum.inr (Sum.inr (Sum.inr i)) => I.runsDR i
  | Sum.inr (Sum.inl (Sum.inr w)) => by
    have := chainR_runsFrom (top := dispType (I.MR w) C (3 + 2 * jR w - 2) 1) Q (jR w) 3
      (fun i _ => I.runsW _ (odd_add i)) (I.runsMR w)
    rw [show (3 : ℤ) - 2 = 1 by norm_num] at this
    exact this

theorem had_sub (I : SystemInputs C Q jL jR) (i : ℕ) : (pw C ((1 : ℤ) - 2 * i - 2)).IsHadamard := by
  have e : (1 : ℤ) - 2 * i - 2 = 1 - 2 * ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e]
  exact I.hadW _ (odd_sub (i + 1))

/-- **The wire system of Lemma 14.19**: the base types, the readouts `k_f` of the weights and the unit
readouts. -/
def system : WireSystem C where
  T := Bool ⊕ (WL ⊕ WR) ⊕ (Fin I.kL ⊕ Fin I.kR)
  type := I.baseType
  RL := Option (WL ⊕ (Fin I.kL ⊕ Fin I.kL))
  stringL := fun i => match i with
    | none => []
    | some (Sum.inl w) => [(Sum.inr (Sum.inl (Sum.inl w)), false)]
    | some (Sum.inr (Sum.inl i)) => [(Sum.inr (Sum.inr (Sum.inl i)), false)]
    | some (Sum.inr (Sum.inr i)) => [(Sum.inr (Sum.inr (Sum.inl i)), true)]
  readL := fun i => match i with
    | none => fun _ _ => (1 : ℂ)
    | some (Sum.inl w) => chainFormL Q (phiL Q) (psiJ (I.JL w)) 1 (jL w)
    | some (Sum.inr (Sum.inl i)) => diagForm (I.DL i)
    | some (Sum.inr (Sum.inr i)) => dualDiagForm (I.DL i)
  RR := Option (WR ⊕ (Fin I.kR ⊕ Fin I.kR))
  stringR := fun i => match i with
    | none => []
    | some (Sum.inl w) => [(Sum.inr (Sum.inl (Sum.inr w)), false)]
    | some (Sum.inr (Sum.inl i)) => [(Sum.inr (Sum.inr (Sum.inr i)), false)]
    | some (Sum.inr (Sum.inr i)) => [(Sum.inr (Sum.inr (Sum.inr i)), true)]
  readR := fun i => match i with
    | none => fun _ _ => (1 : ℂ)
    | some (Sum.inl w) => chainFormR Q (phiR Q) (psiJ (I.JR w)) 3 (jR w)
    | some (Sum.inr (Sum.inl i)) => diagForm (I.DR i)
    | some (Sum.inr (Sum.inr i)) => dualDiagForm (I.DR i)
  W1 := ⟨I.hC, by have := I.hne; exact Fintype.card_pos⟩
  W2 := I.baseType_isPassed
  W3 := I.baseType_runsFrom
  W4L := fun i => match i with
    | none => by have := I.hne; exact unitL_isReadoutL I.h1
    | some (Sum.inr (Sum.inl i)) => by have := I.hne; exact diag_isReadoutL I.h1 (I.DL i) (I.memDL i)
    | some (Sum.inr (Sum.inr i)) => by have := I.hne; exact dualDiag_isReadoutL I.h1 (I.DL i) (I.memDL i)
    | some (Sum.inl w) => by
      have := I.hne
      exact kfL_isReadoutL Q (jL w)
        (fun i _ => ⟨I.had_sub i, I.commW' _ (odd_sub i)⟩)
        (fun i _ => ⟨(I.passW _ (odd_sub i)).1, I.matchedL _ (odd_sub i)⟩)
        (I.ML w) _ _ (I.hadTL w).1 (I.hadTL w).2 (I.memML w) (I.JL w) (I.PYL w) (I.hPHL w) (I.hPIL w) (I.hJL w)
        (I.hermL w) (I.commL w) (I.leftL w) (I.matchL w)
  W4R := fun i => match i with
    | none => by have := I.hne; exact unitR_isReadoutR I.h1
    | some (Sum.inr (Sum.inl i)) => by
      have := I.hne
      have hm : (pw Cᵀ (-1)).IsHadamard := by rw [pw_transpose]; exact (I.hadW _ ⟨-1, by norm_num⟩).transpose
      exact diag_isReadoutR I.hC hm (I.DR i) (I.memDR i)
    | some (Sum.inr (Sum.inr i)) => by
      have := I.hne
      have hm : (pw Cᵀ (-1)).IsHadamard := by rw [pw_transpose]; exact (I.hadW _ ⟨-1, by norm_num⟩).transpose
      exact dualDiag_isReadoutR I.hC hm (I.DR i) (I.memDR i)
    | some (Sum.inl w) => by
      have := I.hne
      exact kfR_isReadoutR Q (jR w) (fun i _ => ⟨I.hadW _ (odd_add i), I.commW _ (odd_add i)⟩)
        (fun i _ => I.matchedR _ (odd_add i)) (I.MR w)
        (I.hadW _ (by rw [show (3 : ℤ) + 2 * jR w - 2 = 1 + 2 * jR w by ring]; exact ⟨jR w, by ring⟩)) I.h1
        (I.memMR w) (I.JR w) (I.PYR w) (I.hPHR w) (I.hPIR w) (I.hJR w) (I.commR w) (I.leftR w) (I.matchR w)
  unitL := ⟨none, rfl, fun _ _ => rfl⟩
  unitR := ⟨none, rfl, fun _ _ => rfl⟩

end SystemInputs

end SymPlGH.Paper.StepsWireSystem
