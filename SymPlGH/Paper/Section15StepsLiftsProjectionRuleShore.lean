module

public import SymPlGH.Paper.Section15StepsLiftsNeutralRelationRange
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRealisable
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsLiftsNatural
public import SymPlGH.Paper.Section15StepsLiftsRulesPadding
public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L4): the projection rule at the shores

At a place of the distinguished classes, for a realisable idempotent `E` of `𝒩 ⊗ T` that commutes with the two
actions, its padding `E⁺ = C (M ⊗ E ⊗ H) C^*` is a realisable idempotent of the padded string `T⁺` returning to the
place (`padIdem_realisable`, `padIdem_idem`, `returning_padIdem`, `padIdem_returning`). The strings of fine classes
pass its bent vector up to a map of the part of grade zero (the local neutral relation, (10d)), so by the map rule on
the ranges and the projection rule (150) their passages commute with `E⁺` on the part of grade zero
(`stringThrough_padded_projection`); compressed, so do the passages of every object of grade zero
(`GradeZeroRange.pass_comm_of_idem`). The padded projection rule gives (L4) (`rule_L4_shore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open WordChart
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

section Pad

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

/-- **The padding of a realisable map is realisable**, at a place. -/
theorem padIdem_realisable (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ)
    (hE : (shoreKindCharts M).Realisable sort T T E) :
    (shoreKindCharts M).Realisable sort (padded T) (padded T) (padIdem (K := Ks) (pc := pc) T E) := by
  have pC := padConc_realisable M xfer roots conj keep sort positive T
  have hM := (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((Ks).strCarrier [true])
    ((Ks).legString [true]) (legString_wire (M := M) C positive [true])
    (fun s => strCarrier_pass_mem_side M xfer C positive s [true])).1
  have hH := (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((Ks).strCarrier [false])
    ((Ks).legString [false]) (legString_wire (M := M) C positive [false])
    (fun s => strCarrier_pass_mem_side M xfer C positive s [false])).2
  refine (((pC.adjoint C conj keep).comp ((hM.tensor hE).tensor hH)).comp pC).of_eq ?_
  simp only [padIdem, legMs, legHs, Matrix.mul_assoc]

/-- **The padding of an idempotent that commutes with the two actions is idempotent.** -/
theorem padIdem_idem (hpc : IsPlace M sort pc) (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ)
    (hEE : E * E = E) (hEl : ∀ η, E * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * E)
    (hEr : ∀ η, E * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * E) :
    padIdem (K := Ks) (pc := pc) T E * padIdem (K := Ks) (pc := pc) T E = padIdem (K := Ks) (pc := pc) T E := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  have hc := padConc_padIdem (K := Ks) (pc := pc) T E hEl hEr hP hQ
  have hW : ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ legHs Ks sort pc) *
      ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) = (legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.one_mul]
  have hWW : ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) =
      (legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hQ, hEE]
  conv_lhs => arg 2; rw [padIdem]
  calc padIdem (K := Ks) (pc := pc) T E * (padConc Ks sort T * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) *
        (padConc Ks sort T)ᴴ)
      = padIdem (K := Ks) (pc := pc) T E * padConc Ks sort T *
          ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ legHs Ks sort pc) *
          ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) * (padConc Ks sort T)ᴴ := by
        rw [Matrix.mul_assoc (padIdem (K := Ks) (pc := pc) T E * padConc Ks sort T), hW]
        simp only [Matrix.mul_assoc]
    _ = padConc Ks sort T * ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) *
          ((legMs (q := q) sort pc ⊗ₖ E) ⊗ₖ legHs Ks sort pc) * (padConc Ks sort T)ᴴ := by rw [← hc]
    _ = _ := by rw [Matrix.mul_assoc (padConc Ks sort T), hWW]; rfl

/-- **The padding lands in the padded string returning to the place**: `T⁺ E⁺ = E⁺`. -/
theorem returning_padIdem (hpc : IsPlace M sort pc) (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ) :
    returning Ks sort pc (padded T) * padIdem (K := Ks) (pc := pc) T E = padIdem (K := Ks) (pc := pc) T E := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  unfold padIdem
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, returning_padConc, Matrix.mul_assoc (padConc Ks sort T),
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.one_mul]

/-- **The padding is cut by the padded string returning to the place on the source**: `E⁺ T⁺ = E⁺`. -/
theorem padIdem_returning (hpc : IsPlace M sort pc) (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ) :
    padIdem (K := Ks) (pc := pc) T E * returning Ks sort pc (padded T) = padIdem (K := Ks) (pc := pc) T E := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc := (hl _).2
  have hQh : (legHs Ks sort pc)ᴴ = legHs Ks sort pc := (hr _ _).2
  have hCQ : (padConc Ks sort T)ᴴ * returning Ks sort pc (padded T) =
      ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ legHs Ks sort pc) *
        (padConc Ks sort T)ᴴ := by
    have k := congrArg conjTranspose (returning_padConc Ks sort pc T)
    simpa only [conjTranspose_mul, returning_herm_of hpc, conjTranspose_kronecker, conjTranspose_one, hPh, hQh]
      using k
  unfold padIdem
  rw [Matrix.mul_assoc, hCQ, ← Matrix.mul_assoc, Matrix.mul_assoc (padConc Ks sort T), ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.mul_one]

end Pad

section Proj

/-- A passage whose entries are all the identity commutes with every map of the wire. -/
theorem passage_comm_of_blocks_one {T Dd : Type} [Fintype T] [DecidableEq T] [Fintype Dd] [DecidableEq Dd]
    (c : Matrix (T × Dd) (Dd × T) ℂ) (h : ∀ a b, passageBlock c a b = 1) (A : Matrix T T ℂ) :
    c * ((1 : Matrix Dd Dd ℂ) ⊗ₖ A) = (A ⊗ₖ (1 : Matrix Dd Dd ℂ)) * c := by
  have e : ∀ a b t t', c (t, a) (b, t') = if t = t' then 1 else 0 := by
    intro a b t t'
    have k := congrFun (congrFun (h a b) t) t'
    simpa [passageBlock, Matrix.one_apply] using k
  ext ⟨t, a⟩ ⟨b, t'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, e, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

/-- **The projection rule for the strings through the padded strings** (Lemma 15.41 on the ranges): for a realisable
idempotent `E⁺` of the padded string `T⁺` returning to the place, the passage of a string of fine classes commutes
with `E⁺` on the part of grade zero. -/
theorem stringThrough_padded_projection (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (T : List Bool)
    (Ep : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)
    (hEr : (shoreKindCharts M).Realisable sort (padded T) (padded T) Ep) (hEE : Ep * Ep = Ep)
    (hQE : returning Ks sort pc (padded T) * Ep = Ep) (hEQ : Ep * returning Ks sort pc (padded T) = Ep)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringThrough M d sort pc FP T L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Ep) *
        (Pz.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      (Ep ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringThrough M d sort pc FP T L *
        (Pz.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  by_cases hE0 : Ep = 0
  · subst hE0
    simp only [Matrix.kronecker_zero, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
  cases L with
  | nil =>
      rw [passage_comm_of_blocks_one _ (fun a b => FinePassedWire.stringPass_nil_block _ a b) Ep]
  | cons l L' =>
      obtain ⟨-, -, hcent⟩ := isPlace_facts hpc
      let W := (FP T).toOn (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
        (returning_herm_of hpc _) (returning_idem_of hpc _)
        (fun η => returning_comm (shoreKindCharts M) sort pc _ hcent η)
      have hW : finePassOfOn W = paddedFinePass M d sort pc FP T := by
        funext b; cases b <;> rfl
      have hc := finePassOfOn_onRange W
      obtain ⟨U, hUP, hneu⟩ := local_neutralRelation_onRange_all lxfer W W Ep hEr (by rw [hQE, hEQ]) hE0 (l :: L') Pz
      have hmap := string_map_rule_range (returning_herm_of hpc _) (returning_idem_of hpc _)
        (returning_herm_of hpc _) (returning_idem_of hpc _) hc hc l L' Ep hEQ hQE Pz.P (U * Pz.P) hneu
      rw [hW] at hmap
      have hcut : stringThrough M d sort pc FP T (l :: L') *
          ((1 : Matrix (stringWire d (l :: L')) (stringWire d (l :: L')) ℂ) ⊗ₖ returning Ks sort pc (padded T)) =
          stringThrough M d sort pc FP T (l :: L') :=
        mul_kron_of_blocks_right fun a b => (string_blocks_support (paddedFinePass_onRange (FP := FP) T) l L' a b).2
      have hunit := (cutStringThrough_unitary (FP := FP) T (l :: L')).1
      simp only [cutStringThrough, hcut] at hunit
      exact projection_rule_range _ hunit hEE hE0 hQE Pz.idem hUP hmap

/-- **The passage of an object of grade zero through `T⁺` commutes with a realisable idempotent of `T⁺`** returning
to the place (the projection rule, compressed to the object). -/
theorem GradeZeroRange.pass_comm_of_idem (lxfer : LocalToFine D period M.X hl hr)
    (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) (X : GradeZeroRange M d sort pc FP) (T : List Bool)
    (Ep : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)
    (hEr : (shoreKindCharts M).Realisable sort (padded T) (padded T) Ep) (hEE : Ep * Ep = Ep)
    (hQE : returning Ks sort pc (padded T) * Ep = Ep) (hEQ : Ep * returning Ks sort pc (padded T) = Ep) :
    X.pass T * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Ep) = (Ep ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.pass T := by
  have key := stringThrough_padded_projection (FP := FP) lxfer xfer roots conj keep positive hpc T Ep hEr hEE hQE hEQ
    X.word X.part
  have hPι : X.part.P * X.incl = X.incl := by
    rcases X.admitted with h | h
    · rw [← h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
    · have k := congrArg (fun A => A * X.incl) h.1
      simp only [Matrix.mul_assoc, X.iso, Matrix.mul_one] at k
      exact k
  set c := stringThrough M d sort pc FP T X.word with hc
  set Q := returning Ks sort pc (padded T) with hQ
  have e1 : ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Ep) =
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Ep) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hQE, hEQ]
  have e4 : (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
      (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hPι, Matrix.one_mul]
  have e2 : (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Ep) =
      ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Ep) *
        ((X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ))) := by
    rw [e4, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have e3 : ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) *
      (Ep ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) =
      (Ep ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  unfold GradeZeroRange.pass
  rw [← hc, ← hQ]
  calc ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) * c *
        (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Ep)
      = ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) *
          (c * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ Ep) *
            (X.part.P ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ))) *
          (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
          ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q), e1, ← Matrix.mul_assoc,
          Matrix.mul_assoc _ (X.incl ⊗ₖ _), e2]
        simp only [Matrix.mul_assoc]
    _ = (Ep ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
          (((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) * c *
            (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *
            ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ Q)) := by
        rw [key]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc _ (Ep ⊗ₖ _), e3, ← Matrix.mul_assoc (X.part.P ⊗ₖ _), e4]
        simp only [Matrix.mul_assoc]

/-- **Rule (L4), the projection rule** (Lemma 15.43, (15.relrule)), at the shores, for the lifts of the objects of
grade zero: at a place of the distinguished classes, for every realisable idempotent `E` of `𝒩 ⊗ T` that commutes
with the two actions, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`. -/
theorem rule_L4_shore_succ (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) (hpc : IsPlace M sort pc) {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) :
    rule_L4 Y := by
  intro T E hEreal hEE hEc
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have hEl : ∀ η, E * adjLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * E := fun η => (hEc η).1
  have hEr : ∀ η, E * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * E := fun η => (hEc η).2
  exact liftPassage_relRule_of_padIdem Y.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH hP hQ T (Y.isPass T) E
    hEl hEr (GradeZeroRange.pass_comm_of_idem lxfer xfer roots conj keep positive hpc X T _
      (padIdem_realisable xfer roots conj keep positive hpc T E hEreal) (padIdem_idem hpc T E hEE hEl hEr)
      (returning_padIdem hpc T E) (padIdem_returning hpc T E))

end Proj

/-- **Rule (L4), the projection rule** (Lemma 15.43, (15.relrule)), at the shores: at a place of the distinguished
classes, the lift of every object of grade zero satisfies (L4). -/
theorem rule_L4_shore (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (positive : 0 < q) {d : FineCodeData M.X S.charts.right S.charts.left} {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) : rule_L4 Y := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
    have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  exact rule_L4_shore_succ lxfer xfer roots conj keep positive hpc Y

end SymPlGH.Paper.Section15Steps
