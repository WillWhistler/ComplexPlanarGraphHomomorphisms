module

public import SymPlGH.Paper.Section15PiecesT3_1572Targets
public import SymPlGH.Paper.Section15PiecesT3_1572GapHarcAlg

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the word of `T₂` passes the arcs, in coordinates

* `wordStrPass n U`: the passage of a word `U` of bundles through the string `(Vᵛ V)^n`, letter by letter, each
  bundle passing the whole string;
* `wordStrPass_succ`: the same passage taken doubled wire by doubled wire (the word passing one doubled wire, then the
  rest of the string); `PWs_eq_wordStrPass`: the blocks `PWs` are its entries;
* `arcVecPass_bundle`: a bundle passes the vector `C a 1` of an arc `a` that its lift passes ((15.arcpass));
* `arcVecPass_word`: so does every word, letter after letter;
* `wordArcCoeff_of_arcPassLift`, `wordArcCoeff_holds`: the coefficient form `WordArcCoeff` of (15.arcpass).

Paper: Lemma 15.76, (15.arcpass) and the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wf" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bP" => bundlePassB M xfer roots conj keep positive d

set_option quotPrecheck false in
set_option hygiene false in
local notation "LW" => liftWordPassDW M xfer roots conj keep positive d hpc

/-! ### The passage of a word through a string, letter by letter -/

/-- **The passage of a word of bundles through the string `(Vᵛ V)^n`, letter by letter**: from `X̲₁ ⊗ ⋯ ⊗ X̲ₘ ⊗ T`
to `T ⊗ X̲₁ ⊗ ⋯ ⊗ X̲ₘ`, the last letter passing first, each bundle passing the whole string. -/
def wordStrPass (n : ℕ) : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    Matrix (strType q (doubledWord n) × WL U) (WL U × strType q (doubledWord n)) ℂ
  | [] => Matrix.of fun p r => if p.1 = r.2 then 1 else 0
  | B :: U => Matrix.of fun p r => ∑ y₂, bP B (doubledWord n) (p.1, p.2.1) (r.1.1, y₂) * wordStrPass n U (y₂, p.2.2) (r.1.2, r.2)

theorem wordStrPass_cons_apply (n : ℕ) (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) (y : strType q (doubledWord n)) (l'' : B.L)
    (w'' : WL U) (l : B.L) (w : WL U) (y' : strType q (doubledWord n)) :
    wordStrPass M xfer roots conj keep positive d hpc n (B :: U) (y, (l'', w'')) ((l, w), y') =
      ∑ y₂, bP B (doubledWord n) (y, l'') (l, y₂) * wordStrPass M xfer roots conj keep positive d hpc n U (y₂, w'') (w, y') :=
  rfl

theorem liftWordPassDW_cons_apply (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) (y₁ : strType q [false, true]) (m : B.L) (w' : WL U)
    (l : B.L) (w : WL U) (y₁' : strType q [false, true]) :
    LW (B :: U) (y₁, (m, w')) ((l, w), y₁') = ∑ a, bP B [false, true] (y₁, m) (l, a) * LW U (a, w') (w, y₁') := by
  simp [liftWordPassDW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply]

theorem arcVec_sum_unit (f : strType q (doubledWord 0) → ℂ) : ∑ y, f y = f () :=
  Fintype.sum_unique (ι := Unit) f

theorem arcVec_sum_wordNil (f : WL [] → ℂ) : ∑ y, f y = f () :=
  Fintype.sum_unique (ι := Unit) f

theorem arcVec_sum_wordCons (B : LiftObj M xfer roots conj keep positive d hpc)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) (g : WL (B :: U) → ℂ) :
    ∑ p, g p = ∑ m : B.L, ∑ w : WL U, g (m, w) :=
  Fintype.sum_prod_type g

include lxfer in
/-- The passage of a bundle through the empty string is the exchange. -/
theorem bundlePassB_doubledWord_zero (B : LiftObj M xfer roots conj keep positive d hpc) :
    bP B (doubledWord 0) = coordinateCodeExchange (D := B.L) (X := Unit) := by
  obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc B.base B.base
  exact bundlePass_nil (shoreFamily_mixedLiteral (M := M)) B.base hL1

include lxfer in
/-- **A word passes the empty string trivially.** -/
theorem wordStrPass_zero : ∀ (U : List (LiftObj M xfer roots conj keep positive d hpc)) (y : strType q (doubledWord 0))
    (h'' h : WL U) (y' : strType q (doubledWord 0)),
    wordStrPass M xfer roots conj keep positive d hpc 0 U (y, h'') (h, y') = if h = h'' then 1 else 0
  | [], y, h'', h, y' => by
    change Unit at y y' h h''
    cases y; cases y'; cases h; cases h''
    rfl
  | B :: U, y, ⟨l'', w''⟩, ⟨l, w⟩, y' => by
    change Unit at y y'
    cases y; cases y'
    rw [wordStrPass_cons_apply, bundlePassB_doubledWord_zero M xfer roots conj keep positive d lxfer hpc B,
      arcVec_sum_unit]
    simp only [wordStrPass_zero U]
    rcases eq_or_ne l l'' with h1 | h1 <;> rcases eq_or_ne w w'' with h2 | h2
    · subst h1; subst h2; simp [coordinateCodeExchange, Matrix.one_apply]
    · subst h1; simp [coordinateCodeExchange, Matrix.one_apply, h2]
      exact fun e => h2 (congrArg Prod.snd e)
    · subst h2
      simp [coordinateCodeExchange, Ne.symm h1,
        show ¬ (l, w) = (l'', w) from fun e => h1 (congrArg Prod.fst e)]
    · simp [coordinateCodeExchange, Ne.symm h1,
        show ¬ (l, w) = (l'', w'') from fun e => h1 (congrArg Prod.fst e)]

theorem arcVec_sum_swap22 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  (arcVec_sum_rot3 _).trans (Finset.sum_congr rfl fun _ _ => arcVec_sum_rot3 _)

/-- **The passage of a word through `(Vᵛ V)^(n+1)`, doubled wire by doubled wire**: the word passes the first doubled
wire (`liftWordPassDW`), then the rest of the string. -/
theorem wordStrPass_succ (n : ℕ) : ∀ (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (y : strType q (doubledWord (n + 1))) (h'' h : WL U) (y' : strType q (doubledWord (n + 1))),
    wordStrPass M xfer roots conj keep positive d hpc (n + 1) U (y, h'') (h, y') =
      ∑ h', LW U ((dwCons (q := q) n y).1, h') (h, (dwCons (q := q) n y').1) *
        wordStrPass M xfer roots conj keep positive d hpc n U ((dwCons (q := q) n y).2, h'') (h', (dwCons (q := q) n y').2)
  | [], y, h'', h, y' => by
    change Unit at h h''
    cases h; cases h''
    rw [arcVec_sum_wordNil]
    show (if y = y' then (1 : ℂ) else 0) =
      (if (dwCons (q := q) n y).1 = (dwCons (q := q) n y').1 then 1 else 0) *
        (if (dwCons (q := q) n y).2 = (dwCons (q := q) n y').2 then 1 else 0)
    by_cases hy : y = y'
    · subst hy; simp
    · have hne : dwCons (q := q) n y ≠ dwCons (q := q) n y' := fun e => hy ((dwCons (q := q) n).injective e)
      rw [ite_eq_right_iff.mpr (fun e => absurd e hy)]
      by_cases h1 : (dwCons (q := q) n y).1 = (dwCons (q := q) n y').1
      · have h2 : (dwCons (q := q) n y).2 ≠ (dwCons (q := q) n y').2 := fun e => hne (Prod.ext h1 e)
        simp [h1, h2]
      · simp [h1]
  | B :: U, y, ⟨l'', w''⟩, ⟨l, w⟩, y' => by
    rw [wordStrPass_cons_apply]
    have hs : ∀ y₂, bP B (doubledWord (n + 1)) (y, l'') (l, y₂) =
        ∑ v, bP B [false, true] ((dwCons (q := q) n y).1, v) (l, (dwCons (q := q) n y₂).1) *
          bP B (doubledWord n) ((dwCons (q := q) n y).2, l'') (v, (dwCons (q := q) n y₂).2) := by
      intro y₂
      rw [bundlePassB_succ]
      simp only [Matrix.submatrix_apply, Prod.map_apply, id]
      exact SymPlGH.CopyPartition.successiveCarrierPassage_apply _ _ _ _ _ _ _ _
    simp only [hs, wordStrPass_succ n U]
    rw [← (dwCons (q := q) n).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [arcVec_sum_wordCons]
    simp only [liftWordPassDW_cons_apply, wordStrPass_cons_apply]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    conv_lhs => rw [arcVec_sum_swap22]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

include lxfer in
/-- **The blocks `PWs` of the passage of the word of `T₂` through `T_I`, wire by wire, are the entries of its
passage letter by letter.** -/
theorem PWs_eq_wordStrPass {ι : Type} (T₂ : List ι) : ∀ (TI : List ι) (h h'' : WL (zw T₂.length))
    (y y' : strType q (doubledWord TI.length)),
    PWs M xfer roots conj keep positive d hpc T₂ TI h h'' y y' =
      wordStrPass M xfer roots conj keep positive d hpc TI.length (zw T₂.length) (y, h'') (h, y')
  | [], h, h'', y, y' => by
    show _ = wordStrPass M xfer roots conj keep positive d hpc 0 (zw T₂.length) (y, h'') (h, y')
    rw [wordStrPass_zero M xfer roots conj keep positive d lxfer hpc]
    change Unit at y y'
    cases y; cases y'
    simp only [PWs]
    split_ifs <;> rfl
  | x :: TI, h, h'', y, y' => by
    change _ = wordStrPass M xfer roots conj keep positive d hpc (TI.length + 1) (zw T₂.length) (y, h'') (h, y')
    rw [wordStrPass_succ]
    simp only [PWs, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [PWs_eq_wordStrPass T₂ TI]
    rfl

/-! ### The word passes the vector of an arc -/

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- **A bundle passes the vector `C a 1` of an arc `a` that its lift passes** ((15.arcpass) at one bundle). -/
theorem arcVecPass_bundle {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a)
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ArcVecPass (bP Z (doubledWord TI.length)) (R.carrierPass (bundleJointCarrier lxfer (Wf) Z))
      (fun y s => ∑ u, (frobRegAlg R).unit u * (numPassString (cP) TI * a) (y, s) (u, ())) := by
  have hom := carrierPass_mul_of_hom R (bundlePassB_jointHom_string M xfer roots conj keep positive d lxfer hpc (Wf) Z
    (doubledWord TI.length))
  rw [carrierPass_tensor, carrierPass_tensor,
    carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc (Wf) R TI] at hom
  have harc := ha Z
  have hnil : bP Z (doubledWord ([] : List (Cs.X pieceSort)).length) = coordinateCodeExchange (D := Z.L) (X := Unit) :=
    bundlePassB_doubledWord_zero M xfer roots conj keep positive d lxfer hpc Z
  rw [hnil] at harc
  exact arcVecPass_of_arc (e := (frobRegAlg R).unit)
    (fun l v h => R.carrierPass_unit (bundleJointCarrier lxfer (Wf) Z) l v h)
    (R.carrierPass_unitary _).2 hom harc

/-- **Every word passes the vector `C a 1` of an arc `a` that the lifts pass**, letter after letter. -/
theorem arcVecPass_word {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a) :
    ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    ArcVecPass (wordStrPass M xfer roots conj keep positive d hpc TI.length U)
      (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U))
      (fun y s => ∑ u, (frobRegAlg R).unit u * (numPassString (cP) TI * a) (y, s) (u, ()))
  | [] => by
    have hc := carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc (Wf) R
    refine arcVecPass_nil (wordStrPass M xfer roots conj keep positive d hpc TI.length [])
      (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])) (fun y y' => rfl) ?_
    intro s i
    change R.carrierPass (jointLegCarrier lxfer (Wf) []) ((), s) (i, ()) = _
    rw [hc]
    rfl
  | Z :: U => by
    have hc := carrierPass_tensor R (bundleJointCarrier lxfer (Wf) Z)
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
    refine arcVecPass_cons (wordStrPass M xfer roots conj keep positive d hpc TI.length (Z :: U))
      (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (Z :: U)))
      (fun y l'' w'' h w y' => rfl) ?_ (arcVecPass_bundle M xfer roots conj keep positive d lxfer hpc R a ha Z)
      (arcVecPass_word a ha U)
    intro l'' w'' s i h w
    change R.carrierPass ((bundleJointCarrier lxfer (Wf) Z).tensor
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)) ((l'', w''), s) (i, (h, w)) = _
    rw [hc]
    exact SymPlGH.CopyPartition.successiveCarrierPassage_apply _ _ _ _ _ _ _ _

/-- **(15.arcpass) in the coordinates of the base of the exterior gap law** (Lemma 15.76): the word of `T₂` passes,
through the blocks `PWs` and the inverse passage of `𝒩` through the word, the coefficients of `C a` for every arc
`a` that the lifts pass. -/
theorem wordArcCoeff_of_arcPassLift (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a) :
    WordArcCoeff M xfer roots conj keep positive d lxfer hpc R TI T₂ a := by
  intro h j i y
  have hP := arcVecPass_word M xfer roots conj keep positive d lxfer hpc R a ha (zw T₂.length)
  have e := arcVecPass_coeff (R.carrierPass_unitary _).1 hP h j i y
  simp only [PWs_eq_wordStrPass M xfer roots conj keep positive d lxfer hpc T₂ TI]
  exact e

/-- **The target `WordArcCoeffTarget` holds**: every system of labelled arcs on `T_I`, cut by elements of `𝒞`, is
passed in coordinates by the word of every `T₂` (Lemma 15.76, (15.arcpass)). -/
theorem wordArcCoeff_holds (O : OuterOpening (shoreFamily M)) :
    WordArcCoeffTarget M xfer roots conj keep positive d lxfer hpc R O := by
  intro Sc hSc TI a ha T₂
  exact wordArcCoeff_of_arcPassLift M xfer roots conj keep positive d lxfer hpc R TI T₂ a
    (arcSystemM_printed_liftPass M xfer roots conj keep positive d lxfer hpc R O hSc ha)

end SymPlGH.Paper.Section15Steps
