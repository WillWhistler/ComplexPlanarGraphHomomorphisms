module

public import SymPlGH.Paper.Section15PiecesLiftDualsSnake
public import SymPlGH.Paper.Section15PiecesLiftGenerators
public import SymPlGH.Paper.Section15StepsSymmetryCSideCupMaps
public import SymPlGH.Paper.Section15PiecesCalcAdjoint

/-!
# The letters of the generating wire are dual to themselves, at the family of Lemma 15.67(a)

The letter of the generating wire of the side `b` is the part of grade zero `X` of the string `F_b F_b`
(Lemma 15.44(iii)). Its dual, the part of grade zero of the reversed string of the dual letters, is `X` itself read
through the identity of the coordinates (a dual letter has the coordinates of its letter and keeps the grades), so
the letter is dual to itself: the cup `w = Σ_x x ⊗ x̄` of `F_b F_b` and its dual, the cups of the letters nested and
read on `X ⊗ X`, is a map of `𝔉₀` from the unit object, and it satisfies the two snake equations on `X`, the part of
grade zero being invariant under the reversal of the two letters (`gradeZeroProj_two_swap`). Lifted, the cups of the
bundles of the letters satisfy the snake equations on the words of lifts.

* `gradeZeroProj_two_swap`, `swap2`, `gradeZeroProj_swap2`: the part of grade zero of `F_b F_b` under the reversal.
* `selfCup_zig`: the snake equation of the cup for an isometry onto the part of grade zero.
* `selfCupStr`, `fineMap_selfCupStr`: the cup of `F_b F_b` and its dual on `(F_b F_b)(F_b F_b)`, a map of `𝔉₁`.
* `genCup`, `f0Map_genCup`, `genCup_zig`: **the cup of the letter `X ⊗ X`**, a map of `𝔉₀`, and its snake equation.

Paper: Lemma 15.44(iii) (step 15.g.9, *Cups*), Lemma 15.71 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Swap

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  (b : Bool)

/-- **The part of grade zero of `F_b F_b` is invariant under the reversed transpose**: the reversed string of the dual
letters has the same part of grade zero, read through the identity of the coordinates. -/
theorem gradeZeroProj_two_swap (x1 x2 y1 y2 : fineWire d b) :
    gradeZeroProj d [(b, false), (b, false)] (x1, x2, ()) (y1, y2, ()) =
      gradeZeroProj d [(b, false), (b, false)] (y2, y1, ()) (x2, x1, ()) := by
  have h1 := sideT_gradeZeroProj (d := d) (b := b) [false, false]
  have h2 := gradeZeroProj_unflag (d := d) [(b, true), (b, true)]
  have e2 := congrFun (congrFun h2 (x1, x2, ())) (y1, y2, ())
  have e1 := congrFun (congrFun h1 (x1, x2, ())) (y1, y2, ())
  exact e2.trans (e1.symm.trans rfl)

/-- The reversal of the two letters of `F_b F_b`. -/
def swap2 : stringWire d [(b, false), (b, false)] ≃ stringWire d [(b, false), (b, false)] where
  toFun z := (z.2.1, z.1, ())
  invFun z := (z.2.1, z.1, ())
  left_inv z := by obtain ⟨x1, x2, ⟨⟩⟩ := z; rfl
  right_inv z := by obtain ⟨x1, x2, ⟨⟩⟩ := z; rfl

theorem gradeZeroProj_swap2 (u v : stringWire d [(b, false), (b, false)]) :
    gradeZeroProj d [(b, false), (b, false)] u v =
      gradeZeroProj d [(b, false), (b, false)] (swap2 d b v) (swap2 d b u) := by
  obtain ⟨x1, x2, ⟨⟩⟩ := u
  obtain ⟨y1, y2, ⟨⟩⟩ := v
  exact gradeZeroProj_two_swap d b x1 x2 y1 y2

set_option maxHeartbeats 1000000 in
/-- **The snake equation of the cup of `F_b F_b`** read through an isometry `ι` onto its part of grade zero. -/
theorem selfCup_zig {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d [(b, false), (b, false)]) Xo ℂ)
    (hι : ιᴴ * ι = 1) (hP : ι * ιᴴ = gradeZeroProj d [(b, false), (b, false)]) (y y'' : Xo) :
    ∑ x, star (∑ z, star (ι z y) * star (ι (swap2 d b z) x)) * (∑ u, star (ι u x) * star (ι (swap2 d b u) y'')) =
      if y = y'' then 1 else 0 := by
  have hPe : ∀ u v, ∑ x, ι u x * star (ι v x) = gradeZeroProj d [(b, false), (b, false)] u v := fun u v => by
    rw [← hP, Matrix.mul_apply]; rfl
  have hPι : ∀ w y, ∑ z, gradeZeroProj d [(b, false), (b, false)] w z * ι z y = ι w y := fun w y => by
    have : gradeZeroProj d [(b, false), (b, false)] * ι = ι := by rw [← hP, Matrix.mul_assoc, hι, Matrix.mul_one]
    rw [← Matrix.mul_apply, this]
  have hιe : ∑ v, star (ι v y'') * ι v y = if y'' = y then 1 else 0 := by
    have := congrFun (congrFun hι y'') y
    rw [Matrix.mul_apply] at this
    simpa [Matrix.one_apply] using this
  simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x, ∑ u, ∑ z, ι z y * ι (swap2 d b z) x * (star (ι u x) * star (ι (swap2 d b u) y''))
      = ∑ u, ∑ z, ι z y * (∑ x, ι (swap2 d b z) x * star (ι u x)) * star (ι (swap2 d b u) y'') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, (∑ z, gradeZeroProj d [(b, false), (b, false)] (swap2 d b u) z * ι z y) * star (ι (swap2 d b u) y'') := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hPe, gradeZeroProj_swap2, show swap2 d b (swap2 d b z) = z from (swap2 d b).symm_apply_apply z]
        ring
    _ = ∑ u, ι (swap2 d b u) y * star (ι (swap2 d b u) y'') := by simp only [hPι]
    _ = ∑ v, ι v y * star (ι v y'') := Fintype.sum_equiv (swap2 d b) _ _ fun _ => rfl
    _ = if y = y'' then 1 else 0 := by
        rw [show (∑ v, ι v y * star (ι v y'')) = ∑ v, star (ι v y'') * ι v y from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _, hιe]
        exact if_congr eq_comm rfl rfl

end Swap

/-! ### The cup of a letter of the generating wire -/

section GenCup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

variable (d) (b : Bool)

/-- **The cup of `F_b F_b` and its dual**, read on `(F_b F_b)(F_b F_b)` through the identity of the coordinates of a
dual letter: `Σ_{x₁ x₂} (x₁ x₂) ⊗ (x₂ x₁)`, the cups of the letters nested. -/
def selfCupStr : Matrix (stringWire d ([(b, false), (b, false)] ++ [(b, false), (b, false)])) (stringWire d []) ℂ :=
  Matrix.of fun w _ => if (stringAppendEquiv d [(b, false), (b, false)] [(b, false), (b, false)] w).2 =
    swap2 d b (stringAppendEquiv d [(b, false), (b, false)] [(b, false), (b, false)] w).1 then 1 else 0

theorem selfCupStr_eq : selfCupStr d b =
    unflagMat d (sideString b [false, false] ++ sideString b (revFlags [false, false])) * sideCupStr d b [false, false] := by
  ext ⟨x1, x2, y1, y2, ⟨⟩⟩ ⟨⟩
  simp only [selfCupStr, unflagMat, sideCupStr, eqCup, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (unflagEquiv d (sideString b [false, false] ++ sideString b (revFlags [false, false]))
    (x1, x2, y1, y2, ())) (fun x _ hx => by split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm hx) (by simp)]
  have e1 : ((stringAppendEquiv d [(b, false), (b, false)] [(b, false), (b, false)]) (x1, x2, y1, y2, ())) =
      ((x1, x2, ()), (y1, y2, ())) := rfl
  have e2 : (stringAppendEquiv d (sideString b [false, false]) (sideString b (revFlags [false, false])))
      ((unflagEquiv d (sideString b [false, false] ++ sideString b (revFlags [false, false]))) (x1, x2, y1, y2, ())) =
      ((x1, x2, ()), (y1, y2, ())) := rfl
  rw [e1, e2]
  have e3 : swap2 d b (x1, x2, ()) = (x2, x1, ()) := rfl
  have e4 : sideRev d b [false, false] (x1, x2, ()) = (x2, x1, ()) := rfl
  rw [e3, e4]
  by_cases h : ((y1, y2, ()) : stringWire d [(b, false), (b, false)]) = (x2, x1, ())
  · rw [if_pos h, if_pos h.symm, if_pos rfl]
  · rw [if_neg h, if_neg (fun e => h e.symm)]

/-- **The cup of `F_b F_b` and its dual is a map of `𝔉₁`**: the nested cups of the letters, the dual letters turned
into letters by the identity of the coordinates. -/
theorem fineMap_selfCupStr :
    FineMap M d sort pc FP [] ([(b, false), (b, false)] ++ [(b, false), (b, false)]) (selfCupStr d b) := by
  rw [selfCupStr_eq]
  exact FineMap.comp (fineMap_sideCupStr b [false, false]) (fineMap_unflagMat _)

end GenCup

/-! ### The lifted cups of the letters of the generating wire -/

section GenLift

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
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GB" => genBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable (b : Bool)

/-- **The cup of a letter of the generating wire** `w : ∅ → X ⊗ X`: the cup of `F_b F_b` and its dual, compressed to
the part of grade zero. -/
def genCup : Matrix ((GB b).juxt (GB b)).X.Xo (U0).X.Xo ℂ :=
  (((GB b).juxt (GB b)).X.incl)ᴴ *
    (show Matrix (stringWire d ((GB b).juxt (GB b)).X.word) (stringWire d (U0).X.word) ℂ from selfCupStr d b) *
    (U0).X.incl

/-- **The cup of a letter of the generating wire is a map of `𝔉₀`.** -/
theorem f0Map_genCup : F0Map (U0).X ((GB b).juxt (GB b)).X (genCup M xfer roots conj keep positive d hpc b) :=
  F0Map.of_raw xfer conj keep (U0).X ((GB b).juxt (GB b)).X (fineMap_selfCupStr d b)

theorem genCup_apply (x x' : (GB b).X.Xo) (u : (U0).X.Xo) :
    genCup M xfer roots conj keep positive d hpc b (x, x') u =
      ∑ z, star ((GB b).X.incl z x) * star ((GB b).X.incl (swap2 d b z) x') := by
  obtain ⟨⟩ := u
  simp only [genCup, Matrix.mul_apply, Matrix.conjTranspose_apply, GradeZeroRange.juxt, BundleData.juxt,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, selfCupStr, Matrix.of_apply, star_mul']
  haveI : Unique (stringWire d (U0).X.word) := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique]
  have h1 : (U0).X.incl (default : stringWire d (U0).X.word) () = 1 := rfl
  rw [h1, mul_one]
  rw [Fintype.sum_equiv (stringAppendEquiv d [(b, false), (b, false)] [(b, false), (b, false)]) _
    (fun p => star ((GB b).X.incl p.1 x) * star ((GB b).X.incl p.2 x') * if p.2 = swap2 d b p.1 then 1 else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (swap2 d b z) (fun z' _ h => by rw [if_neg h, mul_zero]) (by simp), if_pos rfl, mul_one]

/-- **The snake equation of the cup of a letter of the generating wire**, `(w^* ⊗ 1)(1 ⊗ w) = 1` on `X` (the letter is
dual to itself, so the two snake equations are this one). -/
theorem genCup_zig (y y'' : (GB b).X.Xo) :
    ∑ x : (GB b).X.Xo, star (genCup M xfer roots conj keep positive d hpc b (y, x) ()) *
      genCup M xfer roots conj keep positive d hpc b (x, y'') () = if y = y'' then 1 else 0 := by
  rw [← selfCup_zig d b (GB b).X.incl (GB b).X.iso
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2 y y'']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [genCup_apply, genCup_apply]

/-- **The cup of a letter of the generating wire is symmetric**: `w(x, x') = w(x', x)`. -/
theorem genCup_symm (x x' : (GB b).X.Xo) (u : (U0).X.Xo) :
    genCup M xfer roots conj keep positive d hpc b (x, x') u = genCup M xfer roots conj keep positive d hpc b (x', x) u := by
  rw [genCup_apply, genCup_apply]
  refine Fintype.sum_equiv (swap2 d b) _ _ fun z => ?_
  rw [show swap2 d b (swap2 d b z) = z from (swap2 d b).symm_apply_apply z, mul_comm]

/-- **The cup of a letter of the generating wire is a co-isometry**: `Σ_{x'} w(x, x') w̄(y, x') = δ_{x y}`. -/
theorem genCup_gram (x y : (GB b).X.Xo) :
    ∑ x' : (GB b).X.Xo, genCup M xfer roots conj keep positive d hpc b (x, x') () *
      star (genCup M xfer roots conj keep positive d hpc b (y, x') ()) = if x = y then 1 else 0 := by
  refine (Finset.sum_congr rfl fun x' _ => ?_).trans ((genCup_zig M xfer roots conj keep positive d hpc b y x).trans
    (if_congr eq_comm rfl rfl))
  rw [genCup_symm M xfer roots conj keep positive d hpc b x x', mul_comm]

/-- The identification `U` of rule (L2) of the lift of `X ⊗ X` with the product of the lifts, for a letter of the
generating wire. -/
def genCupU : Matrix ((GB b).L × (GB b).L) ((GB b).juxt (GB b)).L ℂ :=
  (BundleData.juxt_productLift M xfer roots conj keep positive d (GB b) (GB b)).choose

theorem genCupU_spec : IsProductLift (GB b).base (GB b).base ((GB b).juxt (GB b)).base
    (1 : Matrix ((GB b).X.Xo × (GB b).X.Xo) ((GB b).X.Xo × (GB b).X.Xo) ℂ) (genCupU M xfer roots conj keep positive d hpc b) :=
  (BundleData.juxt_productLift M xfer roots conj keep positive d (GB b) (GB b)).choose_spec

theorem genCup_lift_exists :
    ∃ fl, IsLiftOf (U0).base ((GB b).juxt (GB b)).base (genCup M xfer roots conj keep positive d hpc b) fl :=
  BundleData.lift_exists_of_smul M xfer roots conj keep positive d hpc
    ⟨1, one_ne_zero, by rw [one_smul]; exact f0Map_genCup M xfer roots conj keep positive d hpc b⟩

/-- The lift `f̲` of the cup of a letter of the generating wire (rule (L2)). -/
def genCupFl : Matrix ((GB b).juxt (GB b)).L (U0).L ℂ :=
  (genCup_lift_exists M xfer roots conj keep positive d hpc b).choose

theorem genCupFl_spec :
    IsLiftOf (U0).base ((GB b).juxt (GB b)).base (genCup M xfer roots conj keep positive d hpc b)
      (genCupFl M xfer roots conj keep positive d hpc b) :=
  (genCup_lift_exists M xfer roots conj keep positive d hpc b).choose_spec

/-- **The lifted cup of a letter of the generating wire**, `c = U f̲ e` on `X̲ ⊗ X̲`. -/
abbrev genCupCol : Matrix ((GB b).L × (GB b).L) Unit ℂ :=
  liftedCupCol M xfer roots conj keep positive d hpc (GB b) (GB b) (genCupU M xfer roots conj keep positive d hpc b)
    (genCupFl M xfer roots conj keep positive d hpc b)

variable {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **The lifted cup of a letter of the generating wire**, `coev_b = 1_𝒩 ⊗ c : [] → [X̲_b, X̲_b]`. -/
abbrev genCoev : Matrix (LL k [GB b, GB b]) (LL k []) ℂ :=
  liftCoev M xfer roots conj keep positive d hpc (GB b) (GB b) (genCupCol M xfer roots conj keep positive d hpc b)

/-- **The lifted cap of a letter of the generating wire**, `ev_b = coev_b^* : [X̲_b, X̲_b] → []`. -/
abbrev genEv : Matrix (LL k []) (LL k [GB b, GB b]) ℂ :=
  liftEv M xfer roots conj keep positive d hpc (GB b) (GB b) (genCupCol M xfer roots conj keep positive d hpc b)

theorem genEv_eq : genEv M xfer roots conj keep positive d hpc (k := k) b = (genCoev M xfer roots conj keep positive d hpc b)ᴴ :=
  rfl

/-- **The letters of the generating wire are dual to themselves on the words of lifts** (Lemma 15.71): the lifted
cup `coev_b` and cap `ev_b = coev_b^*` of the letter `X̲_b` satisfy the two snake equations
`(ev_b ⊗_𝒩 1)(1 ⊗_𝒩 coev_b) = 1` and `(1 ⊗_𝒩 ev_b)(coev_b ⊗_𝒩 1) = 1`. -/
theorem genBundle_snakes :
    @HMul.hMul (Matrix (LL k [GB b]) (LL k [GB b, GB b, GB b]) ℂ) (Matrix (LL k [GB b, GB b, GB b]) (LL k [GB b]) ℂ)
        (Matrix (LL k [GB b]) (LL k [GB b]) ℂ) _
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b, GB b]) (U' := []) (V := [GB b])
          (V' := [GB b]) (genEv M xfer roots conj keep positive d hpc b) 1)
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [])
          (V' := [GB b, GB b]) 1 (genCoev M xfer roots conj keep positive d hpc b)) = 1 ∧
      @HMul.hMul (Matrix (LL k [GB b]) (LL k [GB b, GB b, GB b]) ℂ) (Matrix (LL k [GB b, GB b, GB b]) (LL k [GB b]) ℂ)
        (Matrix (LL k [GB b]) (LL k [GB b]) ℂ) _
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [GB b]) (U' := [GB b]) (V := [GB b, GB b])
          (V' := []) 1 (genEv M xfer roots conj keep positive d hpc b))
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [GB b, GB b]) (V := [GB b])
          (V' := [GB b]) (genCoev M xfer roots conj keep positive d hpc b) 1) = 1 :=
  liftedCup_word_snakes M xfer roots conj keep positive d lxfer hpc R (GB b) (GB b)
    (genCupU_spec M xfer roots conj keep positive d hpc b) (genCupU_spec M xfer roots conj keep positive d hpc b)
    (genCupFl_spec M xfer roots conj keep positive d hpc b) (genCupFl_spec M xfer roots conj keep positive d hpc b)
    (genCup_zig M xfer roots conj keep positive d hpc b) (genCup_zig M xfer roots conj keep positive d hpc b)

/-- **The lifted cup is the identification of rule (L2) after the unit of the bundle of `X ⊗ Y`**:
`c = U (f̲ e)`, as maps of words `[] → [X ⊗ Y] → [X, Y]`. -/
theorem pairVec_liftedCupCol (a a' : LiftObj M xfer roots conj keep positive d hpc)
    (U : Matrix (a.L × a'.L) (a.juxt a').L ℂ) (fl : Matrix (a.juxt a').L (U0).L ℂ) :
    pairVec M xfer roots conj keep positive d hpc a a' (liftedCupCol M xfer roots conj keep positive d hpc a a' U fl) =
      juxtWordMap M xfer roots conj keep positive d hpc a a' U *
        singleCol M xfer roots conj keep positive d hpc (a.juxt a')
          (bundleUnitVecL M xfer roots conj keep positive d hpc (a.juxt a') fl) := by
  ext ⟨x, y, ⟨⟩⟩ ⟨⟩
  rw [Matrix.mul_apply]
  change liftedCupCol M xfer roots conj keep positive d hpc a a' U fl (x, y) () = _
  rw [liftedCupCol_eq]
  erw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (juxtWordMap_apply M xfer roots conj keep positive d hpc a a' U x y j).symm rfl

include lxfer in
/-- **The lifted cup of a letter of the generating wire is a map of the lifts.** -/
theorem genCoev_isWordLiftMap (hper : 2 < period) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (genCoev M xfer roots conj keep positive d hpc b) := by
  have h := IsWordBundleMap.comp M xfer roots conj keep positive d lxfer hpc
    (isWordBundleMap_unitCol M xfer roots conj keep positive d lxfer hpc ((GB b).juxt (GB b))
      (f0Map_genCup M xfer roots conj keep positive d hpc b) (genCupFl M xfer roots conj keep positive d hpc b)
      (genCupFl_spec M xfer roots conj keep positive d hpc b))
    (isWordBundleMap_juxt M xfer roots conj keep positive d lxfer hpc (GB b) (GB b)
      (genCupU_spec M xfer roots conj keep positive d hpc b))
  show IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
    pairVec M xfer roots conj keep positive d hpc (GB b) (GB b) (genCupCol M xfer roots conj keep positive d hpc b))
  rw [pairVec_liftedCupCol]
  exact isWordLiftMap_one_kron_of_bundle M xfer roots conj keep positive d lxfer hpc hper R h

include lxfer in
/-- **The lifted cap of a letter of the generating wire is a map of the lifts**, the adjoint of the lifted cup. -/
theorem genEv_isWordLiftMap (hper : 2 < period) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (genEv M xfer roots conj keep positive d hpc b) :=
  isWordLiftMap_conjTranspose M xfer roots conj keep positive d lxfer hpc hper R
    (genCoev_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper)

end GenLift

end SymPlGH.Paper.Section15Steps
