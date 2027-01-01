module

public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Paper.Section13RenumberingComparison
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrame

@[expose] public section

/-!
# Lemma 13.27 (d) and (e) for a family of Frobenius codes

The algebra `𝒩` of numberings of a family of codes is the regular range of the frame with coordinates `ι`
(`C.FrameResolution k`), with product `m = C.compMul R.ι`, unit `C.compUnit R.ι` and the renumberings
`α_g` for `g : C.SlotPerm`. The numbers are the places `j = (s, x)` of the frame, the labels of the wire at `j`
are the coordinates `c` of the lines of the codes (`F.LineP`), and `γ_j(e_c)` is `R.image c j`. A renumbering
`g` moves the place `(s, x)` to `(s, g_s(x))` (`frobPlaceMove`).

* `frobRenumberings_d_statement`, `frob_renumberings_d`: Lemma 13.27 (d), `π_g (1 ⊗ γ_j) = β_{g(j)}` with
  `β_j = m (1 ⊗ γ_j)`, the merges of Lemma 13.19 (c);
* `frobComparison`: the comparison `cmp_{ji}`, `η ⊗ η' ↦ ∑ η γ_j(e_a) ⊗ γ_i(e_b) η'` summed against the cup
  `∑ cup(a, b) e_a ⊗ e_b` of the codes (the sum `∑_a e_a ⊗ e_a` over the labels, in their coordinates);
* `frobRenumberings_e_statement`, `frob_renumberings_e`: Lemma 13.27 (e), `cmp_{ji} = ∑_{g(i) = j} Q_g` and
  `Q_g = ∏_i cmp_{g(i) i}`, the product over the places in the order of the frame word.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Paper.Renumberings SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Frames (ResolvedFrame framePi mergeRight codeCup)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frob

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- The place `g(j)`: the renumbering `g` moves the place `(s, x)` to `(s, g_s(x))`. -/
def frobPlaceMove (g : C.SlotPerm) (j : C.PlaceQ) : C.PlaceQ := ⟨j.1, g j.1 j.2⟩

/-- The image `γ_j(e_c)` of the line coordinate `c` at the place `j`, as a vector of `𝒩`. -/
def frobImageVec (c : F.LineP) (j : C.PlaceQ) : Fin k → ℂ := fun t => R.image c j t ()

/-- The map `γ_j`, one column for each line coordinate. -/
def frobSlotMat (j : C.PlaceQ) : Matrix (Fin k) F.LineP ℂ := Matrix.of fun b c => R.image c j b ()

/-- `β_j (η ⊗ v) = η γ_j(v)`: the product with the image at the place `j`. -/
def frobSlotBeta (j : C.PlaceQ) : Matrix (Fin k) (Fin k × F.LineP) ℂ :=
  C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ frobSlotMat R j)

/-- **The comparison** `cmp_{ji}` of the number `j` on the first side of an edge with the number `i` on the
second: `η ⊗ η' ↦ ∑_{a, b} cup(a, b) η γ_j(e_a) ⊗ γ_i(e_b) η'`. -/
def frobComparison (j i : C.PlaceQ) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  ∑ a : F.LineP, ∑ b : F.LineP, codeCup F.lineMul F.lineUnit a b •
    (rmul (C.compMul R.ι) (frobImageVec R a j) ⊗ₖ lmul (C.compMul R.ι) (frobImageVec R b i))

theorem frob_framePi_eq (g : C.SlotPerm) :
    framePi (C.compMul R.ι) R.α g = C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) :=
  pi_eq_mul (C.compMul R.ι) R.α g

/-- **The renumberings move the images**: `α_g γ_j = γ_{g(j)}`. -/
theorem frob_α_mul_image (g : C.SlotPerm) (c : F.LineP) (j : C.PlaceQ) :
    R.α g * R.image c j = R.image c (frobPlaceMove g j) := by
  obtain ⟨sc, h⟩ := c
  obtain ⟨s, x⟩ := j
  change R.α g * R.image ⟨sc, h⟩ ⟨s, x⟩ = R.image ⟨sc, h⟩ ⟨s, g s x⟩
  by_cases hs : sc = s
  · subst hs
    rw [R.image_mk, R.image_mk]
    simp only [mul_colAt]
    rw [R.α_mul_conjTranspose_ι_mul_gmat]
  · rw [R.image_ne ⟨sc, h⟩ ⟨s, x⟩ hs, R.image_ne ⟨sc, h⟩ ⟨s, g s x⟩ hs, Matrix.mul_zero]

theorem frob_α_mulVec_image (g : C.SlotPerm) (c : F.LineP) (j : C.PlaceQ) :
    R.α g *ᵥ frobImageVec R c j = frobImageVec R c (frobPlaceMove g j) := by
  funext t
  have e := congrFun (congrFun (frob_α_mul_image R g c j) t) ()
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, frobImageVec] using e

/-! ### Lemma 13.27 (d) -/

theorem frob_α_mul_slotMat (g : C.SlotPerm) (j : C.PlaceQ) :
    R.α g * frobSlotMat R j = frobSlotMat R (frobPlaceMove g j) := by
  ext t c
  have e := congrFun (congrFun (frob_α_mul_image R g c j) t) ()
  simpa only [frobSlotMat, Matrix.mul_apply, Matrix.of_apply] using e

/-- `π_g (1 ⊗ γ_j) = β_{g(j)}`. -/
theorem frob_framePi_mul_slotMat (g : C.SlotPerm) (j : C.PlaceQ) :
    framePi (C.compMul R.ι) R.α g * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ frobSlotMat R j) =
      frobSlotBeta R (frobPlaceMove g j) := by
  rw [frob_framePi_eq, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, frob_α_mul_slotMat]
  rfl

/-- `β_j(η ⊗ e_c)` is the merge of the line coordinate `c` into the place `j` (Lemma 13.19). -/
theorem frobSlotBeta_apply (j : C.PlaceQ) (c : F.LineP) (a b : Fin k) :
    frobSlotBeta R j a (b, c) = mergeRight (C.compMul R.ι) R.image c j a b := by
  simp only [frobSlotBeta, frobSlotMat, mergeRight, insertRightUnit, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, ite_mul, one_mul,
    zero_mul]

/-- **Lemma 13.27 (d) for a family of codes**: `π_g (1 ⊗ γ_j) = β_{g(j)}`, with `β_j = m (1 ⊗ γ_j)` the maps of
Lemma 13.19 (c): `β_{(s, x)}(η ⊗ e_h)` is the slot reader `z_{h, x}` applied to `η`, and `β_j` vanishes on the
lines of the other sorts. -/
def frobRenumberings_d_statement : Prop :=
  (∀ (g : C.SlotPerm) (j : C.PlaceQ),
    framePi (C.compMul R.ι) R.α g * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ frobSlotMat R j) =
      frobSlotBeta R (frobPlaceMove g j)) ∧
  (∀ (s : σ) (x : C.X s) (h : (F.code s).H) (a b : Fin k), frobSlotBeta R ⟨s, x⟩ a (b, ⟨s, h⟩) = R.z s h x a b) ∧
  (∀ (j : C.PlaceQ) (c : F.LineP), c.1 ≠ j.1 → ∀ a b : Fin k, frobSlotBeta R j a (b, c) = 0)

theorem frob_renumberings_d : frobRenumberings_d_statement R := by
  refine ⟨frob_framePi_mul_slotMat R, fun s x h a b => ?_, fun j c hc a b => ?_⟩
  · rw [frobSlotBeta_apply, R.mergeRight_image_mk]
  · rw [frobSlotBeta_apply, R.mergeRight_image_ne c j hc]
    rfl

/-! ### Lemma 13.27 (e) -/

theorem frob_mergeRight_eq_rmul (c : F.LineP) (j : C.PlaceQ) :
    mergeRight (C.compMul R.ι) R.image c j = rmul (C.compMul R.ι) (frobImageVec R c j) := by
  ext a b
  simp only [mergeRight, insertRightUnit, rmul, frobImageVec, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem frob_rmul_mulVec_unit (w : Fin k → ℂ) :
    rmul (C.compMul R.ι) w *ᵥ (fun i => C.compUnit R.ι i ()) = w := by
  funext t
  simp only [Matrix.mulVec, dotProduct, rmul, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ s, ∑ a, C.compMul R.ι t (a, s) * w s * C.compUnit R.ι a () = w s * (if t = s then 1 else 0) := by
    intro s
    rw [← R.compUnit_mul t s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem frob_rmul_mulVec (u w : Fin k → ℂ) :
    rmul (C.compMul R.ι) u *ᵥ w = Renumberings.prod (C.compMul R.ι) w u := by
  funext t
  simp only [Matrix.mulVec, dotProduct, rmul, Renumberings.prod, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem frob_lmul_unit : lmul (C.compMul R.ι) (fun i => C.compUnit R.ι i ()) = 1 := by
  ext t b
  simp only [lmul, Matrix.of_apply, Matrix.one_apply]
  rw [← R.compUnit_mul t b]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The cup of the codes, read at two places**: `∑ cup(a, b) γ_i(e_a) γ_j(e_b) = [i = j] 1`. -/
theorem frob_sum_cup_prod (i j : C.PlaceQ) :
    ∑ a : F.LineP, ∑ b : F.LineP, codeCup F.lineMul F.lineUnit a b •
        Renumberings.prod (C.compMul R.ι) (frobImageVec R a i) (frobImageVec R b j) =
      if j = i then (fun t => C.compUnit R.ι t ()) else 0 := by
  have orth := R.sum_mergeRight_mul_conjTranspose j i
  have adj : ∀ c, (mergeRight (C.compMul R.ι) R.image c i)ᴴ =
      ∑ c', F.lineAdj c c' • mergeRight (C.compMul R.ι) R.image c' i := fun c => R.lineMerges_frobLaws.adj c i
  simp only [adj, Matrix.mul_sum, Matrix.mul_smul] at orth
  have v := congrArg (fun M => M *ᵥ (fun t => C.compUnit R.ι t ())) orth
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, frob_mergeRight_eq_rmul,
    frob_rmul_mulVec_unit] at v
  simp only [frob_rmul_mulVec, F.lineAdj_eq_codeCup] at v
  rw [Finset.sum_comm]
  refine v.trans ?_
  split_ifs <;> simp

/-- `π_g cmp_{ji} = [g(i) = j] π_g`. -/
theorem frob_framePi_mul_comparison (g : C.SlotPerm) (j i : C.PlaceQ) :
    framePi (C.compMul R.ι) R.α g * frobComparison R j i =
      if frobPlaceMove g i = j then framePi (C.compMul R.ι) R.α g else 0 := by
  have hom : ∀ i a b, ∑ t, R.α g i t * C.compMul R.ι t (a, b) =
      ∑ s, ∑ s', C.compMul R.ι i (s, s') * R.α g s a * R.α g s' b := R.toResolvedFrame.α_mul_hom g
  have smulL : ∀ (c : ℂ) (u w : Fin k → ℂ),
      c • (rmul (C.compMul R.ι) u ⊗ₖ lmul (C.compMul R.ι) w) =
        rmul (C.compMul R.ι) u ⊗ₖ lmul (C.compMul R.ι) (c • w) := by
    intro c u w
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.smul_apply, kroneckerMap_apply, lmul, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have step : ∀ u w : Fin k → ℂ,
      C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) *
          (rmul (C.compMul R.ι) u ⊗ₖ lmul (C.compMul R.ι) w) =
        C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          lmul (C.compMul R.ι) (Renumberings.prod (C.compMul R.ι) u (R.α g *ᵥ w))) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) := by
    intro u w
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, alpha_mul_lmul hom,
      show rmul (C.compMul R.ι) u ⊗ₖ (lmul (C.compMul R.ι) (R.α g *ᵥ w) * R.α g) =
        (rmul (C.compMul R.ι) u ⊗ₖ lmul (C.compMul R.ι) (R.α g *ᵥ w)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, mul_rmul_lmul R.compMul_assoc]
  have prod_smul : ∀ (u w : Fin k → ℂ) (c : ℂ),
      Renumberings.prod (C.compMul R.ι) u (c • w) = c • Renumberings.prod (C.compMul R.ι) u w := by
    intro u w c
    funext t
    simp only [Renumberings.prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have coll : ∀ (W : F.LineP → F.LineP → Fin k → ℂ),
      ∑ a, ∑ b, C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ lmul (C.compMul R.ι) (W a b)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) =
        C.compMul R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ lmul (C.compMul R.ι) (∑ a, ∑ b, W a b)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ R.α g) := by
    intro W
    rw [lmul_add_sum, one_kronecker_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lmul_add_sum, one_kronecker_sum, Matrix.mul_sum, Matrix.sum_mul]
  rw [frob_framePi_eq, frobComparison, Matrix.mul_sum]
  simp only [Matrix.mul_sum, smulL, step, Matrix.mulVec_smul, frob_α_mulVec_image, prod_smul]
  rw [coll]
  simp only [← prod_smul]
  have key := frob_sum_cup_prod R j (frobPlaceMove g i)
  simp only [← prod_smul] at key
  rw [key]
  split_ifs
  · rw [frob_lmul_unit, one_kronecker_one, Matrix.mul_one]
  · rw [lmul_zero, kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem frob_pi_complete :
    ∑ g : C.SlotPerm, (framePi (C.compMul R.ι) R.α g)ᴴ * framePi (C.compMul R.ι) R.α g = 1 :=
  R.toResolvedFrame.pi_complete

/-- `cmp_{ji} = ∑_{g(i) = j} Q_g`. -/
theorem frob_comparison_eq_sum (j i : C.PlaceQ) :
    frobComparison R j i =
      ∑ g ∈ Finset.univ.filter (fun g : C.SlotPerm => frobPlaceMove g i = j), frameQ R.toResolvedFrame g := by
  conv_lhs => rw [← Matrix.one_mul (frobComparison R j i), ← frob_pi_complete R]
  rw [Matrix.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show frameQ R.toResolvedFrame g = (framePi (C.compMul R.ι) R.α g)ᴴ * framePi (C.compMul R.ι) R.α g from rfl,
    Matrix.mul_assoc, frob_framePi_mul_comparison]
  split_ifs <;> simp

/-- The products of the comparisons along a list of places: the sum of the projections of the renumberings that
agree with `g` on the list. -/
theorem frob_prod_comparison_list (g : C.SlotPerm) :
    ∀ l : List C.PlaceQ,
      (l.map fun i => frobComparison R (frobPlaceMove g i) i).prod =
        ∑ h, if (∀ i ∈ l, frobPlaceMove h i = frobPlaceMove g i) then frameQ R.toResolvedFrame h else 0
  | [] => by
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, false_imp_iff, imp_true_iff, ite_true]
    exact (frob_pi_complete R).symm
  | i :: l => by
    rw [List.map_cons, List.prod_cons, frob_prod_comparison_list g l, frob_comparison_eq_sum, Finset.sum_filter,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have inner : ∀ h' : C.SlotPerm,
        (if frobPlaceMove h i = frobPlaceMove g i then frameQ R.toResolvedFrame h else 0) *
          (if (∀ i ∈ l, frobPlaceMove h' i = frobPlaceMove g i) then frameQ R.toResolvedFrame h' else 0) =
        if h' = h then
          (if frobPlaceMove h i = frobPlaceMove g i ∧ (∀ i ∈ l, frobPlaceMove h i = frobPlaceMove g i)
            then frameQ R.toResolvedFrame h else 0) else 0 := by
      intro h'
      by_cases e : h' = h
      · subst e
        by_cases a : frobPlaceMove h' i = frobPlaceMove g i <;>
          by_cases b : ∀ i ∈ l, frobPlaceMove h' i = frobPlaceMove g i <;>
          simp [a, b, frameQ_mul]
      · have e' : h ≠ h' := fun x => e x.symm
        by_cases a : frobPlaceMove h i = frobPlaceMove g i <;>
          by_cases b : ∀ i ∈ l, frobPlaceMove h' i = frobPlaceMove g i <;>
          simp [a, b, e, e', frameQ_mul]
    simp only [inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, List.mem_cons, forall_eq_or_imp]

theorem frobPlaceMove_injective {g h : C.SlotPerm} (e : ∀ i, frobPlaceMove h i = frobPlaceMove g i) : h = g := by
  funext s
  exact Equiv.ext fun x => sigma_mk_injective (e ⟨s, x⟩)

/-- `Q_g = ∏_i cmp_{g(i) i}`, the product over the places in the order of the frame word. -/
theorem frob_frameQ_eq_prod_comparison (g : C.SlotPerm) :
    frameQ R.toResolvedFrame g =
      (List.ofFn fun p => frobComparison R (frobPlaceMove g (C.framePos.symm p)) (C.framePos.symm p)).prod := by
  rw [show (List.ofFn fun p => frobComparison R (frobPlaceMove g (C.framePos.symm p)) (C.framePos.symm p)) =
      (List.ofFn fun p => C.framePos.symm p).map (fun i => frobComparison R (frobPlaceMove g i) i) by
    rw [List.map_ofFn]; rfl, frob_prod_comparison_list R g]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hg
    have : ¬ ∀ i ∈ List.ofFn (fun p => C.framePos.symm p), frobPlaceMove h i = frobPlaceMove g i := by
      intro hall
      exact hg (frobPlaceMove_injective fun i => hall i (List.mem_ofFn.2 ⟨C.framePos i, by simp⟩))
    simp only [this, ↓reduceIte]
  · simp

/-- **Lemma 13.27 (e) for a family of codes**: for places `i`, `j` the comparison `cmp_{ji}` is the sum of the
projections `Q_g` over the renumberings with `g(i) = j`, and `Q_g = ∏_i cmp_{g(i) i}`, the product over all places
(in the order of the frame word). -/
def frobRenumberings_e_statement : Prop :=
  (∀ j i : C.PlaceQ, frobComparison R j i =
    ∑ g ∈ Finset.univ.filter (fun g : C.SlotPerm => frobPlaceMove g i = j), frameQ R.toResolvedFrame g) ∧
  (∀ g : C.SlotPerm, frameQ R.toResolvedFrame g =
    (List.ofFn fun p => frobComparison R (frobPlaceMove g (C.framePos.symm p)) (C.framePos.symm p)).prod)

theorem frob_renumberings_e : frobRenumberings_e_statement R :=
  ⟨frob_comparison_eq_sum R, frob_frameQ_eq_prod_comparison R⟩

end Frob

end SymPlGH.Paper.Section15Steps
