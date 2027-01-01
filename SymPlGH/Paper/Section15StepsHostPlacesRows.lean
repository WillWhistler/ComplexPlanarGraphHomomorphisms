module

public import SymPlGH.Paper.Section15StepsHostPlaces
public import SymPlGH.Paper.Section15StepsSingleLiftsRangeRulePadded
public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.51 ((10g)): every place survives in the host, rows

At a place `p_c`, the action `r₁(y)` of every place `y = p_{c₁}` at the inner junction of the host `E_c = (V Vᵛ)^c`
commutes with the passage `c_L` of the fine classes of rows through the host (15.hostplaces). The element
`J = r₁(y) l(p_c) r(p_c)` is a realisable orthogonal projection of the host below `l(p_c) r(p_c)`, and it fixes the
vector `(p_c y) ⊗ w̃`, which is transparent for `c_L`: the product `p_c y` of two places passes the lists by `ρ`, and
the seed `w̃` passes the string. By the range lemma (Lemma 13.3) at the host, `c_L` commutes with `J`, and so with
`r₁(y)`.

* `adjRight_mulVec_tensorVec_of_transparent`: the right action on `η ⊗ w`, for `w` transparent for the passages of
  the list wire.
* `rhoPass_transparent_coords`: an indicator of tuples fixed at numbers where `ρ` is diagonal is transparent for `ρ`.
* `junction_place_realisable`: the action of a place at the junction of `V Vᵛ` is realisable.
* `Corner.bothSides_hostPlacesRows`: (15.hostplaces) for the fine classes of rows.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The right action on `η ⊗ w`**, for a vector `w` transparent for the passages of the coarse label wires through
`Y`: `r(ξ) (η ⊗ w) = η ξ ⊗ w`. -/
theorem adjRight_mulVec_tensorVec_of_transparent (P : F.Carrier Y) (ξ η : F.Tup sort → ℂ) (w : Y → ℂ)
    (hw : ∀ s, Transparent (P.pass s) w) :
    adjRight F sort P ξ *ᵥ Evaluation.Frames.tensorVec η w =
      Evaluation.Frames.tensorVec (F.frameProd sort η ξ) w := by
  have ht : Transparent (F.framePassage P sort) w := fun a b =>
    cableBlocks_vecFlip w (fun i => P.pass (sort i)) (fun i => hw (sort i)) a b
  obtain ⟨u1, u2⟩ := framePassage_unitary F sort P
  have h1 := passage_transparent_anchor ht η
  have back : (F.framePassage P sort)ᴴ *ᵥ Evaluation.Frames.tensorVec w (listRight F sort ξ *ᵥ η) =
      Evaluation.Frames.tensorVec (listRight F sort ξ *ᵥ η) w := by
    rw [← passage_transparent_anchor ht (listRight F sort ξ *ᵥ η), Matrix.mulVec_mulVec, u2, Matrix.one_mulVec]
  rw [adjRight_eq_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, kronecker_mulVec_tensorVec',
    Matrix.one_mulVec, back, frameProd_eq_listRight]

/-- **An indicator of tuples fixed at numbers where `ρ` is diagonal is transparent for `ρ`**: if every tuple outside
the set differs from every tuple inside it at a number whose passage has no block between the label of the inner tuple
and another label, the indicator of the set passes the inverse passage of the lists. -/
theorem rhoPass_transparent_coords (P : F.Carrier Y) (A : F.Tup sort → Prop) [DecidablePred A]
    (hA : ∀ z z', A z → ¬ A z' → ∃ i, z' i ≠ z i ∧ ∀ x, x ≠ z i →
      passageBlock (P.pass (sort i)) (z i) x = 0 ∧ passageBlock (P.pass (sort i)) x (z i) = 0) :
    Transparent (listRhoPass F sort P) (fun z => if A z then 1 else 0) := by
  refine rhoPass_transparent_ind P A (fun z z' hz' hz => ?_) (fun z z' hz hz' => ?_)
  · obtain ⟨i, hi, hg⟩ := hA z' z hz' hz
    exact cableBlocks_eq_zero_of P z' z i (hg (z i) hi).1
  · obtain ⟨i, hi, hg⟩ := hA z z' hz hz'
    exact cableBlocks_eq_zero_of P z' z i (hg (z' i) hi).2

/-- **A place is the indicator of its two labels.** -/
theorem place_apply_placeInd {l r : Fin N} {a : F.X (sort l)} {b : F.X (sort r)} (fa : F.PointFlips (sort l) a)
    (fb : F.PointFlips (sort r) b) (z : F.Tup sort) :
    place F sort l r a b z = placeInd sort l r a b z := by
  have e := listLeft_rowSum (F := F) sort (place F sort l r a b) z
  rw [← e, listLeft_place sort fa fb, Finset.sum_eq_single z]
  · simp only [Matrix.diagonal_apply_eq]
  · intro w _ hw; exact Matrix.diagonal_apply_ne _ (Ne.symm hw)
  · simp

end Generic

section Letter

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {Sx Tx : Finset (Fin q)} {X : SupportFinePalette Hc Sx Tx}
  {CR : MaskedHadamardClassNumbering Hc Sx} {CL : MaskedHadamardClassNumbering Hcᵀ Tx} {d : FineCodeData X CR CL}

/-- **The passage of the string of one letter of the fine classes of rows** is the passage of that letter. -/
theorem stringPass_rowLetter_block {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (a a' : stringWire d [(false, false)]) :
    passageBlock (stringPass d c [(false, false)]) a a' = passageBlock (c false) a.1 a'.1 := by
  obtain ⟨a₁, u⟩ := a
  obtain ⟨c₁, v⟩ := a'
  have e2 : passageBlock (stringPass d c [(false, false)]) (a₁, u) (c₁, v) =
      passageBlock (letterPass d c (false, false)) a₁ c₁ * passageBlock (stringPass d c []) u v := rfl
  have e3 : passageBlock (stringPass d c []) u v = 1 := by
    ext s s'
    simp [passageBlock, stringPass, Matrix.one_apply]
  rw [e2, e3, Matrix.mul_one]
  simp [letterPass]

end Letter

section Junction

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}

/-- **The action of a central element at a junction commutes with the projection of the string returning to a
place.** -/
theorem hostJunction_returning_comm (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (S S' : List Bool) {T : List Bool}
    (h : S ++ S' = T) (y : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    junctionAt (shoreKindCharts M) sort S S' h y * returning (shoreKindCharts M) sort pc T =
      returning (shoreKindCharts M) sort pc T * junctionAt (shoreKindCharts M) sort S S' h y := by
  subst h
  change junctionAction (shoreKindCharts M) sort S S' y *
      (adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc) =
    adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc *
      junctionAction (shoreKindCharts M) sort S S' y
  rw [← Matrix.mul_assoc, junctionAction_adjLeft_comm, Matrix.mul_assoc, junctionAction_adjRight_comm S S' y hy,
    Matrix.mul_assoc]

end Junction

section Rows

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

include xfer roots conj keep positive in
/-- **The action of a place at the junction of `V Vᵛ` is realisable**: the right action of the place on `𝒩 ⊗ V`,
beside `Vᵛ`. -/
theorem junction_place_realisable {N : ℕ} (sort : Fin (N + 1) → Bool) {y : (shoreFamily M).Tup sort → ℂ}
    (hy : IsPlace M sort y) :
    (shoreKindCharts M).Realisable sort [true, false] [true, false]
      (junctionAction (shoreKindCharts M) sort [true] [false] y) := by
  unfold KindCharts.Realisable
  have wL := listChart_wire (M := M) xfer positive sort
  have wT := legString_wire (M := M) C positive [true]
  have wF := legString_wire (M := M) C positive [false]
  have hA := (kindList_place_actions_realisable M xfer roots sort conj keep hy ((shoreKindCharts M).strCarrier [true])
    ((shoreKindCharts M).legString [true]) wT (fun s => strCarrier_pass_mem_side M xfer C positive s [true])).2
  have f1 := hA.tensor wF
  have sp := wL.tensor (legString_split_realisable M positive [true] [false])
  have aL := WordChart.Realisable.assocL wL wT wF
  have aR := WordChart.Realisable.assocR wL wT wF
  have jn := wL.tensor (legString_join_realisable M positive [true] [false])
  refine ((((sp.comp aL).comp f1).comp aR).comp jn).of_eq ?_
  rw [one_kron_coordRelabel, one_kron_coordRelabel, ← Matrix.mul_assoc, coordRelabel_mul_coordRelabel,
    coordRelabel_mul_coordRelabel, coordRelabel_mul, mul_coordRelabel]
  ext p p'
  rfl

namespace Corner

include xfer roots conj keep positive in
/-- **Lemma 15.51 ((10g)), (15.hostplaces) for the rows**: at a place `p_c`, the action `r₁(p_{c₁})` of every place
at the inner junction of the host `(V Vᵛ)^c` commutes with the passage of the fine classes of rows through the host.
-/
theorem bothSides_hostPlacesRows {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    HostPlacesRows M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  intro y hy
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  obtain ⟨l, r, hsl, hsr, a, b, ha, hb, hpcEq⟩ := id hpc
  obtain ⟨l₁, r₁, hsl₁, hsr₁, a₁, b₁, ha₁, hb₁, hyEq⟩ := id hy
  have fa := shore_flipsL M hsl ha
  have fb := shore_flipsR M hsr hb
  have fa₁ := shore_flipsL M hsl₁ ha₁
  have fb₁ := shore_flipsR M hsr₁ hb₁
  set W := bothSidesFP M xfer roots conj keep positive d sort hpc [true, false] with hW
  set R := returning (shoreKindCharts M) sort pc [true, false] with hRdef
  set J := junctionAt (shoreKindCharts M) sort [true] [false] (T := [true, false]) rfl y with hJdef
  -- the product of the two places
  set ind : (shoreFamily M).Tup sort → ℂ :=
    fun z => if (z l = a ∧ z r = b) ∧ (z l₁ = a₁ ∧ z r₁ = b₁) then 1 else 0 with hind
  have hLp : listLeft (shoreFamily M) sort pc = Matrix.diagonal (placeInd sort l r a b) := by
    rw [hpcEq]; exact listLeft_place sort fa fb
  have hRy : listRight (shoreFamily M) sort y = Matrix.diagonal (placeInd sort l₁ r₁ a₁ b₁) := by
    rw [hyEq]; exact listRight_place sort fa₁ fb₁
  have hppy : (shoreFamily M).frameProd sort pc y = ind := by
    rw [frameProd_eq_listRight, hRy]
    funext z
    rw [Matrix.mulVec_diagonal, hpcEq, place_apply_placeInd sort fa fb]
    simp only [placeInd, hind]
    by_cases h1 : z l = a <;> by_cases h2 : z r = b <;> by_cases h3 : z l₁ = a₁ <;> by_cases h4 : z r₁ = b₁ <;>
      simp [h1, h2, h3, h4]
  have hLind : listLeft (shoreFamily M) sort pc *ᵥ ind = ind := by
    rw [hLp]
    funext z
    rw [Matrix.mulVec_diagonal]
    simp only [placeInd, hind]
    by_cases h1 : z l = a <;> by_cases h2 : z r = b <;> by_cases h3 : z l₁ = a₁ <;> by_cases h4 : z r₁ = b₁ <;>
      simp [h1, h2, h3, h4]
  have hRind : (shoreFamily M).frameProd sort ind y = ind := by
    rw [frameProd_eq_listRight, hRy]
    funext z
    rw [Matrix.mulVec_diagonal]
    simp only [placeInd, hind]
    by_cases h1 : z l = a <;> by_cases h2 : z r = b <;> by_cases h3 : z l₁ = a₁ <;> by_cases h4 : z r₁ = b₁ <;>
      simp [h1, h2, h3, h4]
  -- `p_c y` passes the lists
  have hρ : Transparent (listRhoPass (shoreFamily M) sort M.DL) ind := by
    refine rhoPass_transparent_coords sort M.DL
      (fun z => (z l = a ∧ z r = b) ∧ (z l₁ = a₁ ∧ z r₁ = b₁)) (fun z z' hz hz' => ?_)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    by_cases e1 : z' l = a
    · by_cases e2 : z' r = b
      · by_cases e3 : z' l₁ = a₁
        · have e4 : z' r₁ ≠ b₁ := fun e4 => hz' ⟨⟨e1, e2⟩, e3, e4⟩
          refine ⟨r₁, by rw [h4]; exact e4, fun x hx => ?_⟩
          rw [h4] at hx ⊢
          exact DL_block_right M hsr₁ b₁ x hx
        · refine ⟨l₁, by rw [h3]; exact e3, fun x hx => ?_⟩
          rw [h3] at hx ⊢
          exact DL_block_left M hsl₁ ha₁ x hx
      · refine ⟨r, by rw [h2]; exact e2, fun x hx => ?_⟩
        rw [h2] at hx ⊢
        exact DL_block_right M hsr b x hx
    · refine ⟨l, by rw [h1]; exact e1, fun x hx => ?_⟩
      rw [h1] at hx ⊢
      exact DL_block_left M hsl ha x hx
  -- the anchor
  set t : (shoreFamily M).Tup sort × strType q [true, false] → ℂ :=
    Evaluation.Frames.tensorVec ind (strSeed M [true, false]) with ht
  have hQt : R *ᵥ t = t := by
    obtain ⟨A, -, -, hAs, e⟩ := returning_place_split M hpc [true, false]
    rw [hRdef, e, ht, kronecker_mulVec_tensorVec', hLind, ← Matrix.mulVec_mulVec, hAs, refBlock_seed]
  have hJt : J *ᵥ t = t := by
    have e1 : t ∘ (strSplit sort [true] [false]).symm =
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec ind (strSeed M [true])) (strSeed M [false]) := by
      funext ⟨⟨z, x₁, u₁⟩, x₂, u₂⟩
      show ind z * strSeed M [true, false] (x₁, (x₂, u₂)) =
        ind z * strSeed M [true] (x₁, u₁) * strSeed M [false] (x₂, u₂)
      simp only [strSeed, if_true, Bool.false_eq_true, if_false, mul_one]
      ring
    have e2 : Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec ind (strSeed M [true])) (strSeed M [false]) ∘
        strSplit sort [true] [false] = t := by
      funext ⟨z, x₁, x₂, u⟩
      show ind z * strSeed M [true] (x₁, ()) * strSeed M [false] (x₂, u) =
        ind z * strSeed M [true, false] (x₁, (x₂, u))
      simp only [strSeed, if_true, Bool.false_eq_true, if_false, mul_one]
      ring
    change junctionAction (shoreKindCharts M) sort [true] [false] y *ᵥ t = t
    unfold junctionAction
    rw [Matrix.submatrix_mulVec_equiv, e1, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      adjRight_mulVec_tensorVec_of_transparent sort _ y ind _ (strSeed_transparent M [true]), hRind, e2]
  have ht0 : t ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (legSeed_ne M)
    let z₀ : (shoreFamily M).Tup sort := fun i =>
      if h : sort i = false then cast (congrArg (shoreFamily M).X (h.trans hsl.symm)).symm a
      else cast (congrArg (shoreFamily M).X ((show sort i = true by simpa using h).trans hsr.symm)).symm b
    have zL : ∀ (i : Fin (N + 1)) (hi : sort i = false) (c : (shoreFamily M).X (sort i)),
        HEq c S.charts.left.referenceClass → z₀ i = c := by
      intro i hi c hc
      simp only [z₀, dif_pos hi]
      exact eq_of_heq ((cast_heq _ _).trans (ha.trans hc.symm))
    have zR : ∀ (i : Fin (N + 1)) (hi : sort i = true) (c : (shoreFamily M).X (sort i)),
        HEq c S.charts.right.referenceClass → z₀ i = c := by
      intro i hi c hc
      have hi' : ¬ sort i = false := by rw [hi]; simp
      simp only [z₀, dif_neg hi']
      exact eq_of_heq ((cast_heq _ _).trans (hb.trans hc.symm))
    intro h0
    have e := congrFun h0 (z₀, (x, (x, ())))
    have hz : ind z₀ = 1 := by
      rw [hind]
      simp only
      rw [if_pos ⟨⟨zL l hsl a ha, zR r hsr b hb⟩, zL l₁ hsl₁ a₁ ha₁, zR r₁ hsr₁ b₁ hb₁⟩]
    simp only [ht, Evaluation.Frames.tensorVec, hz, Pi.zero_apply, one_mul] at e
    simp only [strSeed, if_true, Bool.false_eq_true, if_false, mul_one] at e
    exact mul_ne_zero hx (star_ne_zero.mpr hx) e
  -- `t` is transparent for the passage of the fine classes of rows
  have hlist : Transparent (rowListPass M sort [true, false]) t :=
    Transparent.successive hρ (stripPass_seed M hfin [true, false])
  have hc_l : Transparent (rowsPass M sort pc [true, false]) t := by
    have h := (rowsTheta_data M sort hpc [true, false]).transparent hQt hlist
    rwa [hQt] at h
  have htr : Transparent (Section15Steps.stringPass d (finePassOf W) [(false, false)] *
      ((1 : Matrix (stringWire d [(false, false)]) (stringWire d [(false, false)]) ℂ) ⊗ₖ R)) t := by
    intro a₂ c₂
    rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, hQt, stringPass_rowLetter_block]
    refine (hc_l a₂.1 c₂.1).trans ?_
    have hiff : a₂.1 = c₂.1 ↔ a₂ = c₂ :=
      ⟨fun e => Prod.ext e (Subsingleton.elim _ _), fun e => congrArg Prod.fst e⟩
    by_cases hac : a₂ = c₂
    · rw [if_pos (hiff.mpr hac), if_pos hac]
    · rw [if_neg (fun e => hac (hiff.mp e)), if_neg hac]
  -- the projection `J R`
  have hcen := (isPlace_letterFacts M sort y hy).2.1
  have hJR : J * R = R * J := hostJunction_returning_comm pc [true] [false] rfl y hcen
  have hJh : Jᴴ = J := by
    change (junctionAction (shoreKindCharts M) sort [true] [false] y)ᴴ =
      junctionAction (shoreKindCharts M) sort [true] [false] y
    unfold junctionAction
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hyEq,
      adjRight_place_herm sort _ fa₁ fb₁]
  have hJJ : J * J = J := by
    change junctionAction (shoreKindCharts M) sort [true] [false] y *
        junctionAction (shoreKindCharts M) sort [true] [false] y =
      junctionAction (shoreKindCharts M) sort [true] [false] y
    rw [← junctionAction_mul, (isPlace_letterFacts M sort y hy).1]
  have hRh : Rᴴ = R := returning_herm M hpc [true, false]
  have hRR : R * R = R := returning_idem' M hpc [true, false]
  have hEh : (J * R)ᴴ = J * R := by rw [Matrix.conjTranspose_mul, hRh, hJh, ← hJR]
  have hEE : J * R * (J * R) = J * R := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R J R, ← hJR, Matrix.mul_assoc J R R, hRR, ← Matrix.mul_assoc J J R, hJJ]
  have hQE : R * (J * R) = J * R := by
    rw [← Matrix.mul_assoc, ← hJR, Matrix.mul_assoc, hRR]
  have hEt : (J * R) *ᵥ t = t := by rw [← Matrix.mulVec_mulVec, hQt, hJt]
  have hEr : (shoreKindCharts M).Realisable sort (padded []) (padded []) (J * R) :=
    WordChart.Realisable.comp (kindList_returning_realisable M xfer roots conj keep sort positive hpc [true, false])
      (junction_place_realisable M xfer roots conj keep positive sort hy)
  -- the range lemma at the host
  have hcomm := cutString_comm_of_transparent (T := []) xfer conj keep W [(false, false)] hEr hEh hEE hQE ht0 hQt
    hEt htr
  have hb := (commutesPass_iff_block _ _ _).mp hcomm
  change CommutesPass W.cL W.cL J
  rw [commutesPass_iff_block]
  intro a₂ c₂
  have k := hb (show stringWire d [(false, false)] from (a₂, ())) (show stringWire d [(false, false)] from (c₂, ()))
  rw [passageBlock_mul_cut, stringPass_rowLetter_block] at k
  have hon := W.onRangeL.2.2.1 a₂ c₂
  set B := passageBlock W.cL a₂ c₂ with hB
  change B * R * (J * R) = (J * R) * (B * R) at k
  calc B * J = B * R * J := by rw [hon.1]
    _ = B * (J * R) := by rw [Matrix.mul_assoc, ← hJR]
    _ = B * R * (J * R) := by rw [hon.1]
    _ = J * R * (B * R) := k
    _ = J * B := by rw [hon.1, Matrix.mul_assoc, hon.2]

end Corner

end Rows

end SymPlGH.Paper.Section15Steps
