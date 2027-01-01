module

public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Paper.Section13CompletionActions
public import SymPlGH.Paper.Section13OneRestriction
public import SymPlGH.Paper.Section13Renumberings
public import SymPlGH.Paper.Section13RenumberingComparison
public import SymPlGH.Paper.PrintedForms.CompositeCompletion
/-!
# The tree, the renumberings and one restriction for a family of label wires (Lemma 13.29(f))

Let `F` be a family of label wires (`CodeFamily σ`), with the slots of the list wire listed by
`sort`, and let `R` be orthonormal coordinates of its algebra of numberings (a `SlotResolution`).

* `famRegAlg R` is the algebra of numberings of the family as a regular algebra (product
  `F.compMulOf sort R.ι`, unit `R.ιᴴ 1`), and `famRefPass R P` the passage of the list wire through
  a carrier `P` restricted to the numberings (`F.compPass P sort R.ι`, inverse its adjoint).
* `fam_tree`: Lemma 13.25 for the family; `fam_refValue_eq_completion`: the reference tree of an
  expression is the completion of its value.
* `fam_renumberings`: Lemma 13.27 for the family, the comparisons made for each slot, that is for
  each number of each wire.
* `fam_restriction`: Lemma 13.28 for the family, with the algebra of lists `frameRegAlg` and the
  passages `frameRefPass P` of the list wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyTree

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.OneRestriction SymPlGH.Paper.Renumberings
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- A passage is determined by its matrix: the inverse is unique. -/
theorem refPassage_ext {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    {P Q : RefPassage Λ Y ℂ} (h : P.c = Q.c) : P = Q := by
  have e : P.cinv = Q.cinv := by
    calc P.cinv = P.cinv * (Q.c * Q.cinv) := by rw [Q.c_cinv, Matrix.mul_one]
      _ = (P.cinv * P.c) * Q.cinv := by rw [h, Matrix.mul_assoc]
      _ = Q.cinv := by rw [P.cinv_c, Matrix.one_mul]
  cases P; cases Q
  simp only at h e
  subst h; subst e
  rfl

/-- **The algebra of numberings of the family** as a regular algebra. -/
def famRegAlg : RegAlgebra (Fin k) ℂ where
  mul := F.compMulOf sort R.ι
  unit := R.ιᴴ *ᵥ F.frameUnit sort
  unit_mul := R.compMulOf_unit_mul

/-- **The passage of the list wire through a carrier, restricted to the numberings.** -/
def famRefPass {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) : RefPassage (Fin k) Y ℂ where
  c := F.compPass P sort R.ι
  cinv := (F.compPass P sort R.ι)ᴴ
  c_cinv := (R.compPass_unitary' P).2
  cinv_c := (R.compPass_unitary' P).1

theorem famRegAlg_assoc : (famRegAlg R).Assoc := R.compMulOf_assoc

theorem famRegAlg_mul_unit (i a : Fin k) :
    ∑ b, (famRegAlg R).unit b * (famRegAlg R).mul i (a, b) = if i = a then 1 else 0 :=
  R.compMulOf_mul_unit i a

theorem famRefPass_productLaw {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    PassageProductLaw (famRegAlg R) (famRefPass R P) :=
  fun y' v x y x' => R.compPass_mul' P y' v x x' y

theorem famRefPass_unit {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    (famRefPass R P).PassUnit (famRegAlg R) :=
  fun y' v y => F.compPass_unit P sort R.ι R.iso (R.comm P) y' v y

/-- **The list wire passes a tensor carrier one factor after the other.** -/
theorem famRefPass_tensor {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (P : F.Carrier Y) (Q : F.Carrier Z) :
    famRefPass R (P.tensor Q) = (famRefPass R P).cable (famRefPass R Q) := by
  apply refPassage_ext
  ext ⟨⟨y, z⟩, v⟩ ⟨u, ⟨y₀, z₀⟩⟩
  rw [RefPassage.cable_c_apply]
  change F.compPass (P.tensor Q) sort R.ι ((y, z), v) (u, (y₀, z₀)) = _
  rw [compPass_tensor R P Q]
  have h := congrFun (congrFun (passageBlock_successiveCarrierPassage (F.compPass P sort R.ι)
    (F.compPass Q sort R.ι) v u) (y, z)) (y₀, z₀)
  simp only [passageBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply] at h
  exact h

/-- **Lemma 13.25 for a family of label wires.** Completions over the algebra of numberings of the
family, with the passages of the list wire through carriers of the family:
(a) `f̂` commutes with both actions, is the only such map with `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and is
`η ⊗ η' ⊗ y ↦ η η' ⊗ f(y)` when `f` commutes with the passages; (b) `(q f)^` is the composition
node of `q̂` and `f̂`, entry by entry; (c) the completion of `f ⊗ f'` is the tensor node of `f̂`
and `f̂'`, the list wire passing the tensor carrier one factor after the other; (d) a number `z`,
read as a map of the empty string, has `ẑ(η ⊗ η') = z η η'`. -/
theorem fam_tree {Y V Y'' X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (P : F.Carrier Y) (Q : F.Carrier V) (Q'' : F.Carrier Y'') (PX : F.Carrier X)
    (PX' : F.Carrier X') (f : Matrix V Y ℂ) (q : Matrix Y'' V ℂ) (f' : Matrix X' X ℂ) :
    let A := famRegAlg R
    let PY := famRefPass R P
    let PV := famRefPass R Q
    -- (a)
    ((∀ x : Fin k → ℂ, completion A PY PV f * edgeLeftAct A x =
        (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * completion A PY PV f) ∧
      (∀ z : Fin k → ℂ, completion A PY PV f * edgeRightAct A PY z =
        numberedRightAct A PV z * completion A PY PV f) ∧
      completion A PY PV f * edgeUnits A = unitCols A * f ∧
      (∀ T : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
        (∀ x : Fin k → ℂ, T * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V ℂ)) * T) →
        (∀ z : Fin k → ℂ, T * edgeRightAct A PY z = numberedRightAct A PV z * T) →
        T * edgeUnits A = unitCols A * f → T = completion A PY PV f) ∧
      (PV.c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * PY.c →
        completion A PY PV f = Matrix.of fun p r => A.mul p.1 r.1 * f p.2 r.2)) ∧
    -- (b)
    (completion A PY (famRefPass R Q'') (q * f) =
        compNode A (completion A PV (famRefPass R Q'') q) (completion A PY PV f) ∧
      ∀ (i : Fin k) (y'' : Y'') (a b : Fin k) (y : Y),
        completion A PY (famRefPass R Q'') (q * f) (i, y'') ((a, b), y) =
          ∑ t, ∑ v : V, completion A PV (famRefPass R Q'') q (i, y'') ((a, t), v) *
            ∑ u, A.unit u * completion A PY PV f (t, v) ((u, b), y)) ∧
    -- (c)
    completion A (famRefPass R (P.tensor PX)) (famRefPass R (Q.tensor PX')) (f ⊗ₖ f') =
      tensorNode A PY (completion A PY PV f) (completion A (famRefPass R PX) (famRefPass R PX') f') ∧
    -- (d)
    (∀ (z : Matrix Unit Unit ℂ) (i a b : Fin k),
      completion A (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) z (i, ()) ((a, b), ()) =
        z () () * A.mul i (a, b)) := by
  intro A PY PV
  refine ⟨completion_actions A (famRegAlg_assoc R) (famRegAlg_mul_unit R) PY PV
      (famRefPass_productLaw R P) (famRefPass_productLaw R Q) (famRefPass_unit R P)
      (famRefPass_unit R Q) f,
    completion_comp_printed A PY PV (famRefPass R Q'') q f, ?_, completion_trivial A⟩
  rw [famRefPass_tensor, famRefPass_tensor]
  exact completion_tensor A PY PV (famRefPass R PX) (famRefPass R PX') f f'

/-- **The reference tree of an expression is the completion of its value**, for the family: the
tree built over the algebra of numberings of the family with the passages of the list wire through
the carriers `P a` of the letters. -/
theorem fam_refValue_eq_completion {m : ℕ} {S : CouponSignature m} (dim : Fin m → ℕ)
    (P : ∀ a, F.Carrier (Fin (dim a)))
    (mat : ∀ j, Matrix (WordIdx dim (S.output j)) (WordIdx dim (S.input j)) ℂ)
    {u v : List (Fin m)} (e : Expr S u v) :
    Expr.refValue (famRegAlg R) dim (fun a => famRefPass R (P a)) mat e =
      completion (famRegAlg R) (wordPassage (fun a => famRefPass R (P a)) u)
        (wordPassage (fun a => famRefPass R (P a)) v) (Expr.value dim mat e) :=
  Expr.refValue_eq_completion (famRegAlg R) dim _ mat e

/-! ### The renumberings of the family -/

/-- The projection `Q_g = π_g^* π_g` onto the component of `g`. -/
def resQ (g : SlotPerm (F.slotCount sort)) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g

theorem resQ_mul (g h : SlotPerm (F.slotCount sort)) :
    resQ R g * resQ R h = if g = h then resQ R g else 0 := by
  unfold resQ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.compPi sort R.ι R.α g), R.pi_orth g h]
  split_ifs with e
  · subst e; rw [Matrix.one_mul]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

theorem resQ_adjoint (g : SlotPerm (F.slotCount sort)) : (resQ R g)ᴴ = resQ R g := by
  simp only [resQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem sum_resQ : ∑ g, resQ R g = 1 := R.pi_complete

/-- The products of the comparisons along a list of slots: the sum of the projections of the
renumberings that agree with `g` on the list. -/
theorem prod_comparison_list (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (g : SlotPerm (F.slotCount sort)) :
    ∀ l : List (Fin (n + 2)),
      (l.map fun i => comparison R (slotPerm sort g i) i).prod =
        ∑ h, if (∀ i ∈ l, slotPerm sort h i = slotPerm sort g i) then resQ R h else 0
  | [] => by
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, false_imp_iff, imp_true_iff,
      ite_true]
    exact (sum_resQ R).symm
  | i :: l => by
    rw [List.map_cons, List.prod_cons, prod_comparison_list full g l,
      comparison_eq_sum_resolution R full, Finset.sum_filter]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have inner : ∀ h' : SlotPerm (F.slotCount sort),
        (if slotPerm sort h i = slotPerm sort g i then
            (F.compPi sort R.ι R.α h)ᴴ * F.compPi sort R.ι R.α h else 0) *
          (if (∀ i ∈ l, slotPerm sort h' i = slotPerm sort g i) then resQ R h' else 0) =
        if h' = h then
          (if slotPerm sort h i = slotPerm sort g i ∧ (∀ i ∈ l, slotPerm sort h i = slotPerm sort g i)
            then resQ R h else 0) else 0 := by
      intro h'
      change (if _ then resQ R h else 0) * _ = _
      by_cases e : h' = h
      · subst e
        by_cases a : slotPerm sort h' i = slotPerm sort g i <;>
          by_cases b : ∀ i ∈ l, slotPerm sort h' i = slotPerm sort g i <;>
          simp [a, b, resQ_mul]
      · have e' : h ≠ h' := fun x => e x.symm
        by_cases a : slotPerm sort h i = slotPerm sort g i <;>
          by_cases b : ∀ i ∈ l, slotPerm sort h' i = slotPerm sort g i <;>
          simp [a, b, e, e', resQ_mul]
    simp only [inner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, List.mem_cons,
      forall_eq_or_imp]

/-- `Q_g = ∏_i D_{g(i) i}`, the product over the slots in their order (the comparisons commute). -/
theorem resQ_eq_prod_comparison (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (g : SlotPerm (F.slotCount sort)) :
    resQ R g = (List.ofFn fun i => comparison R (slotPerm sort g i) i).prod := by
  rw [List.ofFn_eq_map, prod_comparison_list R full g]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hg
    have : ¬ ∀ i ∈ List.finRange (n + 2), slotPerm sort h i = slotPerm sort g i := by
      intro hall
      exact hg (slotPerm_injective sort (Equiv.ext fun i => hall i (List.mem_finRange i)))
    simp only [List.mem_finRange, true_implies] at this
    simp only [List.mem_finRange, true_implies, if_neg this]
  · simp

/-- **Lemma 13.27 for a family of label wires**, with the renumberings of the family, the
comparisons being made for each slot of the list wire, that is for each number of each wire:
(a) `π_g π_h^* = [g = h]`, `∑ π_g^* π_g = 1`, so the `Q_g` are pairwise orthogonal projections with
sum `1`; (b) `π_g` commutes with the left action, `π_g(η ⊗ η' η'') = π_g(η ⊗ η') α_g(η'')`, and the
renumberings pass every carrier of the family; (c) at a branching, `(π_g ⊗ π_h) δ` vanishes on the
component of `k'` unless `k' = g h`; (d) `π_g (1 ⊗ γ_j) = β_{g(j)}`; (e) `D_{ji}` is the sum of the
`Q_g` with `g(i) = j`, and `Q_g = ∏_i D_{g(i) i}`. -/
theorem fam_renumberings (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    -- (a)
    (∀ g h, F.compPi sort R.ι R.α g * (F.compPi sort R.ι R.α h)ᴴ = if g = h then 1 else 0) ∧
    ∑ g, (F.compPi sort R.ι R.α g)ᴴ * F.compPi sort R.ι R.α g = 1 ∧
    (∀ g h, resQ R g * resQ R h = if g = h then resQ R g else 0) ∧ (∀ g, (resQ R g)ᴴ = resQ R g) ∧
    -- (b)
    (∀ g (i a b c : Fin k), ∑ t, F.compPi sort R.ι R.α g i (t, c) * F.compMulOf sort R.ι t (a, b) =
      ∑ t, F.compMulOf sort R.ι i (a, t) * F.compPi sort R.ι R.α g t (b, c)) ∧
    (∀ g (i a b c : Fin k), ∑ t, F.compPi sort R.ι R.α g i (a, t) * F.compMulOf sort R.ι t (b, c) =
      ∑ t, ∑ s, F.compMulOf sort R.ι i (t, s) * F.compPi sort R.ι R.α g t (a, b) * R.α g s c) ∧
    (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) g,
      F.compPass P sort R.ι * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * F.compPass P sort R.ι) ∧
    -- (c)
    (∀ g h k', k' ≠ g * h →
      branch (F.compMulOf sort R.ι) (R.ιᴴ *ᵥ F.frameUnit sort) R.α g h *
        (F.compPi sort R.ι R.α k')ᴴ = 0) ∧
    -- (d)
    (∀ g j, F.compPi sort R.ι R.α g * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ slotMat F sort R j) =
      slotBeta F sort R (slotPerm sort g j)) ∧
    -- (e)
    (∀ j i, comparison R j i = ∑ g ∈ Finset.univ.filter (fun g : SlotPerm (F.slotCount sort) =>
      slotPerm sort g i = j), resQ R g) ∧
    (∀ g, resQ R g = (List.ofFn fun i => comparison R (slotPerm sort g i) i).prod) :=
  ⟨R.pi_orth, R.pi_complete, resQ_mul R, resQ_adjoint R, renumbering_leftAction R,
    renumbering_rightProduct R, fun P g => renumbering_passage R P g,
    renumbering_branch_component R, renumbering_slotImage R, comparison_eq_sum_resolution R full,
    resQ_eq_prod_comparison R full⟩

/-! ### One restriction for the family -/

/-- **The algebra of lists of the family** (the frame on `sort`) as a regular algebra. -/
def frameRegAlg : RegAlgebra (F.Tup sort) ℂ where
  mul := F.frameMul sort
  unit := F.frameUnit sort
  unit_mul := fun i b => by
    simp only [frameUnit, one_mul]
    exact F.frame_unit_mul sort i b

/-- **The passage of the list wire through a carrier**: the cable of the passages of its slots. -/
def frameRefPass {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    RefPassage (F.Tup sort) Y ℂ where
  c := F.framePassage P sort
  cinv := (F.framePassage P sort)ᴴ
  c_cinv := (cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).1
  cinv_c := (cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))).2

/-- **Lemma 13.28 for a family of label wires.** With `p = ι ιᴴ` the projection of the lists onto
the numberings (`p` is the regular projection, `R.range`): `p` commutes with the product of the
list wire on either factor and is carried unchanged across every carrier of the family; hence
`f̂^list (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂^list = f̂^list (1 ⊗ p ⊗ 1)`, and the restriction of
`(p ⊗ 1) f̂^list` to `N ⊗ N ⊗ Y` is `f̂`, the completion over the algebra of numberings of the
family. -/
theorem fam_restriction {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (P : F.Carrier Y) (Q : F.Carrier V) (f : Matrix V Y ℂ) :
    let p := R.ι * R.ιᴴ
    let fl := completion (frameRegAlg (F := F) (sort := sort)) (frameRefPass P) (frameRefPass Q) f
    F.frameMul sort * (p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) = p * F.frameMul sort ∧
    F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) = p * F.frameMul sort ∧
    (∀ {Z : Type} [Fintype Z] [DecidableEq Z] (PZ : F.Carrier Z),
      F.framePassage PZ sort * (p ⊗ₖ (1 : Matrix Z Z ℂ)) =
        ((1 : Matrix Z Z ℂ) ⊗ₖ p) * F.framePassage PZ sort) ∧
    fl * ((p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (p ⊗ₖ (1 : Matrix V V ℂ)) * fl ∧
    (p ⊗ₖ (1 : Matrix V V ℂ)) * fl =
      fl * (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (R.ιᴴ ⊗ₖ (1 : Matrix V V ℂ)) * ((p ⊗ₖ (1 : Matrix V V ℂ)) * fl) *
        ((R.ι ⊗ₖ R.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f := by
  intro p fl
  have mulL := R.frameMul_regular_left
  have mulR := R.frameMul_regular_right
  have proj := completion_projection (frameRegAlg (F := F) (sort := sort)) (frameRefPass P)
    (frameRefPass Q) f mulL mulR (R.comm P) (R.comm Q)
  refine ⟨mulL, mulR, fun PZ => R.comm PZ, proj.1, proj.2, ?_⟩
  rw [restrict_completion (frameRegAlg (F := F) (sort := sort)) (frameRefPass P) (frameRefPass Q) f
    mulL (R.comm P) (R.comm Q) rfl R.iso]
  have hA : restrictAlgebra (frameRegAlg (F := F) (sort := sort)) mulL (rfl : R.ι * R.ιᴴ = p) R.iso =
      famRegAlg R := by
    unfold restrictAlgebra famRegAlg
    congr 1
    exact (compMulOf_eq R).symm
  have hP : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (PZ : F.Carrier Z),
      restrictPassage (frameRefPass PZ) (R.comm PZ) (rfl : R.ι * R.ιᴴ = p) R.iso = famRefPass R PZ := by
    intro Z _ _ PZ
    apply refPassage_ext
    rfl
  rw [hA, hP, hP]

end SymPlGH.Paper.StepsFamilyTree
