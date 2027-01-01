module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.LeftLinear
public import SymPlGH.Evaluation.Odd.Record.RightAction
public import SymPlGH.Evaluation.Odd.Record.Snake

/-!
# The calculus of opened maps

Lemma 13.25 (opened maps `E F(u) → F(v)`, the composition and tensor rules), Lemma 15.24.

* `atUnit_compNode`, `compNode_assoc`: the composition of opened maps is read at the unit as the matrix
  product, and it is associative (no law of the reference is used).
* `ocomp_assoc`, `oid_eq_leftExtend`, `ocomp_oid_right`, `ocomp_oid_left` (for left-linear maps).
* `ocut_ocomp`: the cut by an element of `R` on the output commutes with composition on the left.
* `tensorConj_mul`, `otensor_ocomp`: the interchange law, for a right-linear first factor and a second
  outer factor whose value at the unit commutes with left multiplication on `R`.
* `ocomp_ocomplete`, `otensor_ocomplete`, `oid_eq_ocomplete`: completions compose and tensor as matrices.
* `snake_opened`: the snake identity on opened maps, from `RecordDatum.Snake`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Generic

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V W X : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X]

omit [Fintype Y] [Fintype W] [DecidableEq Y] [DecidableEq V] [DecidableEq W] in
/-- Composition as a sum over the middle pairs against the value at the unit. -/
theorem compNode_eq_sum (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (p : Λ × W) (q : (Λ × Λ) × Y) :
    compNode A Z M p q = ∑ b : Λ × V, Z p ((q.1.1, b.1), b.2) * atUnit A M b (q.1.2, q.2) := by
  rw [Fintype.sum_prod_type]
  rfl

/-- Reassociation of a double sum of products. -/
theorem sum_assoc_aux {β γ : Type} [Fintype β] [Fintype γ] (h : β → 𝕜) (z : β → γ → 𝕜) (m : γ → 𝕜) :
    ∑ b, h b * ∑ c, z b c * m c = ∑ c, (∑ b, h b * z b c) * m c := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [DecidableEq W] [Fintype W] in
/-- **Composition read at the unit is the matrix product.** -/
theorem atUnit_compNode (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    atUnit A (compNode A Z M) = atUnit A Z * atUnit A M := by
  ext p q
  have e1 : atUnit A (compNode A Z M) p q =
      ∑ u, A.unit u * ∑ b : Λ × V, Z p ((u, b.1), b.2) * atUnit A M b q := by
    simp only [atUnit, Matrix.of_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [compNode_eq_sum]; rfl
  have e2 : (atUnit A Z * atUnit A M) p q =
      ∑ b : Λ × V, (∑ u, A.unit u * Z p ((u, b.1), b.2)) * atUnit A M b q := by
    simp only [Matrix.mul_apply, atUnit, Matrix.of_apply]
  rw [e1, e2]
  exact sum_assoc_aux (fun u => A.unit u) (fun u b => Z p ((u, b.1), b.2)) (fun b => atUnit A M b q)

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [DecidableEq W] [DecidableEq X] [Fintype X] in
/-- **Composition of opened maps is associative.** -/
theorem compNode_assoc (A : RegAlgebra Λ 𝕜) (H : Matrix (Λ × X) ((Λ × Λ) × W) 𝕜)
    (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A H (compNode A Z M) = compNode A (compNode A H Z) M := by
  ext p q
  rw [compNode_eq_sum, compNode_eq_sum, atUnit_compNode]
  have e : ∀ b : Λ × V, compNode A H Z p ((q.1.1, b.1), b.2) =
      ∑ c : Λ × W, H p ((q.1.1, c.1), c.2) * atUnit A Z c (b.1, b.2) := fun b => compNode_eq_sum _ _ _ _ _
  simp only [Matrix.mul_apply, e]
  exact sum_assoc_aux (fun c => H p ((q.1.1, c.1), c.2)) (fun c b => atUnit A Z c b)
    (fun b => atUnit A M b (q.1.2, q.2))

section Interchange

set_option linter.unusedSectionVars false

variable {V' W' Y' : Type} [Fintype V'] [DecidableEq V'] [Fintype W'] [DecidableEq W']
  [Fintype Y'] [DecidableEq Y']

/-- The first-factor passage times the first-factor action of `T` is the first-factor extension of
`PV.c * T`. -/
theorem passFirst_mul_onFirst (PV : RefPassage Λ V 𝕜) (T : Matrix (Λ × V) (Y × Λ) 𝕜) :
    passFirst PV V' * onFirst T V' = kronFirst (PV.c * T) V' := by
  ext ⟨v, a, v'⟩ ⟨y, b, y'⟩
  simp only [passFirst, onFirst, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The first-factor action of `S` times the first-factor extension of `T` is the first-factor
action of `S T`. -/
theorem onFirst_mul_kronFirst (S : Matrix (Λ × W) (V × Λ) 𝕜) (T : Matrix (V × Λ) (Y × Λ) 𝕜) :
    onFirst S V' * kronFirst T V' = onFirst (S * T) V' := by
  ext ⟨i, w, v'⟩ ⟨y, b, y'⟩
  simp only [onFirst, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An operator of left-multiplication type passes `I ⊗ S` for `S` commuting with left
multiplications (rectangular `S`). -/
theorem onSecond_kronFirst_comm' (A : RegAlgebra Λ 𝕜) {T : Matrix (V × Λ) (Y × Λ) 𝕜}
    (w : V → Y → Λ → 𝕜) (hT : ∀ v a y b, T (v, a) (y, b) = ∑ t, w v y t * A.mul a (t, b))
    {S : Matrix (Λ × W') (Λ × V') 𝕜}
    (hS : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix W' W' 𝕜)) * S = S * (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜))) :
    onSecond V S * kronFirst T V' = kronFirst T W' * onSecond Y S := by
  ext ⟨v, a, w'⟩ ⟨y, b, y'⟩
  simp only [onSecond, kronFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hT]
  exact (leftType_pass A hS (w v y) a w' b y').symm

/-- **The interchange law at the unit**: the tensor rule composed with the tensor rule is the tensor
rule of the composites, for a right-linear first factor `F` and a left-linear second factor `G'`. -/
theorem tensorConj_mul (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (G : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) (G' : Matrix (Λ × W') ((Λ × Λ) × V') 𝕜)
    (F : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (F' : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (hF : RightLin A PY PV (atUnit A F))
    (hG' : ∀ x, (leftMulR A x ⊗ₖ (1 : Matrix W' W' 𝕜)) * atUnit A G' =
      atUnit A G' * (leftMulR A x ⊗ₖ (1 : Matrix V' V' 𝕜))) :
    tensorConj A PV G G' * tensorConj A PY F F' = tensorConj A PY (compNode A G F) (compNode A G' F') := by
  set Tt := PV.c * atUnit A F * PY.cinv with hTtdef
  have hTt : ∀ z', Tt * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z') =
      ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z') * Tt := by
    intro z'
    have h := hF z'
    unfold passRightAct at h
    calc PV.c * atUnit A F * PY.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z')
          = PV.c * (atUnit A F * (PY.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A z') * PY.c)) *
              PY.cinv := by
            simp only [Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]
      _ = PV.c * (PV.cinv * ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z') * PV.c * atUnit A F) *
              PY.cinv := by rw [h]
      _ = ((1 : Matrix V V 𝕜) ⊗ₖ rightMulR A z') * (PV.c * atUnit A F * PY.cinv) := by
            simp only [← Matrix.mul_assoc, PV.c_cinv, Matrix.one_mul]
  have hFhat : atUnit A F * PY.cinv = PV.cinv * Tt := by
    simp only [Tt, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
  have hTe := eq_leftType_of_comm_rightMul A hTt
  have hcomm := onSecond_kronFirst_comm' (T := Tt) A
    (fun v y t => ∑ u, A.unit u * Tt (v, t) (y, u)) hTe hG'
  rw [tensorConj_eq, tensorConj_eq, tensorConj_eq, atUnit_compNode, atUnit_compNode, hFhat,
    passFirst_onFirst]
  calc onFirst (atUnit A G * PV.cinv) W' * onSecond V (atUnit A G') * passFirst PV V' *
        (passFirstInv PV V' * kronFirst Tt V' * onSecond Y (atUnit A F') * passFirst PY Y')
        = onFirst (atUnit A G * PV.cinv) W' * (onSecond V (atUnit A G') * kronFirst Tt V') *
            onSecond Y (atUnit A F') * passFirst PY Y' := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (passFirst PV V'), passFirst_mul_inv, Matrix.one_mul]
    _ = onFirst (atUnit A G * PV.cinv) W' * kronFirst Tt W' *
            onSecond Y (atUnit A G' * atUnit A F') * passFirst PY Y' := by
          rw [hcomm, ← onSecond_mul]
          simp only [Matrix.mul_assoc]
    _ = onFirst (atUnit A G * atUnit A F * PY.cinv) W' * onSecond Y (atUnit A G' * atUnit A F') *
            passFirst PY Y' := by
          rw [onFirst_mul_kronFirst]
          congr 3
          simp only [Tt, ← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (atUnit A G) PV.cinv PV.c, PV.cinv_c, Matrix.mul_one]

end Interchange

section Reindex

set_option linter.unusedSectionVars false

variable {V₂ W₂ Y₂ : Type} [Fintype V₂] [DecidableEq V₂] [Fintype W₂] [DecidableEq W₂]
  [Fintype Y₂] [DecidableEq Y₂]

/-- The node composite of two left extensions is the left extension of their product. -/
theorem compNode_leftExtend_leftExtend (A : RegAlgebra Λ 𝕜) (T₁ : Matrix (Λ × W) (Λ × V) 𝕜)
    (T₂ : Matrix (Λ × V) (Λ × Y) 𝕜) :
    compNode A (leftExtend A T₁) (leftExtend A T₂) = leftExtend A (T₁ * T₂) := by
  rw [compNode_leftExtend, atUnit_leftExtend]

/-- The unit reading of a reindexed map is the reindexed unit reading. -/
theorem atUnit_submatrix (A : RegAlgebra Λ 𝕜) (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (eV : V₂ ≃ V)
    (eY : Y₂ ≃ Y) :
    atUnit A (M.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV)
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) eY)) =
      (atUnit A M).submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl Λ) eY) := by
  ext p q
  simp [atUnit]

/-- **Composition commutes with reindexing the words.** -/
theorem compNode_submatrix (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (eW : W₂ ≃ W) (eV : V₂ ≃ V) (eY : Y₂ ≃ Y) :
    compNode A (Z.submatrix (Equiv.prodCongr (Equiv.refl Λ) eW) (Equiv.prodCongr (Equiv.refl (Λ × Λ)) eV))
        (M.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl (Λ × Λ)) eY)) =
      (compNode A Z M).submatrix (Equiv.prodCongr (Equiv.refl Λ) eW)
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) eY) := by
  ext p q
  rw [compNode_eq_sum, Matrix.submatrix_apply, compNode_eq_sum, atUnit_submatrix]
  rw [← (Equiv.prodCongr (Equiv.refl Λ) eV).sum_comp]
  rfl

end Reindex

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Composition of opened maps is associative.** -/
theorem ocomp_assoc {u v w x : List (Fin R.letters)} (h : R.OMap w x) (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws h (ocomp laws g f) = ocomp laws (ocomp laws h g) f :=
  compNode_assoc _ h g f

/-- The opened identity is the extension of the identity. -/
theorem oid_eq_leftExtend (u : List (Fin R.letters)) :
    oid laws u = leftExtend (R.regAlgebra laws) 1 := by
  rw [oid, completion_eq_leftExtend, conjugate_one]

/-- **The identity on the right.** -/
theorem ocomp_oid_right {u v : List (Fin R.letters)} (f : R.OMap u v) : ocomp laws f (oid laws u) = f := by
  ext p q
  have h1 : atUnit (R.regAlgebra laws) (oid laws u) = 1 := by
    rw [oid_eq_leftExtend, atUnit_leftExtend]
  simp only [ocomp, compNode, Matrix.of_apply]
  have h2 : ∀ t v', ∑ w, (R.regAlgebra laws).unit w * oid laws u (t, v') ((w, q.1.2), q.2) =
      if (t, v') = (q.1.2, q.2) then 1 else 0 := by
    intro t v'
    have := congrFun (congrFun h1 (t, v')) (q.1.2, q.2)
    simpa only [atUnit, Matrix.of_apply, Matrix.one_apply] using this
  simp only [h2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single q.1.2 (fun t _ ht => by simp [Prod.ext_iff, ht]) (by simp)]
  rw [Finset.sum_eq_single q.2 (fun v' _ hv => by simp [Prod.ext_iff, hv]) (by simp)]
  simp

/-- **The identity on the left of a left-linear map.** -/
theorem ocomp_oid_left {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.LeftLinear f) :
    ocomp laws (oid laws v) f = f := by
  rw [oid_eq_leftExtend, ocomp, compNode_leftExtend, Matrix.one_mul]
  exact (R.eq_leftExtend_atUnit laws hf).symm

/-- **The cut on the output commutes with composition.** -/
theorem ocut_ocomp {u v w : List (Fin R.letters)} (z : R.Reg → L.K) (g : R.OMap v w) (f : R.OMap u v) :
    ocut R z (ocomp laws g f) = ocomp laws (ocut R z g) f := by
  ext p q
  simp only [ocut, ocomp, Matrix.of_apply]
  simp only [compNode_eq_sum]
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The unit reading of a tensor product of opened maps is the Kronecker product of the unit
readings, reindexed. -/
theorem atUnit_otensor {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (f' : R.OMap u' v') :
    atUnit (R.regAlgebra laws) (otensor laws f f') =
      (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) f f').submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u')) := by
  rw [otensor, atUnit_submatrix, tensorNode, atUnit_leftExtend]

/-- **The interchange law of opened maps** (Lemma 13.25): for a right-linear first factor `f` and a second
outer factor `g'` whose value at the unit commutes with left multiplication, the tensor product of
composites is the composite of tensor products. -/
theorem otensor_ocomp {u v w u' v' w' : List (Fin R.letters)} (g : R.OMap v w) (g' : R.OMap v' w')
    (f : R.OMap u v) (f' : R.OMap u' v')
    (hf : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) v) (atUnit (R.regAlgebra laws) f))
    (hg' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim w')
        (WordIdx R.letterDim w') L.K)) * atUnit (R.regAlgebra laws) g' =
      atUnit (R.regAlgebra laws) g' * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim v') L.K))) :
    ocomp laws (otensor laws g g') (otensor laws f f') = otensor laws (ocomp laws g f) (ocomp laws g' f') := by
  simp only [ocomp, otensor]
  rw [compNode_submatrix, tensorNode, tensorNode, compNode_leftExtend_leftExtend,
    tensorConj_mul _ _ _ g g' f f' hf hg']
  rfl

/-- **Completions compose as matrices.** -/
theorem ocomp_ocomplete {u v w : List (Fin R.letters)}
    (h : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim v) L.K)
    (f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    ocomp laws (ocomplete laws h) (ocomplete laws f) = ocomplete laws (h * f) :=
  (completion_mul _ _ _ _ h f).symm

/-- **Completions tensor as Kronecker products** on the concatenated words. -/
theorem otensor_ocomplete {u v u' v' : List (Fin R.letters)}
    (f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
    (f' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K) :
    otensor laws (ocomplete laws f) (ocomplete laws f') =
      ocomplete laws ((f ⊗ₖ f').submatrix (appendEquiv R.letterDim v v') (appendEquiv R.letterDim u u')) := by
  simp only [ocomplete]
  rw [completion_submatrix _ ((wordPassage (R.refPassage laws) u).cable (wordPassage (R.refPassage laws) u'))
      ((wordPassage (R.refPassage laws) v).cable (wordPassage (R.refPassage laws) v'))
      (wordPassage (R.refPassage laws) (u ++ u')) (wordPassage (R.refPassage laws) (v ++ v'))
      (appendEquiv R.letterDim u u') (appendEquiv R.letterDim v v')
      (Expr.wordPassage_append_c _ u u') (Expr.wordPassage_append_cinv _ v v'), completion_tensor]
  rfl

/-- The opened identity is the completion of the identity. -/
theorem oid_eq_ocomplete (u : List (Fin R.letters)) : oid laws u = ocomplete laws 1 := rfl

/-- **The snake identity on opened maps**: `(I ⊗ cap)(cup ⊗ I) = I` on a letter. -/
theorem snake_opened (snake : R.Snake) (a : Fin R.letters) :
    ocomp laws (v := [a, R.dual a, a])
        (otensor laws (u := [a]) (v := [a]) (u' := [R.dual a, a]) (v' := []) (oid laws [a]) (ocap laws a))
        (otensor laws (u := []) (v := [a, R.dual a]) (u' := [a]) (v' := [a]) (ocup laws a) (oid laws [a])) =
      oid laws [a] := by
  rw [oid_eq_ocomplete, ocap, ocup, otensor_ocomplete, otensor_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
  rw [Matrix.mul_apply]
  have hsum : ∀ F : WordIdx R.letterDim [a, R.dual a, a] → L.K,
      ∑ j, F j = ∑ j₁, ∑ j₂, ∑ j₃, F (j₁, (j₂, (j₃, ()))) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j₃ _ => Fintype.sum_unique _
  refine (hsum _).trans ?_
  change ∑ j₁, ∑ j₂, ∑ j₃,
      ((1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K) (x, ()) (j₁, ()) *
        R.cap a () (j₂, (j₃, ()))) *
      (R.cup a (j₁, (j₂, ())) () *
        (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K) (j₃, ()) (x', ())) =
    (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K) (x, ()) (x', ())
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single x (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true, one_mul]
  rw [Finset.sum_congr rfl fun j₂ _ => Finset.sum_eq_single x' (fun j _ hj => by simp [hj]) (by simp)]
  simp only [ite_true, mul_one]
  rw [← snake.snake_left a x x']
  exact Finset.sum_congr rfl fun y _ => by ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
