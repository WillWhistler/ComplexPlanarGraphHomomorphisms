module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCoupon
public import SymPlGH.Evaluation.Odd.Record.ProbeLines

/-!
# The bent probe of a node and its Gram operator

Lemma 12.7 (the port trace of a node at a column), read in the labelled frame of
Lemmas 13.25 and 13.27.

Bending the input word of an expression `G` to the right of its output by the nested genuine cups puts the input
reference of `G` on the outer region of the bent state `cupW w ; (G ⊗ 1_w)`, with nothing between them; so the Gram
operator of the bent state at a block of its reference is nonzero exactly when the column of `G` at that block is.

* `Expr.bentProbe`, `Expr.bentProbeLabels`: the bent state of an expression and its labels with the top list of the
  expression at the composite and the tensor product;
* `LiftedLetters.bentProbe_mul_ne_zero`: **at every labelling**, a nonzero column of the bent state is a nonzero
  column of the expression at the lift `leftLift w ρ`;
* `LiftedLetters.unitL_bentProbeLabels`, `bentProbe_col_iff`: at the bent labels the column of the bent state at the
  first matrix unit of a block is nonzero exactly when that of the expression is;
* `twGramAt_ne_zero_iff`: the Gram operator of a state at a column is nonzero exactly when its column is;
* `Expr.selReadsLabels`, `top_selReadsLabels`, `selReadsLabelsOn`, `top_selReadsLabelsOn`,
  `LiftedLetters.unitL_selReadsLabels`, `unitL_selReadsLabelsOn`: **the layer of readers at the slots of a selected
  word is the selection of the word** at its left lift (Lemma 14.34);
* `WordLines.selColumn_ne_zero_iff`: **a node after the layer of readers of a selected input has a nonzero column at a
  block of its reference exactly when its full row at the label `1` and the twist `1` is nonzero at a column linked to
  that block** (one line generates the lines of its pair, `image_castLineL_eq_zero`);
* `WordLines.twGramAt_bentProbe_ne_zero_iff`: hence the Gram operator of the bent probe of the node at a block of its
  reference is nonzero exactly when that full row is nonzero at a column linked to the block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## The bent state of an expression -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- **The bent state of an expression** (Lemma 12.7): the input word `wᵛ` of `G` bent to the right of its output by
the nested genuine cups of `w`, the input reference of `G` on the outer region: `cupW w ; (G ⊗ 1_w)`. -/
abbrev bentProbe (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a]) (w : List (Fin n)) {v : List (Fin n)}
    (G : Expr S (dualRev dual w) v) : Expr S [] (v ++ w) :=
  Expr.comp (Bend.cupW dual cupL w) (Expr.tensor G (Expr.id w))

/-- **The labels of the bent state** with the labels `ℓ` of the expression, the labels `ν` at the cups and the list
`1` at the identity, the composite and the tensor product carrying the top list of the expression. -/
abbrev bentProbeLabels {G' : Type} [One G'] {readers : Fin n → ℕ} (dual : Fin n → Fin n)
    (cupL : ∀ a, Expr S [] [dual a, a]) (w : List (Fin n)) {v : List (Fin n)} (G : Expr S (dualRev dual w) v)
    (ν : Labels G' readers (Bend.cupW dual cupL w)) (ℓ : Labels G' readers G) :
    Labels G' readers (bentProbe dual cupL w G) :=
  (top G ℓ, ν, (top G ℓ, ℓ, (1 : G')))

end Expr

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

variable (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a])

/-- **A nonzero column of the bent state is a nonzero column of the expression**: at every labelling of the bent state
at the right lift `ρ` and every matrix `N` of the reference, if the bent state times `N` on the reference is nonzero,
so is the expression at the lift `leftLift w ρ`, at its labels, times `N` on the reference of its input word. -/
theorem bentProbe_mul_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (w : List (Fin n)) {v : List (Fin n)}
    (G : Expr S (dualRev dual w) v) (ρ : H) (μ : Expr.Labels R.Perms readers (Expr.bentProbe dual cupL w G))
    (N : Matrix R.Reg R.Reg L.K)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.bentProbe dual cupL w G) μ *
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) ≠ 0) :
    T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) G μ.2.2.2.1 *
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w)) (WordIdx T.dim (dualRev dual w)) L.K)) ≠ 0 := by
  obtain ⟨k₀, ν, ℓt⟩ := μ
  obtain ⟨k₁, gc, gid⟩ := ℓt
  intro h0
  apply h
  rw [T.unitL_comp_ite hA ρ (Bend.cupW dual cupL w) (Expr.tensor G (Expr.id w)) k₀ ν (k₁, gc, gid)]
  split_ifs with hc
  swap
  · exact Matrix.zero_mul _
  rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW dual cupL hcupF w) (Expr.untwisted_cupW T.σ dual cupL hcupU w)
    ρ ν]
  split_ifs with hν
  swap
  · rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [T.unitL_tensor_ite hA hT ρ G (Expr.id w) k₁ gc gid]
  split_ifs with hc'
  swap
  · rw [Matrix.zero_mul, Matrix.zero_mul]
  rw [tensorConjAt_eq_val]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ (Expr.id (S := S) w) gid) =
        if 1 = gid then 1 else 0 := T.unitL_id_ite hA ρ w gid
  have hPB : leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ) = leftLift T.σ (dualRev dual w ++ w) ρ :=
    (leftLift_append T.σ (dualRev dual w) w ρ).symm
  rw [hid, hPB]
  split_ifs with hg1
  swap
  · rw [tensorConjVal_zero_right]
    simp
  rw [tensorConjVal_one_right]
  set Xc := atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
    (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ w ρ) G gc) with hXc
  have h0' : Xc * (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w)) (WordIdx T.dim (dualRev dual w)) L.K)) = 0 :=
    h0
  have hcomm : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) *
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) =
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hN : (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) =
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w)
        (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w) L.K)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w)) := by
    ext ⟨r', o⟩ ⟨r, i⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, Matrix.one_apply, (appendEquiv T.dim (dualRev dual w) w).injective.eq_iff]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hN, Matrix.submatrix_mul_equiv, extend_mul_kron, h0',
    extend_zero]
  simp

/-- **The value of the bent state at its bent labels**: the expression at the lift `leftLift w ρ` beside the identity
of `w`, after the genuine cups. -/
theorem unitL_bentProbeLabels (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (w : List (Fin n)) {v : List (Fin n)}
    (G : Expr S (dualRev dual w) v) (ρ : H) (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w))
    (hν : Expr.IsOnes _ ν) (ℓ : Expr.Labels R.Perms readers G) :
    T.unitL laws mat A readers hreaders ρ (Expr.bentProbe dual cupL w G) (Expr.bentProbeLabels dual cupL w G ν ℓ) =
      (Matrix.of fun (p : R.Reg × (WordIdx T.dim v × WordIdx T.dim w))
          (q : R.Reg × (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w)) =>
          if p.2.2 = q.2.2 then
            T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) G ℓ (p.1, p.2.1) (q.1, q.2.1) else 0).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim v w))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w)) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) := by
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  rw [T.unitL_comp_ite hA ρ (Bend.cupW dual cupL w) (Expr.tensor G (Expr.id w)) (Expr.top G ℓ) ν
    (Expr.top G ℓ, ℓ, (1 : R.Perms))]
  rw [Expr.top_of_isOnes _ ν hν, h1, mul_one,
    show Expr.top (Expr.tensor G (Expr.id w)) (Expr.top G ℓ, ℓ, (1 : R.Perms)) = Expr.top G ℓ from rfl,
    ite_eq_left rfl]
  rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW dual cupL hcupF w) (Expr.untwisted_cupW T.σ dual cupL hcupU w)
    ρ ν, ite_eq_left hν]
  rw [T.unitL_tensor_ite hA hT ρ G (Expr.id w) (Expr.top G ℓ) ℓ (1 : R.Perms)]
  rw [show Expr.top (Expr.id (S := S) w) (readers := readers) (1 : R.Perms) = 1 from rfl, h1, mul_one,
    ite_eq_left rfl, tensorConjAt_eq_val]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ (Expr.id (S := S) w)
        (1 : R.Perms)) = 1 := by
    have h := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ w
      (1 : R.Perms)
    rw [ite_eq_left rfl] at h
    exact h
  have hPB : leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ) = leftLift T.σ (dualRev dual w ++ w) ρ :=
    (leftLift_append T.σ (dualRev dual w) w ρ).symm
  rw [hid, hPB, tensorConjVal_one_right]

/-- **The column of the bent state at its bent labels** (Lemma 12.7: the glued square is positive exactly when this
column is nonzero, and the column is recovered by the snake): the column of the bent state at the first matrix unit of
a block of its reference is nonzero exactly when that of the expression is, at the lift `leftLift w ρ`. -/
theorem bentProbe_col_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (hdim : ∀ a, T.dim (dual a) = T.dim a)
    (hcupV : ∀ a (y₁ : Fin (T.dim (dual a))) (y₂ : Fin (T.dim a)),
      Expr.value T.dim mat (cupL a) (y₁, y₂, ()) () = if y₁ = Fin.cast (hdim a).symm y₂ then 1 else 0)
    (M : MoritaLines R laws) (w : List (Fin n)) {v : List (Fin n)} (G : Expr S (dualRev dual w) v) (ρ : H)
    (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w)) (hν : Expr.IsOnes _ ν)
    (ℓ : Expr.Labels R.Perms readers G) (c : Fin M.blocks) :
    T.unitL laws mat A readers hreaders ρ (Expr.bentProbe dual cupL w G) (Expr.bentProbeLabels dual cupL w G ν ℓ) *
        twColMat (T := T) M c ≠ 0 ↔
      T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) G ℓ *
        (R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim (dualRev dual w)) (WordIdx T.dim (dualRev dual w)) L.K)) ≠ 0 := by
  rw [T.twColMat_eq_kron M c]
  constructor
  · intro h
    exact T.bentProbe_mul_ne_zero dual cupL hA hT hcupF hcupU w G ρ (Expr.bentProbeLabels dual cupL w G ν ℓ) _ h
  · intro h
    rw [T.unitL_bentProbeLabels dual cupL hA hT hcupF hcupU w G ρ ν hν ℓ]
    set N := R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩)
    have hcomm : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) *
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) =
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) *
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have hN : (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) =
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w)
          (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w) L.K)).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w))
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w)) := by
      ext ⟨r', o⟩ ⟨r, i⟩
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
        Prod.map_apply, id_eq, Matrix.one_apply, (appendEquiv T.dim (dualRev dual w) w).injective.eq_iff]
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hN, Matrix.submatrix_mul_equiv, extend_mul_kron]
    exact extend_cup_ne_zero _ h _ _ _ (dualRevIdx T.dim dual hdim w) (revIdx_bijective T.dim dual hdim w).2
      (fun d x => Bend.value_cupW dual hdim mat cupL hcupV w d x)

end LiftedLetters

/-! ## The Gram operator of a state at a column -/

section Gram

open scoped ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K}

/-- **The Gram operator of a state at a column is nonzero exactly when its column is** (Lemma 12.7:
`G(λ, λ)` is positive
precisely for a nonzero row). -/
theorem twGramAt_ne_zero_iff (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {w : List (Fin n)}
    (P : Expr S [] w) (ℓ : Expr.Labels R.Perms readers P) :
    twGramAt R laws T mat A readers Θ M ρ c P ℓ ≠ 0 ↔
      twX R laws T mat A readers Θ ρ P ℓ * twColMat (T := T) M c ≠ 0 := by
  unfold twGramAt
  rw [ne_eq, Matrix.self_mul_conjTranspose_eq_zero, ne_eq, not_iff_not]
  constructor
  · intro h
    ext p q
    have h1 := congrFun (congrFun h p) q
    simp only [Matrix.map_apply, Matrix.zero_apply] at h1
    exact (map_eq_zero L.complexEmbedding).mp h1
  · intro h
    rw [h, Matrix.map_zero _ (map_zero _)]

end Gram

/-! ## The layer of readers of a selected word -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G' : Type} [One G'] {readers : Fin n → ℕ}

/-- **The labels of the layer of readers of a selected word**: the list `1` at every node and the slot of the word at
every reader. -/
def selReadsLabels : (tu : TSel readers) → Labels G' readers (SymPlGH.Record.Direct.readsOn (S := S) tu.letters)
  | [] => (1 : G')
  | ⟨a, i⟩ :: rest =>
      (show Labels G' readers (SymPlGH.Record.Direct.readsOn (S := S) (a :: TSel.letters rest)) from
        ((1 : G'), ((1 : G'), i), selReadsLabels rest))

/-- The top label of the reads labels of a selection is one. -/
theorem top_selReadsLabels : ∀ tu : TSel readers,
    top (SymPlGH.Record.Direct.readsOn (S := S) tu.letters) (selReadsLabels (G' := G') tu) = 1
  | [] => rfl
  | ⟨_, _⟩ :: _ => rfl

/-- The labels of the layer of readers of a selected word, on a word equal to its letters. -/
def selReadsLabelsOn (u : List (Fin n)) (tu : TSel readers) (h : tu.letters = u) :
    Labels G' readers (SymPlGH.Record.Direct.readsOn (S := S) u) :=
  h ▸ selReadsLabels tu

/-- The top label of the reads labels of a selection on the word `u` is one. -/
theorem top_selReadsLabelsOn (u : List (Fin n)) (tu : TSel readers) (h : tu.letters = u) :
    top (SymPlGH.Record.Direct.readsOn (S := S) u) (selReadsLabelsOn (G' := G') u tu h) = 1 := by
  subst h
  exact top_selReadsLabels tu

end Expr

namespace LiftedLetters

open SymPlGH.Record.Direct (readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The layer of readers of a selected word is the selection of the word at its left lift** (Lemma 15.23, in the
labelled frame): at every right lift the value at the unit of the readers at the slots of the selected word, with the
list `1` everywhere, is the transported readers at those slots. -/
theorem unitL_selReadsLabels (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (tu : TSel readers) (ρ : H),
      T.unitL laws mat A readers hreaders ρ (readsOn (S := S) tu.letters) (Expr.selReadsLabels tu) =
        T.selAtL laws tu.letters (leftLift T.σ tu.letters ρ) tu.pos
  | [], ρ => by
      change T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) []) (1 : R.Perms) =
        T.selAtL laws [] (leftLift T.σ [] ρ) (TSel.pos ([] : TSel readers))
      rw [T.selAtL_nil]
      exact (T.unitL_id_ite hA ρ [] (1 : R.Perms)).trans (ite_eq_left rfl)
  | ⟨a, i⟩ :: rest, ρ => by
      have IH := unitL_selReadsLabels hA hT rest ρ
      have hl : leftLift T.σ [a] (leftLift T.σ (TSel.letters rest) ρ) = leftLift T.σ (a :: (TSel.letters rest)) ρ :=
        (leftLift_append T.σ [a] (TSel.letters rest) ρ).symm
      have hl' : T.σ a * leftLift T.σ (a :: (TSel.letters rest)) ρ = leftLift T.σ (TSel.letters rest) ρ := by
        simp [leftLift, mul_assoc]
      have hp0 : TSel.pos (⟨a, i⟩ :: rest) 0 = i.val := by simp [TSel.pos]
      have hps : (fun k => TSel.pos (⟨a, i⟩ :: rest) (k + 1)) = (TSel.pos rest) := by
        funext k
        simp [TSel.pos]
      change T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) (readsOn (TSel.letters rest)))
          ((1 : R.Perms), ((1 : R.Perms), i), Expr.selReadsLabels rest) =
        T.selAtL laws (a :: TSel.letters rest) (leftLift T.σ (a :: TSel.letters rest) ρ) (TSel.pos (⟨a, i⟩ :: rest))
      rw [T.unitL_tensor_ite (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA hT ρ
          (Expr.read a) (readsOn (TSel.letters rest)) 1 ((1 : R.Perms), i) (Expr.selReadsLabels rest),
        show Expr.top (Expr.read (S := S) a) ((1 : R.Perms), i) = 1 from rfl, Expr.top_selReadsLabels,
        RecordDatum.act_one_right laws hA, one_mul, ite_eq_left rfl]
      have er : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
          (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders)
          (leftLift T.σ (TSel.letters rest) ρ) (Expr.read (S := S) a) ((1 : R.Perms), i)) =
          T.liftedReader readers hreaders (leftLift T.σ (a :: (TSel.letters rest)) ρ) a i := by
        have h := T.unitL_read_ite (S := S) (mat := mat) (laws := laws) (readers := readers) (hreaders := hreaders)
          hA (leftLift T.σ (TSel.letters rest) ρ) a ((1 : R.Perms), i)
        rw [ite_eq_left rfl, hl] at h
        exact h
      rw [T.selAtL_cons, hp0, hps, hl', hl]
      ext ⟨r, ya, x⟩ ⟨r', ya', x'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
      rw [appendEquiv_cons_apply, appendEquiv_cons_apply]
      simp only [tensorConjAt, Matrix.of_apply]
      change ∑ y₁, ∑ s, ∑ s₂, (atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ
          (T.passage laws) mat (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders)
          (leftLift T.σ (TSel.letters rest) ρ) (Expr.read (S := S) a) ((1 : R.Perms), i)) *
          (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ (a :: (TSel.letters rest)) ρ)).cinv) _ _ *
          T.unitL laws mat A readers hreaders ρ (readsOn (TSel.letters rest)) (Expr.selReadsLabels rest) _ _ *
          (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ (a :: (TSel.letters rest)) ρ)).c _ _ = _
      rw [er, IH, T.readerAtL_eq_liftedReader hreaders _ a i.val i.isLt]
      rw [Matrix.mul_apply]
      have hj : ∀ x : WordIdx T.dim (TSel.letters rest), (appendEquiv T.dim [] (TSel.letters rest) x).2 = x :=
        fun _ => rfl
      simp only [hj, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.submatrix_apply, Prod.map,
        id, Equiv.prodPUnit_symm_apply, wordPassageAt_c, wordPassageAt_cinv, wordCAt, wordCinvAt, Matrix.of_apply,
        firstOn, Fin.eta, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_mul]
      rw [RecordDatum.sum_five_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [RecordDatum.passOn_apply', Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [mul_assoc]

/-- The layer of readers of a selected word, on a word equal to its letters, is the selection at its left lift. -/
theorem unitL_selReadsLabelsOn (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (u : List (Fin n))
    (tu : TSel readers) (h : tu.letters = u) (ρ : H) :
    T.unitL laws mat A readers hreaders ρ (readsOn (S := S) u) (Expr.selReadsLabelsOn u tu h) =
      T.selAtL laws u (leftLift T.σ u ρ) tu.pos := by
  subst h
  exact T.unitL_selReadsLabels hA hT tu ρ

end LiftedLetters

/-! ## The selected column of a node -/

namespace WordLines

open SymPlGH.Record.Direct (readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- **The selected column of a node** (Section 12): the node after the layer of readers of a selected word of its
input, at the label `1` and the twist `1`, has a nonzero column at the first matrix unit of a block `b` of its input
reference exactly when its full row is nonzero at a column of the input that the selected word links to `b`. -/
theorem selColumn_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (l : H) {u v : List (Fin n)} (tu : TSel readers) (h : tu.letters = u)
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers l e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e)
    (ev : (T.outSelL readers hreaders couponOutL l e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u l) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL l e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u l) tu)) (leftLift T.σ v l), M.isLine x.1)
    (hlu : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ u l), M.isLine x.1) (b : Fin M.blocks) :
    T.unitL laws mat A readers hreaders l (Expr.comp (readsOn u) e) (Expr.top e ℓ, Expr.selReadsLabelsOn u tu h, ℓ) *
        (R.leftMul (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) ≠ 0 ↔
      ∃ c, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u l)) c = some b ∧
        W.fullRowOfL T readers hreaders mat A hsize l e ℓ 1 1 tu _ h ev c ≠ 0 := by
  have hval : T.unitL laws mat A readers hreaders l (Expr.comp (readsOn u) e)
      (Expr.top e ℓ, Expr.selReadsLabelsOn u tu h, ℓ) =
      T.unitL laws mat A readers hreaders l e ℓ * T.selAtL laws u (leftLift T.σ u l) tu.pos := by
    rw [T.unitL_comp_ite hA l (readsOn u) e (Expr.top e ℓ) (Expr.selReadsLabelsOn u tu h) ℓ, Expr.top_selReadsLabelsOn,
      RecordDatum.act_one_right laws hA, mul_one, ite_eq_left rfl, T.unitL_selReadsLabelsOn hA hT u tu h l]
  have hE : R.leftMul (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) =
      leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) := (R.leftMulR_eq laws _).symm
  have hone : ((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) = 1 := by
    rw [laws.slotAction_one, hA.one, Matrix.one_mul, Matrix.one_kronecker_one]
  have hUφ := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA l e ℓ
  have hUr : ∀ z, T.unitL laws mat A readers hreaders l e ℓ *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u l)) z =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v l)) (1 *ᵥ z) *
        T.unitL laws mat A readers hreaders l e ℓ := by
    intro z
    rw [Matrix.one_mulVec]
    exact T.unitL_rightLin hA l e ℓ z
  have hEline : ∀ (b' c' : Fin M.blocks) (j : Fin (M.size b')) (k : Fin (M.size c')),
      (leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
        (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u l) h b' c' j k =
        if hb : b = b' then (if (hb ▸ (⟨0, M.size_pos b⟩ : Fin (M.size b))) = j then
          W.castLineL T readers hreaders tu (leftLift T.σ u l) h b' c' (hb ▸ ⟨0, M.size_pos b⟩) k else 0) else 0 :=
    fun b' c' j k => W.leftMul_castLineL T readers hreaders tu _ h b' c' j k b _ _
  rw [hval, hE]
  constructor
  · intro hne
    obtain ⟨q, hq⟩ : ∃ q, (T.unitL laws mat A readers hreaders l e ℓ * T.selAtL laws u (leftLift T.σ u l) tu.pos *
        (leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ Pi.single q 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext p q
      have h1 := congrFun (hall q) p
      rwa [Matrix.mulVec_single_one] at h1
    set y := T.selAtL laws u (leftLift T.σ u l) tu.pos *ᵥ
      ((leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
        (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ Pi.single q 1) with hydef
    have hy : T.unitL laws mat A readers hreaders l e ℓ *ᵥ y ≠ 0 := by
      rw [hydef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact hq
    have hsel : T.selAtL laws u (leftLift T.σ u l) tu.pos *ᵥ y = y := by
      rw [hydef, Matrix.mulVec_mulVec, T.selAtL_idem]
    have hEy : (leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
        (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ y = y := by
      have he : leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) *
          leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) =
          leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) := by
        rw [← R.leftMulR_prod laws, M.prod_unit_same, ite_eq_left rfl]
      have hEE : (leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
          (leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
          leftMulR (R.regAlgebra laws) (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) := by
        rw [← Matrix.mul_kronecker_mul, he, Matrix.one_mul]
      rw [hydef, Matrix.mulVec_mulVec, T.selAtL_leftLinear laws u (leftLift T.σ u l) tu.pos,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (Pi.single q 1), hEE]
    have hexp := W.expand_coefOfL T readers hreaders tu (leftLift T.σ u l) hlu h y hsel
    obtain ⟨c', k, hck⟩ : ∃ (c' : Fin M.blocks) (k : Fin (M.size c')),
        T.unitL laws mat A readers hreaders l e ℓ *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u l) h b c' ⟨0, M.size_pos b⟩ k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy
      rw [← hEy, hexp, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hEline]
      split_ifs with hb hj
      · subst hb
        rw [hall c' k, smul_zero]
      · rw [Matrix.mulVec_zero, smul_zero]
      · rw [Matrix.mulVec_zero, smul_zero]
    have hU0 : T.unitL laws mat A readers hreaders l e ℓ *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u l) h b c' ⟨0, M.size_pos b⟩ ⟨0, hsize c'⟩ ≠ 0 :=
      fun h0 => hck (W.image_castLineL_eq_zero T readers hreaders hUφ hUr tu h b c' _ _ h0 _ k)
    have hbc : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u l)) c' = some b := by
      by_contra hne'
      apply hU0
      rw [W.castLineL_off T readers hreaders tu _ h b c' hne', Matrix.mulVec_zero]
    refine ⟨c', hbc, (W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR l e ℓ hc hs 1 1 tu h ev hl c').mpr
      ⟨b, ?_, ?_⟩⟩
    · rw [mul_one]
      exact hbc
    · rw [hone, Matrix.one_mulVec, mul_one]
      exact hU0
  · rintro ⟨c, hc', hrow⟩
    obtain ⟨b', hb', himg⟩ :=
      (W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR l e ℓ hc hs 1 1 tu h ev hl c).mp hrow
    rw [mul_one] at hb'
    rw [hone, Matrix.one_mulVec, mul_one] at himg
    have hbb : b' = b := Option.some.inj (hb'.symm.trans hc')
    subst hbb
    intro h0
    apply himg
    have hfix : (T.unitL laws mat A readers hreaders l e ℓ * T.selAtL laws u (leftLift T.σ u l) tu.pos *
        (leftMulR (R.regAlgebra laws) (M.unit b' ⟨0, M.size_pos b'⟩ ⟨0, M.size_pos b'⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u l) h b' c ⟨0, M.size_pos b'⟩ ⟨0, hsize c⟩ =
        T.unitL laws mat A readers hreaders l e ℓ *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u l) h b' c ⟨0, M.size_pos b'⟩ ⟨0, hsize c⟩ := by
      rw [← Matrix.mulVec_mulVec, hEline, dite_eq_left rfl, ite_eq_left rfl, ← Matrix.mulVec_mulVec,
        W.castLineL_sel T readers hreaders tu _ h]
    rw [← hfix, h0, Matrix.zero_mulVec]

/-- **The Gram operator of the bent probe of a node at a block of its reference is nonzero exactly when the full row of
the node is nonzero at a column linked to that block** (Lemma 12.7): the probe is the node after the layer of
readers of a selected word of its input, with the input bent to the right of its output. -/
theorem twGramAt_bentProbe_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (dual : Fin n → Fin n)
    (cupL : ∀ a, Expr S [] [dual a, a])
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (hdim : ∀ a, T.dim (dual a) = T.dim a)
    (hcupV : ∀ a (y₁ : Fin (T.dim (dual a))) (y₂ : Fin (T.dim a)),
      Expr.value T.dim mat (cupL a) (y₁, y₂, ()) () = if y₁ = Fin.cast (hdim a).symm y₂ then 1 else 0)
    (w : List (Fin n)) {v : List (Fin n)} (tu : TSel readers) (h : tu.letters = dualRev dual w)
    (e : Expr S (dualRev dual w) v) (ρ : H) (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w))
    (hν : Expr.IsOnes _ ν) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ w ρ) e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e)
    (ev : (T.outSelL readers hreaders couponOutL (leftLift T.σ w ρ) e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ)) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ w ρ) e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ)) tu))
        (leftLift T.σ v (leftLift T.σ w ρ)), M.isLine x.1)
    (hlu : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ)), M.isLine x.1)
    (b : Fin M.blocks) :
    twGramAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ b
        (Expr.bentProbe dual cupL w (Expr.comp (readsOn (dualRev dual w)) e))
        (Expr.bentProbeLabels dual cupL w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu h, ℓ)) ≠ 0 ↔
      ∃ c, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ))) c = some b ∧
        W.fullRowOfL T readers hreaders mat A hsize (leftLift T.σ w ρ) e ℓ 1 1 tu _ h ev c ≠ 0 := by
  rw [twGramAt_ne_zero_iff, T.twX_liftedReader,
    T.bentProbe_col_iff dual cupL hA hT hcupF hcupU hdim hcupV M w _ ρ ν hν _ b]
  exact W.selColumn_ne_zero_iff T readers hreaders hsize hA hT hR (leftLift T.σ w ρ) tu h e ℓ hc hs ev hl hlu b

end WordLines

end SymPlGH.Evaluation.Odd.Record
