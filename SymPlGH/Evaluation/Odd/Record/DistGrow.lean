module

public import SymPlGH.Evaluation.Odd.Record.DistReading

/-!
# A coupon at one position of a distributed tree

Theorem 15.20 and Lemma 13.25 (the tensor rule).

The chain of a distributed tree read on the slot word `s₁ · (m · c) · s₂`, the coupon `X : F(u) → F(V)`
applied by the tensor rule at the position `c` (`growOp`), is the chain of the tree in which the
leaf at `c` is replaced by the coupon node and every leaf before it is twisted by `α_h`, read on
`s₁ · (m · canon V) · s₂` (`chainCol_growTree`).

* `assemble_sum_left`, `assemble_sum_mid`, `assemble_sum_coupon`: `assemble` is linear in its first
  three arguments.
* `twistKer_append`.
* `growTree`, `chainCol_growTree`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

section Assemble

variable {ι : Type} [Fintype ι] (c : ι → L.K)

/-- The concatenated matrix applied to a sum. -/
theorem catMat_sum_mulVec {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K) (θ : ι → R.Reg × Y → L.K)
    (v : R.Reg × W → L.K) :
    R.catMat A P (∑ i, c i • θ i) W *ᵥ v = ∑ i, c i • (R.catMat A P (θ i) W *ᵥ v) := by
  rw [R.catMat_sum, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

/-- The concatenated matrix applied to a finite sum. -/
theorem catMat_mulVec_sum' {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K) (θ : R.Reg × Y → L.K)
    (v : ι → R.Reg × W → L.K) :
    R.catMat A P θ W *ᵥ (∑ i, c i • v i) = ∑ i, c i • (R.catMat A P θ W *ᵥ v i) := by
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

variable {l V r : List (Fin R.letters)}

/-- Assembling is additive in the left part. -/
theorem assemble_sum_left (θ : ι → R.Reg × WordIdx R.letterDim l → L.K) (μ : R.Reg × Unit → L.K)
    (φ : R.Reg × WordIdx R.letterDim V → L.K) (ψ : R.Reg × WordIdx R.letterDim r → L.K) :
    R.assemble laws (∑ i, c i • θ i) μ φ ψ = ∑ i, c i • R.assemble laws (θ i) μ φ ψ := by
  funext p
  have hI : (fun q : R.Reg × WordIdx R.letterDim (l ++ V) =>
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) (∑ i, c i • θ i)
        (WordIdx R.letterDim V) *ᵥ (fun q' => (R.catMat (R.regAlgebra laws)
          (RefPassage.trivial R.Reg L.K) μ (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2))))
          (q.1, appendEquiv R.letterDim l V q.2)) =
      ∑ i, c i • fun q : R.Reg × WordIdx R.letterDim (l ++ V) =>
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) (θ i)
        (WordIdx R.letterDim V) *ᵥ (fun q' => (R.catMat (R.regAlgebra laws)
          (RefPassage.trivial R.Reg L.K) μ (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2))))
          (q.1, appendEquiv R.letterDim l V q.2) := by
    funext q
    rw [R.catMat_sum_mulVec]
    simp [Finset.sum_apply]
  unfold assemble
  rw [hI, R.catMat_sum_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply]

/-- Assembling is additive in the middle part. -/
theorem assemble_sum_mid (θ : R.Reg × WordIdx R.letterDim l → L.K) (μ : ι → R.Reg × Unit → L.K)
    (φ : R.Reg × WordIdx R.letterDim V → L.K) (ψ : R.Reg × WordIdx R.letterDim r → L.K) :
    R.assemble laws θ (∑ i, c i • μ i) φ ψ = ∑ i, c i • R.assemble laws θ (μ i) φ ψ := by
  funext p
  have hM : (fun q' : R.Reg × WordIdx R.letterDim V => (R.catMat (R.regAlgebra laws)
      (RefPassage.trivial R.Reg L.K) (∑ i, c i • μ i) (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2))) =
      ∑ i, c i • fun q' : R.Reg × WordIdx R.letterDim V => (R.catMat (R.regAlgebra laws)
        (RefPassage.trivial R.Reg L.K) (μ i) (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2)) := by
    funext q'
    rw [R.catMat_sum_mulVec]
    simp [Finset.sum_apply]
  have hI : (fun q : R.Reg × WordIdx R.letterDim (l ++ V) =>
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) θ
        (WordIdx R.letterDim V) *ᵥ (∑ i, c i • fun q' : R.Reg × WordIdx R.letterDim V =>
          (R.catMat (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (μ i)
            (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l V q.2)) =
      ∑ i, c i • fun q : R.Reg × WordIdx R.letterDim (l ++ V) =>
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) θ
        (WordIdx R.letterDim V) *ᵥ (fun q' => (R.catMat (R.regAlgebra laws)
          (RefPassage.trivial R.Reg L.K) (μ i) (WordIdx R.letterDim V) *ᵥ φ) (q'.1, ((), q'.2))))
          (q.1, appendEquiv R.letterDim l V q.2) := by
    funext q
    rw [R.catMat_mulVec_sum']
    simp [Finset.sum_apply]
  unfold assemble
  rw [hM, hI, R.catMat_sum_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply]

/-- Assembling is additive in the coupon part. -/
theorem assemble_sum_coupon (θ : R.Reg × WordIdx R.letterDim l → L.K) (μ : R.Reg × Unit → L.K)
    (φ : ι → R.Reg × WordIdx R.letterDim V → L.K) (ψ : R.Reg × WordIdx R.letterDim r → L.K) :
    R.assemble laws θ μ (∑ i, c i • φ i) ψ = ∑ i, c i • R.assemble laws θ μ (φ i) ψ := by
  funext p
  have hM : (fun q' : R.Reg × WordIdx R.letterDim V => (R.catMat (R.regAlgebra laws)
      (RefPassage.trivial R.Reg L.K) μ (WordIdx R.letterDim V) *ᵥ (∑ i, c i • φ i)) (q'.1, ((), q'.2))) =
      ∑ i, c i • fun q' : R.Reg × WordIdx R.letterDim V => (R.catMat (R.regAlgebra laws)
        (RefPassage.trivial R.Reg L.K) μ (WordIdx R.letterDim V) *ᵥ φ i) (q'.1, ((), q'.2)) := by
    funext q'
    rw [R.catMat_mulVec_sum']
    simp [Finset.sum_apply]
  have hI : (fun q : R.Reg × WordIdx R.letterDim (l ++ V) =>
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) θ
        (WordIdx R.letterDim V) *ᵥ (∑ i, c i • fun q' : R.Reg × WordIdx R.letterDim V =>
          (R.catMat (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) μ
            (WordIdx R.letterDim V) *ᵥ φ i) (q'.1, ((), q'.2)))) (q.1, appendEquiv R.letterDim l V q.2)) =
      ∑ i, c i • fun q : R.Reg × WordIdx R.letterDim (l ++ V) =>
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) θ
        (WordIdx R.letterDim V) *ᵥ (fun q' => (R.catMat (R.regAlgebra laws)
          (RefPassage.trivial R.Reg L.K) μ (WordIdx R.letterDim V) *ᵥ φ i) (q'.1, ((), q'.2))))
          (q.1, appendEquiv R.letterDim l V q.2) := by
    funext q
    rw [R.catMat_mulVec_sum']
    simp [Finset.sum_apply]
  unfold assemble
  rw [hM, hI, R.catMat_sum_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply]

end Assemble

/-- Splitting an index of the empty slot word appended with `t` gives the unit index and the index
    itself. -/
theorem sAppend_nil_apply {v : List (Fin R.letters)} (t : SlotWord v) (d : R.SIdx (SlotWord.nil.append t)) :
    R.sAppend .nil t d = ((), d) := rfl

/-- Appending to a slot word headed by a multiplication. -/
theorem sAppend_mult_apply {u v : List (Fin R.letters)} (s : SlotWord u) (t : SlotWord v)
    (d : R.SIdx ((SlotWord.mult s).append t)) :
    R.sAppend (.mult s) t d = ((d.1, (R.sAppend s t d.2).1), (R.sAppend s t d.2).2) := rfl

/-- Appending to a slot word headed by a letter. -/
theorem sAppend_letter_apply (a : Fin R.letters) {u v : List (Fin R.letters)} (s : SlotWord u)
    (t : SlotWord v) (d : R.SIdx ((SlotWord.letter a s).append t)) :
    R.sAppend (.letter a s) t d = ((d.1, (R.sAppend s t d.2).1), (R.sAppend s t d.2).2) := rfl

/-- The twist kernel of an appended slot word. -/
theorem twistKer_append (h : R.Perms) : ∀ {u v : List (Fin R.letters)} (s : SlotWord u) (t : SlotWord v)
    (d' d : R.SIdx (s.append t)),
    R.twistKer h (s.append t) d' d =
      R.twistKer h s (R.sAppend s t d').1 (R.sAppend s t d).1 *
        R.twistKer h t (R.sAppend s t d').2 (R.sAppend s t d).2
  | _, _, .nil, t, d', d => by
    rw [R.sAppend_nil_apply, R.sAppend_nil_apply]
    change _ = 1 * _
    rw [one_mul]
    rfl
  | _, _, .mult s, t, d', d => by
    change R.slotAction h d'.1 d.1 * R.twistKer h (s.append t) d'.2 d.2 = _
    rw [twistKer_append h s t d'.2 d.2, R.sAppend_mult_apply, R.sAppend_mult_apply]
    change _ = R.slotAction h d'.1 d.1 * R.twistKer h s _ _ * _
    ring
  | _, _, .letter a s, t, d', d => by
    change R.slotAction h d'.1.1 d.1.1 * (if d'.1.2 = d.1.2 then 1 else 0) *
      R.twistKer h (s.append t) d'.2 d.2 = _
    rw [twistKer_append h s t d'.2 d.2, R.sAppend_letter_apply, R.sAppend_letter_apply]
    change _ = R.slotAction h d'.1.1 d.1.1 * (if d'.1.2 = d.1.2 then 1 else 0) *
      R.twistKer h s _ _ * _
    ring

section Grow

variable {l u V r : List (Fin R.letters)} (s₁ : SlotWord l) (m : SlotWord []) (c : SlotWord u)
  (s₂ : SlotWord r) (h : R.Perms)
  (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K)

/-- The four parts of a distributed index of `s₁ · (m · c) · s₂`. -/
def growParts {w : List (Fin R.letters)} (c : SlotWord w)
    (d : R.SIdx ((s₁.append (m.append c)).append s₂)) : R.SIdx s₁ × R.SIdx m × R.SIdx c × R.SIdx s₂ :=
  ((R.sAppend s₁ (m.append c) (R.sAppend (s₁.append (m.append c)) s₂ d).1).1,
    (R.sAppend m c (R.sAppend s₁ (m.append c) (R.sAppend (s₁.append (m.append c)) s₂ d).1).2).1,
    (R.sAppend m c (R.sAppend s₁ (m.append c) (R.sAppend (s₁.append (m.append c)) s₂ d).1).2).2,
    (R.sAppend (s₁.append (m.append c)) s₂ d).2)

/-- The distributed index of `s₁ · (m · c) · s₂` with the given parts. -/
def growJoin {w : List (Fin R.letters)} (c : SlotWord w)
    (x : R.SIdx s₁ × R.SIdx m × R.SIdx c × R.SIdx s₂) : R.SIdx ((s₁.append (m.append c)).append s₂) :=
  (R.sAppend (s₁.append (m.append c)) s₂).symm
    ((R.sAppend s₁ (m.append c)).symm (x.1, (R.sAppend m c).symm (x.2.1, x.2.2.1)), x.2.2.2)

/-- Splitting a joined growth index gives back its parts. -/
theorem growParts_join {w : List (Fin R.letters)} (c : SlotWord w)
    (x : R.SIdx s₁ × R.SIdx m × R.SIdx c × R.SIdx s₂) :
    R.growParts s₁ m s₂ c (R.growJoin s₁ m s₂ c x) = x := by
  simp [growParts, growJoin]

/-- Joining the parts of a growth index gives back the index. -/
theorem growJoin_parts {w : List (Fin R.letters)} (c : SlotWord w)
    (d : R.SIdx ((s₁.append (m.append c)).append s₂)) :
    R.growJoin s₁ m s₂ c (R.growParts s₁ m s₂ c d) = d := by
  simp [growJoin, growParts]

/-- A sum over the joined growth indices. -/
theorem sum_growJoin {M : Type} [AddCommMonoid M] {w : List (Fin R.letters)} (c : SlotWord w)
    (f : R.SIdx ((s₁.append (m.append c)).append s₂) → M) :
    ∑ d, f d = ∑ d₁, ∑ dm, ∑ dc, ∑ d₂, f (R.growJoin s₁ m s₂ c (d₁, dm, dc, d₂)) := by
  rw [R.sum_sAppend]
  simp only [R.sum_sAppend s₁, R.sum_sAppend m]
  rfl

/-- The chain column at a joined growth index. -/
theorem chainCol_growJoin {w : List (Fin R.letters)} (c : SlotWord w)
    (x : R.SIdx s₁ × R.SIdx m × R.SIdx c × R.SIdx s₂) (τ : R.Reg) :
    R.chainCol laws ((s₁.append (m.append c)).append s₂) (R.growJoin s₁ m s₂ c x) τ =
      R.assemble laws (R.chainUnit laws s₁ x.1) (R.chainUnit laws m x.2.1) (R.chainUnit laws c x.2.2.1)
        (R.chainCol laws s₂ x.2.2.2 τ) := by
  rw [R.chainCol_assemble laws]
  simp [growJoin]

/-- **The kernel of a coupon at one position**: the twist of the positions before it, the coupon's
column written on `canon V`, and the identity after it. -/
def growKer (d' : R.SIdx ((s₁.append (m.append (canon V))).append s₂))
    (d : R.SIdx ((s₁.append (m.append c)).append s₂)) : L.K :=
  R.twistKer h s₁ (R.growParts s₁ m s₂ (canon V) d').1 (R.growParts s₁ m s₂ c d).1 *
    R.twistKer h m (R.growParts s₁ m s₂ (canon V) d').2.1 (R.growParts s₁ m s₂ c d).2.1 *
    R.canonVec (X *ᵥ R.chainUnit laws c (R.growParts s₁ m s₂ c d).2.2.1)
      (R.growParts s₁ m s₂ (canon V) d').2.2.1 *
    (if (R.growParts s₁ m s₂ (canon V) d').2.2.2 = (R.growParts s₁ m s₂ c d).2.2.2 then 1 else 0)

/-- **The coupon on chains**: the kernel carries the chain of `s₁ · (m · c) · s₂` to the chain of
`s₁ · (m · canon V) · s₂` as `growOp` does. -/
theorem sum_growKer_chainCol (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X)
    (x : R.SIdx s₁ × R.SIdx m × R.SIdx c × R.SIdx s₂) (τ : R.Reg) :
    ∑ d', R.growKer laws s₁ m c s₂ h X d' (R.growJoin s₁ m s₂ c x) •
        R.chainCol laws ((s₁.append (m.append (canon V))).append s₂) d' τ =
      R.growOp laws l r X *ᵥ R.chainCol laws ((s₁.append (m.append c)).append s₂)
        (R.growJoin s₁ m s₂ c x) τ := by
  rw [R.chainCol_growJoin laws, R.growOp_assemble laws hX hXr, R.sum_growJoin s₁ m s₂ (canon V)]
  simp only [growKer, R.growParts_join, R.chainCol_growJoin laws]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have h1 := R.alpha_chainUnit laws h s₁ x.1
  have h2 := R.alpha_chainUnit laws h m x.2.1
  have h3 := (R.sum_canonVec laws (X *ᵥ R.chainUnit laws c x.2.2.1)).symm
  conv_rhs => rw [h1, h2, h3]
  rw [R.assemble_sum_left]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [R.assemble_sum_mid, Finset.smul_sum]
  refine Finset.sum_congr rfl fun dm _ => ?_
  rw [R.assemble_sum_coupon, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun dV _ => ?_
  simp only [smul_smul, mul_assoc]

/-- The encoding at a joined growth index. -/
theorem encS_growJoin {w : List (Fin R.letters)} (c : SlotWord w)
    (x : R.SIdx s₁ × R.SIdx m × R.SIdx c × R.SIdx s₂) :
    R.encS ((s₁.append (m.append c)).append s₂) (R.growJoin s₁ m s₂ c x) =
      R.encS s₁ x.1 ++ (R.encS m x.2.1 ++ (R.encS c x.2.2.1 ++ R.encS s₂ x.2.2.2)) := by
  simp [growJoin, R.encS_append]

/-- **The tree of a coupon at one position**: the leaf at the position is replaced by the coupon
node, and every leaf before it is twisted by `α_h`. -/
def growTree (ν : DNode R) (T : DTree (DNode R)) : DTree (DNode R) :=
  R.twistFrom laws h 0 (R.slotTypes (s₁.append m))
    (DTree.subst (R.slotTypes (s₁.append m)).length (DTree.star (R.distAlphabet laws) ν) T)

/-- **The coupon on trees**: the value of `growTree` is the kernel applied to the value of the
tree. -/
theorem sem_growTree (ν : DNode R) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some)
    (hcoef : ∀ (dc : R.SIdx c) (dV : R.SIdx (canon V)),
      R.dCoeff laws ν ((R.encS c dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws c dc) dV)
    (hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim o), f q = ∑ dc : R.SIdx c, f ((R.encS c dc).headD 0))
    (hsingle : ∀ dc : R.SIdx c, R.encS c dc = [(R.encS c dc).headD 0])
    (T : DTree (DNode R)) (hT : DTree.WF (R.distAlphabet laws) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hdims : DTree.leafDims (R.distAlphabet laws) 1 T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map R.posDim)
    (x' : R.SIdx s₁ × R.SIdx m × R.SIdx (canon V) × R.SIdx s₂) :
    DTree.sem (R.distAlphabet laws) (R.growTree laws s₁ m h ν T) 0
        (R.encS ((s₁.append (m.append (canon V))).append s₂) (R.growJoin s₁ m s₂ (canon V) x')) =
      ∑ d, R.growKer laws s₁ m c s₂ h X (R.growJoin s₁ m s₂ (canon V) x') d *
        DTree.sem (R.distAlphabet laws) T 0 (R.encS ((s₁.append (m.append c)).append s₂) d) := by
  set A := R.distAlphabet laws
  have hts : R.slotTypes ((s₁.append (m.append c)).append s₂) =
      R.slotTypes (s₁.append m) ++ o :: R.slotTypes s₂ := by
    simp [R.slotTypes_append, hc]
  have hlenT : T.leaves = (R.slotTypes (s₁.append m)).length + 1 + (R.slotTypes s₂).length := by
    rw [hlv, hts]; simp; omega
  have hp0 : (R.slotTypes (s₁.append m)).length < T.leaves := by omega
  have hdimsT : DTree.leafDims A 1 T = (R.slotTypes (s₁.append m)).map R.posDim ++ R.posDim o ::
      (R.slotTypes s₂).map R.posDim := by
    rw [hdims, hts]; simp
  have hd0 : (DTree.leafDims A 1 T).getD (R.slotTypes (s₁.append m)).length 0 = R.posDim o := by
    rw [hdimsT, List.getD_append_right _ _ _ _ (by simp)]
    simp
  -- the tree with the coupon node
  set T₁ := DTree.subst (R.slotTypes (s₁.append m)).length (DTree.star A ν) T with hT₁def
  have hT₁ : DTree.WF A T₁ := DTree.wf_subst A _ (R.wf_star laws ν) T hT
  have hlen₁ : ([] : List ℕ).length + (R.slotTypes (s₁.append m)).length ≤ T₁.leaves := by
    rw [hT₁def, DTree.leaves_subst _ _ T hp0, DTree.leaves_star]
    simp
    omega
  have hd₁ : ∀ j (hj : j < (R.slotTypes (s₁.append m)).length),
      (DTree.leafDims A 1 T₁).getD (([] : List ℕ).length + j) 0 = R.posDim (R.slotTypes (s₁.append m))[j] := by
    intro j hj
    rw [hT₁def, DTree.leafDims_subst A _ _ 1 T hT hp0, hdimsT]
    simp only [List.length_nil, Nat.zero_add]
    rw [List.append_assoc, List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  -- the left side through the twist
  rw [R.encS_growJoin]
  have e0 : R.encS s₁ x'.1 ++ (R.encS m x'.2.1 ++ (R.encS (canon V) x'.2.2.1 ++ R.encS s₂ x'.2.2.2)) =
      [] ++ R.encS (s₁.append m) ((R.sAppend s₁ m).symm (x'.1, x'.2.1)) ++
        (R.encS (canon V) x'.2.2.1 ++ R.encS s₂ x'.2.2.2) := by
    rw [R.encS_append, Equiv.apply_symm_apply]
    simp
  rw [e0]
  change DTree.sem A (R.twistFrom laws h ([] : List ℕ).length (R.slotTypes (s₁.append m)) T₁) 0 _ = _
  rw [R.sem_twistFrom laws h (s₁.append m) T₁ [] _ hT₁ hlen₁ hd₁, R.sum_sAppend s₁ m]
  simp only [R.twistKer_append, Equiv.apply_symm_apply, R.encS_append, List.nil_append]
  -- the coupon node
  have hcoupon : ∀ (d₁ : R.SIdx s₁) (dm : R.SIdx m),
      DTree.sem (R.distAlphabet laws) T₁ 0 (R.encS s₁ d₁ ++ R.encS m dm ++
        (R.encS (canon V) x'.2.2.1 ++ R.encS s₂ x'.2.2.2)) =
      ∑ dc : R.SIdx c, R.canonVec (X *ᵥ R.chainUnit laws c dc) x'.2.2.1 *
        DTree.sem (R.distAlphabet laws) T 0
          (R.encS s₁ d₁ ++ (R.encS m dm ++ (R.encS c dc ++ R.encS s₂ x'.2.2.2))) := by
    intro d₁ dm
    have hl : (R.encS s₁ d₁ ++ R.encS m dm).length = (R.slotTypes (s₁.append m)).length := by
      simp [R.length_encS, R.slotTypes_append]
    have key := R.sem_subst_star laws ν (canon V) hν T hT (R.encS s₁ d₁ ++ R.encS m dm)
      (R.encS s₂ x'.2.2.2) (by rw [hl]; exact hp0) o (by rw [hl]; exact hd0) x'.2.2.1
    rw [hl] at key
    rw [← List.append_assoc, key, hsum]
    refine Finset.sum_congr rfl fun dc _ => ?_
    rw [hcoef]
    congr 2
    conv_rhs => rw [hsingle dc]
    simp
  simp only [hcoupon]
  -- the right side
  rw [R.sum_growJoin s₁ m s₂ c]
  simp only [growKer, R.growParts_join]
  simp only [growJoin, Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun dm _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun dc _ => ?_
  rw [List.append_assoc, List.append_assoc]
  ring

/-- **A coupon at one position, on trees and chains** (Theorem 15.20 for one bounded vertex): the
chain of `growTree` read on `s₁ · (m · canon V) · s₂` is `growOp` applied to the chain of the tree
read on `s₁ · (m · c) · s₂`. -/
theorem chainCol_growTree (ν : DNode R) {o : Option (Fin R.letters)} (hc : R.slotTypes c = [o])
    (hν : R.dOutputs ν = (R.slotTypes (canon V)).map some)
    (hX : R.Twisted laws h X)
    (hXr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) V) X)
    (hcoef : ∀ (dc : R.SIdx c) (dV : R.SIdx (canon V)),
      R.dCoeff laws ν ((R.encS c dc).headD 0) (R.encS (canon V) dV) =
        R.canonVec (X *ᵥ R.chainUnit laws c dc) dV)
    (hsum : ∀ f : ℕ → L.K, ∑ q ∈ Finset.range (R.posDim o), f q = ∑ dc : R.SIdx c, f ((R.encS c dc).headD 0))
    (hsingle : ∀ dc : R.SIdx c, R.encS c dc = [(R.encS c dc).headD 0])
    (T : DTree (DNode R)) (hT : DTree.WF (R.distAlphabet laws) T)
    (hlv : T.leaves = (R.slotTypes ((s₁.append (m.append c)).append s₂)).length)
    (hdims : DTree.leafDims (R.distAlphabet laws) 1 T =
      (R.slotTypes ((s₁.append (m.append c)).append s₂)).map R.posDim) (τ : R.Reg) :
    ∑ d', DTree.sem (R.distAlphabet laws) (R.growTree laws s₁ m h ν T) 0
        (R.encS ((s₁.append (m.append (canon V))).append s₂) d') •
        R.chainCol laws ((s₁.append (m.append (canon V))).append s₂) d' τ =
      R.growOp laws l r X *ᵥ ∑ d, DTree.sem (R.distAlphabet laws) T 0
        (R.encS ((s₁.append (m.append c)).append s₂) d) •
        R.chainCol laws ((s₁.append (m.append c)).append s₂) d τ := by
  have hL : ∀ d', DTree.sem (R.distAlphabet laws) (R.growTree laws s₁ m h ν T) 0
      (R.encS ((s₁.append (m.append (canon V))).append s₂) d') =
      ∑ d, R.growKer laws s₁ m c s₂ h X d' d *
        DTree.sem (R.distAlphabet laws) T 0 (R.encS ((s₁.append (m.append c)).append s₂) d) := by
    intro d'
    rw [← R.growJoin_parts s₁ m s₂ (canon V) d']
    exact R.sem_growTree laws s₁ m c s₂ h X ν hc hν hcoef hsum hsingle T hT hlv hdims _
  have hR : ∀ d, R.growOp laws l r X *ᵥ R.chainCol laws ((s₁.append (m.append c)).append s₂) d τ =
      ∑ d', R.growKer laws s₁ m c s₂ h X d' d •
        R.chainCol laws ((s₁.append (m.append (canon V))).append s₂) d' τ := by
    intro d
    rw [← R.growJoin_parts s₁ m s₂ c d]
    exact (R.sum_growKer_chainCol laws s₁ m c s₂ h X hX hXr _ τ).symm
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hR, hL, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

end Grow

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
