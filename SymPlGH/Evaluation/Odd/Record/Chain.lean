module

public import SymPlGH.Evaluation.Odd.Record.Loop

/-!
# Chain maps of distributed vectors

Lemma 13.19 (the right action `r_Y` of `R` on `F(Y) = R ⊗ Y` through the passage),
Lemma 15.23 (tree states are products of bounded block densities along the
perimeter), Lemma 15.24 (bounded tensor trees on consecutive intervals).

A *slot word* over a word `w` (`SlotWord w`) lists the positions of a distributed vector: a
letter position for each letter of `w`, in order, and multiplier positions between them. A
*distributed vector* has one copy of `R` and one letter at each letter position and one copy of
`R` at each multiplier position: its coordinates are `SIdx s`. The *chain map*
`K_s(d)(τ) = (ρ_1 ⊗ y_1) · (μ · ((ρ_2 ⊗ y_2) · ( … τ)))` reads it in `F(w)`: the chain value `τ`
enters at the right end, the right action at each letter position carries it leftwards, and each
multiplier position multiplies it on the left (`chain`). A multiplier position is the value of a
coupon with empty output (a leaf vertex) inside a tree state.

* `SlotWord`, `SIdx`, `chain`, `chainCol`, `chainUnit`.
* `catMat_rightAct`: `θ ⋆ ·` intertwines the right actions.
* `chainCol_rightAct`: `K_w(d)(τ) = r_w(τ) K_w(d)(1)` (right linearity of the chain).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **Slot words** over a word: letter positions for the letters of the word, in order, and
multiplier positions. -/
inductive SlotWord {n : ℕ} : List (Fin n) → Type
  | nil : SlotWord []
  | mult {w : List (Fin n)} : SlotWord w → SlotWord w
  | letter (a : Fin n) {w : List (Fin n)} : SlotWord w → SlotWord (a :: w)

namespace SlotWord

variable {n : ℕ}

/-- Concatenation of slot words. -/
def append : ∀ {u v : List (Fin n)}, SlotWord u → SlotWord v → SlotWord (u ++ v)
  | _, _, nil, t => t
  | _, _, mult s, t => mult (append s t)
  | _, _, letter a s, t => letter a (append s t)

end SlotWord

/-- **Distributed coordinates** over a slot word: `R × Y_a` at a letter position, `R` at a
multiplier position. -/
@[reducible] def SIdx : ∀ {w : List (Fin R.letters)}, SlotWord w → Type
  | _, .nil => Unit
  | _, .mult s => R.Reg × SIdx s
  | _, .letter a s => (R.Reg × Fin (R.letterDim a)) × SIdx s

/-- The distributed coordinates are finite. -/
@[instance_reducible]
def sIdxFintype : ∀ {w : List (Fin R.letters)} (s : SlotWord w), Fintype (R.SIdx s)
  | _, .nil => inferInstanceAs (Fintype Unit)
  | _, .mult s => @instFintypeProd _ _ _ (sIdxFintype s)
  | _, .letter _ s => @instFintypeProd _ _ _ (sIdxFintype s)

/-- The distributed coordinates have decidable equality. -/
@[instance_reducible]
def sIdxDecEq : ∀ {w : List (Fin R.letters)} (s : SlotWord w), DecidableEq (R.SIdx s)
  | _, .nil => inferInstanceAs (DecidableEq Unit)
  | _, .mult s => @instDecidableEqProd _ _ _ (sIdxDecEq s)
  | _, .letter _ s => @instDecidableEqProd _ _ _ (sIdxDecEq s)

instance {w : List (Fin R.letters)} (s : SlotWord w) : Fintype (R.SIdx s) := R.sIdxFintype s

instance {w : List (Fin R.letters)} (s : SlotWord w) : DecidableEq (R.SIdx s) := R.sIdxDecEq s

variable (laws : R.Laws)

/-- **The chain map** `K_s : D(s) × R → F(w)`. -/
def chain : ∀ {w : List (Fin R.letters)} (s : SlotWord w),
    Matrix (R.Reg × WordIdx R.letterDim w) (R.SIdx s × R.Reg) L.K
  | _, .nil => Matrix.of fun p q => if p.1 = q.2 then 1 else 0
  | _, .mult s => Matrix.of fun p q => ∑ σ, R.mul p.1 (q.1.1, σ) * chain s (σ, p.2) (q.1.2, q.2)
  | _, .letter a s => Matrix.of fun p q => ∑ σ,
      passRightAct (R.regAlgebra laws) (R.refPassage laws a) (Pi.single σ 1) (p.1, p.2.1) q.1.1 *
        chain s (σ, p.2.2) (q.1.2, q.2)

/-- A column of the chain map: the vector `K_s(e_d)(e_τ)` of `F(w)`. -/
def chainCol {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) (τ : R.Reg) :
    R.Reg × WordIdx R.letterDim w → L.K :=
  fun p => R.chain laws s p (d, τ)

/-- The chain map at the unit: `K_s(e_d)(1)`. -/
def chainUnit {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) :
    R.Reg × WordIdx R.letterDim w → L.K :=
  ∑ τ, R.unit τ • R.chainCol laws s d τ

/-- The chain column of a word headed by a letter. -/
theorem chainCol_letter (a : Fin R.letters) {w : List (Fin R.letters)} (s : SlotWord w)
    (p : R.Reg × Fin (R.letterDim a)) (d : R.SIdx s) (τ : R.Reg) :
    R.chainCol laws (.letter a s) (p, d) τ =
      R.catMat (R.regAlgebra laws) (R.refPassage laws a) (Pi.single p 1) (WordIdx R.letterDim w) *ᵥ
        R.chainCol laws s d τ := by
  funext ⟨r, y, x⟩
  simp only [chainCol, chain, Matrix.of_apply]
  rw [Matrix.mulVec, dotProduct]
  simp only [catMat, Matrix.of_apply, Matrix.mulVec_single_one, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, mul_one]
  rfl

/-- The chain column of a word headed by a multiplication. -/
theorem chainCol_mult {w : List (Fin R.letters)} (s : SlotWord w) (ρ : R.Reg) (d : R.SIdx s)
    (τ : R.Reg) :
    R.chainCol laws (.mult s) (ρ, d) τ =
      (leftMulR (R.regAlgebra laws) (Pi.single ρ 1) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *ᵥ R.chainCol laws s d τ := by
  funext ⟨r, x⟩
  rw [kron_one_mulVec_apply]
  simp only [chainCol, chain, Matrix.of_apply, leftMulR_single]
  rfl

/-- The chain unit of a word headed by a letter. -/
theorem chainUnit_letter (a : Fin R.letters) {w : List (Fin R.letters)} (s : SlotWord w)
    (p : R.Reg × Fin (R.letterDim a)) (d : R.SIdx s) :
    R.chainUnit laws (.letter a s) (p, d) =
      R.catMat (R.regAlgebra laws) (R.refPassage laws a) (Pi.single p 1) (WordIdx R.letterDim w) *ᵥ
        R.chainUnit laws s d := by
  simp only [chainUnit, R.chainCol_letter laws, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- The chain unit of a word headed by a multiplication. -/
theorem chainUnit_mult {w : List (Fin R.letters)} (s : SlotWord w) (ρ : R.Reg) (d : R.SIdx s) :
    R.chainUnit laws (.mult s) (ρ, d) =
      (leftMulR (R.regAlgebra laws) (Pi.single ρ 1) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *ᵥ R.chainUnit laws s d := by
  simp only [chainUnit, R.chainCol_mult laws, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- The chain unit of the empty slot word is the unit of the regular algebra. -/
theorem chainUnit_nil (d : R.SIdx (SlotWord.nil (n := R.letters))) :
    R.chainUnit laws .nil d = fun q => R.unit q.1 := by
  funext ⟨b, _⟩
  simp only [chainUnit, chainCol, chain, Finset.sum_apply, Pi.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- The right action is twisted by the identity. -/
theorem twisted_passRightAct (P : RefPassage R.Reg W L.K) (hP : P.PassLeft (R.regAlgebra laws))
    (z : R.Reg → L.K) : R.Twisted laws 1 (passRightAct (R.regAlgebra laws) P z) := by
  intro x
  rw [laws.slotAction_one, Matrix.one_mulVec]
  exact (leftMul_comm_rightAct (R.regAlgebra laws) (R.regAlgebra_assoc laws) P hP x z).symm

/-- The slot action of `1` commutes with every passage. -/
theorem slotComm_one (laws : R.Laws) (P : RefPassage R.Reg Y L.K) : R.SlotComm P (R.slotAction 1) := by
  rw [laws.slotAction_one]
  unfold SlotComm
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **`θ ⋆ ·` intertwines the right actions**: `r_{Y W}(z)(θ ⋆ ψ) = θ ⋆ r_W(z)ψ`. -/
theorem catMat_rightAct (P : RefPassage R.Reg Y L.K) (PW : RefPassage R.Reg W L.K)
    (hPW : PW.PassLeft (R.regAlgebra laws)) (θ : R.Reg × Y → L.K) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (P.cable PW) z * R.catMat (R.regAlgebra laws) P θ W =
      R.catMat (R.regAlgebra laws) P θ W * passRightAct (R.regAlgebra laws) PW z := by
  have hθ : (R.slotAction 1 ⊗ₖ (1 : Matrix Y Y L.K)) *ᵥ θ = θ := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mulVec]
  rw [rightAct_cable_eq, Matrix.mul_assoc, R.passFirst_catMat laws, Matrix.mul_assoc,
    R.onSecond_catMid laws P θ (R.twisted_passRightAct laws PW hPW z) (R.slotComm_one laws P),
    ← Matrix.mul_assoc, R.passFirstInv_catMid laws, hθ]

/-- **Right linearity of the chain**: `K_s(d)(τ) = r_w(τ) K_s(d)(1)`. -/
theorem chainCol_rightAct : ∀ {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) (τ : R.Reg),
    R.chainCol laws s d τ =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (Pi.single τ 1) *ᵥ
        R.chainUnit laws s d
  | _, .nil, d, τ => by
    funext ⟨r, u⟩
    rw [R.chainUnit_nil laws]
    simp only [chainCol, chain, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_unique, wordPassage, R.passRightAct_trivial laws]
    simp only [rightMulR, regAlgebra, Matrix.of_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← laws.unit_mul r τ]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  | _, .mult (w := w) s, (ρ, d), τ => by
    rw [R.chainCol_mult laws, chainCol_rightAct s d τ, R.chainUnit_mult laws, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec,
      leftMul_comm_rightAct (R.regAlgebra laws) (R.regAlgebra_assoc laws) _
        (R.passLeft_wordPassage laws w)]
  | _, .letter a (w := w) s, (p, d), τ => by
    rw [R.chainCol_letter laws, chainCol_rightAct s d τ, Matrix.mulVec_mulVec,
      ← R.catMat_rightAct laws _ _ (R.passLeft_wordPassage laws w), ← Matrix.mulVec_mulVec,
      ← R.chainUnit_letter laws]
    rfl

/-- The distributed coordinates of a concatenation split into those of the two parts. -/
def sAppend : ∀ {u v : List (Fin R.letters)} (s : SlotWord u) (t : SlotWord v),
    R.SIdx (s.append t) ≃ R.SIdx s × R.SIdx t
  | _, _, .nil, t => (Equiv.punitProd (R.SIdx t)).symm
  | _, _, .mult s, t => (Equiv.prodCongr (Equiv.refl R.Reg) (sAppend s t)).trans
      (Equiv.prodAssoc _ _ _).symm
  | _, _, .letter a s, t =>
      (Equiv.prodCongr (Equiv.refl (R.Reg × Fin (R.letterDim a))) (sAppend s t)).trans
        (Equiv.prodAssoc _ _ _).symm

/-- Entries of `θ ⋆ φ`. -/
theorem catMat_mulVec_apply (A : RegAlgebra R.Reg L.K) (P : RefPassage R.Reg Y L.K)
    (θ : R.Reg × Y → L.K) (φ : R.Reg × W → L.K) (r : R.Reg) (y : Y) (w : W) :
    (R.catMat A P θ W *ᵥ φ) (r, (y, w)) =
      ∑ σ, (passRightAct A P (Pi.single σ 1) *ᵥ θ) (r, y) * φ (σ, w) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [catMat]
  · intro b _ hb; simp [catMat, Ne.symm hb]
  · simp

/-- **Associativity of `⋆`**: `(θ_a ⋆ θ') ⋆ ψ = θ_a ⋆ (θ' ⋆ ψ)`. -/
theorem catMat_assoc (a : Fin R.letters) (l : List (Fin R.letters)) (θa : R.Reg × Fin (R.letterDim a) → L.K)
    (θ' : R.Reg × WordIdx R.letterDim l → L.K) (ψ : R.Reg × W → L.K) (r : R.Reg)
    (y : Fin (R.letterDim a)) (x₁ : WordIdx R.letterDim l) (x₂ : W) :
    (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) (a :: l))
        (R.catMat (R.regAlgebra laws) (R.refPassage laws a) θa (WordIdx R.letterDim l) *ᵥ θ') W *ᵥ ψ)
        (r, ((y, x₁), x₂)) =
      (R.catMat (R.regAlgebra laws) (R.refPassage laws a) θa (WordIdx R.letterDim l × W) *ᵥ
        (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) θ' W *ᵥ ψ)) (r, (y, (x₁, x₂))) := by
  have hint : ∀ σ, passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (a :: l))
      (Pi.single σ 1) *ᵥ (R.catMat (R.regAlgebra laws) (R.refPassage laws a) θa
        (WordIdx R.letterDim l) *ᵥ θ') =
      R.catMat (R.regAlgebra laws) (R.refPassage laws a) θa (WordIdx R.letterDim l) *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) l) (Pi.single σ 1) *ᵥ θ') := by
    intro σ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ θ') (R.catMat_rightAct laws _ _ (R.passLeft_wordPassage laws l) θa _)
  rw [R.catMat_mulVec_apply, R.catMat_mulVec_apply]
  simp only [hint, R.catMat_mulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The chain of a concatenation**: `K_{s t}(d_s, d_t)(τ) = K_s(d_s)(1) ⋆ K_t(d_t)(τ)`. -/
theorem chainCol_append : ∀ {l w : List (Fin R.letters)} (s : SlotWord l) (t : SlotWord w)
    (d : R.SIdx (s.append t)) (τ : R.Reg) (r : R.Reg) (x : WordIdx R.letterDim (l ++ w)),
    R.chainCol laws (s.append t) d τ (r, x) =
      (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l)
          (R.chainUnit laws s (R.sAppend s t d).1) (WordIdx R.letterDim w) *ᵥ
        R.chainCol laws t (R.sAppend s t d).2 τ) (r, appendEquiv R.letterDim l w x)
  | _, w, .nil, t, d, τ, r, x => by
    rw [appendEquiv_nil_apply, R.catMat_mulVec_apply, R.chainUnit_nil laws]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, wordPassage,
      R.passRightAct_trivial laws]
    simp only [rightMulR, regAlgebra, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hu : ∀ σ, ∑ a, R.mul r (a, σ) * R.unit a = if r = σ then 1 else 0 := by
      intro σ
      rw [← laws.unit_mul r σ]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  | _, w, .mult (w := l) s, t, (ρ, d), τ, r, x => by
    change R.chainCol laws (.mult (s.append t)) (ρ, d) τ (r, x) = _
    rw [R.chainCol_mult laws, kron_one_mulVec_apply]
    simp only [chainCol_append s t d τ]
    change _ = (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) l)
          (R.chainUnit laws (.mult s) (ρ, (R.sAppend s t d).1)) (WordIdx R.letterDim w) *ᵥ
        R.chainCol laws t (R.sAppend s t d).2 τ) (r, appendEquiv R.letterDim l w x)
    rw [R.chainUnit_mult laws, ← R.leftMul_catMat laws _ (R.passLeft_wordPassage laws l),
      ← Matrix.mulVec_mulVec, kron_one_mulVec_apply]
  | _, w, .letter a (w := l) s, t, (p, d), τ, r, (y, x) => by
    change R.chainCol laws (.letter a (s.append t)) (p, d) τ (r, (y, x)) = _
    rw [appendEquiv_cons_apply]
    change _ = (R.catMat (R.regAlgebra laws) (wordPassage (R.refPassage laws) (a :: l))
          (R.chainUnit laws (.letter a s) (p, (R.sAppend s t d).1)) (WordIdx R.letterDim w) *ᵥ
        R.chainCol laws t (R.sAppend s t d).2 τ)
          (r, ((y, (appendEquiv R.letterDim l w x).1), (appendEquiv R.letterDim l w x).2))
    rw [R.chainUnit_letter laws, R.catMat_assoc laws, R.catMat_mulVec_apply]
    rw [R.chainCol_letter laws, R.catMat_mulVec_apply]
    simp only [chainCol_append s t d τ]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
