module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightIntertwine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right action of a pair through the regrouped new codes (Section 15)

Section 15 (for a physical T the underlying K'-object of F_A(T) is A (x)_{K'} F_{K'}(T), by
the left-free contraction, the right K'-action being the inverse passage of K'; in these coordinates the
passage is the K'-passage, by the product squares and unit flips before the restriction), Lemma 15.17,
Lemma 13.19 (crossings extend to words by cabling; interchanging disjoint crossings, the braid relations
and inverse cancellations give the permutation laws).

For maps `rel t` from the points of a pair to the new codes satisfying `RelRight` (at the codes of a predicate `B`,
`RelRightOn`) and `RelCrossBack`:

* `FrameChain.pairsAct`: the right action of a point of a pair of the frame of `n` pairs through the inverse passage
  of the pairs through a carrier (`pairsAct_eq_conj`: the right multiplication conjugated by the passage);
* `FrameChain.pairsAct_tensor_succ`, `FrameChain.pairsAct_tensor_zero`, `FrameChain.pairsAct_succ_head`,
  `FrameChain.pairsAct_zero_head`: through a tensor of carriers, and passed through the head of the regrouping (the
  later pairs passing back through the cell word of the first code); at a later pair the action is that of the later
  pairs beside the first opened code, at the first pair it is the operator `FrameChain.regZ` (the right
  multiplication of the first pair by the point passed back through its cell word, beside the pair strand passing
  back through the regrouped later codes), by the half-braid of the regrouping for the pair as a strand
  (`halfBraid_regroup_pair`, from `halfBraid_slotPairs_strand`);
* `FrameChain.regroup_natural_pair`: the regrouping is natural for the pair passing back;
* `FrameChain.relCrossBack_intertwine`, `FrameChain.listSrc_intertwine`: the image of the pair passing back through
  the later new codes is intertwined with the pair passing back through their opened codes (`RelCrossBack`);
* `FrameChain.placeRight`, `FrameChain.placeRight_succ`, `FrameChain.placeRight_zero`: the right multiplication of the
  word of new letters at a place by the image of a point, letter by letter;
  `FrameChain.relRight_letter` (`RelRight`) and `FrameChain.regZ_carried`: the base case;
* `FrameChain.pair_new_r`: by induction over the new letters, the right action of a point of a pair is carried by the
  regrouping to the right multiplication of the word of new letters at the place of the pair by the image of the
  point.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section PairsAct

variable (F : CodeFamily Bool) {W : Type} [Fintype W] [DecidableEq W]

/-- **The right action of a point of a pair of the frame of `n` pairs through the inverse passage of the pairs
through a carrier**: the right multiplications by the points of the pair, beside the adjoint blocks of the pair
passing the carrier. -/
def pairsAct (P : F.Carrier W) (n : ℕ) (j : Fin n) (q : F.X false × F.X true) :
    Matrix ((Fin n → F.X false × F.X true) × W) ((Fin n → F.X false × F.X true) × W) ℂ :=
  ∑ q', pairsRight F n j q' ⊗ₖ (passageBlock (slotPairPass P) q q')ᴴ

/-- Entrywise formula for the action of the `j`-th pair through the passage. -/
theorem pairsAct_apply (P : F.Carrier W) (n : ℕ) (j : Fin n) (q : F.X false × F.X true)
    (f f' : Fin n → F.X false × F.X true) (w w' : W) :
    pairsAct F P n j q (f, w) (f', w') = ∑ q', pairsRight F n j q' f f' * star (passageBlock (slotPairPass P) q q'
        w' w) := by
  simp only [pairsAct, Matrix.sum_apply, kroneckerMap_apply, Matrix.conjTranspose_apply]

/-- `pairsAct` is the right multiplication of the pairs conjugated by their passage through the carrier. -/
theorem pairsAct_eq_conj (P : F.Carrier W) (n : ℕ) (j : Fin n) (q : F.X false × F.X true) :
    pairsAct F P n j q = (slotPairsPass P n)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ pairsRight F n j q) * slotPairsPass P n := by
  ext ⟨f, w⟩ ⟨f', w'⟩
  rw [pairsAct_apply, pairsRight_conj_apply]

/-- The right action through the passage, followed by the inverse passage of the pairs. -/
theorem pairsAct_mul_adj (P : F.Carrier W) (n : ℕ) (j : Fin n) (q : F.X false × F.X true) :
    pairsAct F P n j q * (slotPairsPass P n)ᴴ = (slotPairsPass P n)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ pairsRight F n j q) := by
  rw [pairsAct_eq_conj, Matrix.mul_assoc, (slotPairsPass_unitary P n).2, Matrix.mul_one]

/-- Entrywise formula for the action of the `j`-th pair followed by the adjoint passage through the slot pairs. -/
theorem pairsAct_mul_adj_apply (P : F.Carrier W) (n : ℕ) (j : Fin n) (q : F.X false × F.X true)
    (f g : Fin n → F.X false × F.X true) (w₀ w₀' : W) :
    ∑ f'', ∑ w₁, pairsAct F P n j q (f, w₀) (f'', w₁) * star (slotPairsPass P n (w₀', g) (f'', w₁)) =
      ∑ g₁, star (slotPairsPass P n (w₀', g₁) (f, w₀)) * pairsRight F n j q g₁ g := by
  have h := congrFun (congrFun (pairsAct_mul_adj F P n j q) (f, w₀)) (w₀', g)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h
  rw [h, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- A sum over tuples with a fixed head value is a sum over the tails. -/
theorem sum_cons_ite {X : Type} [Fintype X] [DecidableEq X] (n : ℕ) (c : X) (G : (Fin n → X) → ℂ) :
    ∑ f' : Fin (n + 1) → X, (if f' 0 = c then 1 else 0) * G (Fin.tail f') = ∑ f'', G f'' := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The right action of a point of a later pair through a tensor of carriers**, on the points: the first pair is
unchanged, the point passes back through the second carrier, then acts on the later pairs through the first. -/
theorem pairsAct_tensor_succ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (Pu : F.Carrier U)
    (Pv : F.Carrier V) (n : ℕ) (j : Fin n) (q : F.X false × F.X true) (f f' : Fin (n + 1) → F.X false × F.X true)
    (a a' : U) (b b' : V) :
    pairsAct F (Pu.tensor Pv) (n + 1) j.succ q (f, (a, b)) (f', (a', b')) =
      (if f' 0 = f 0 then 1 else 0) * ∑ q₁, star (passageBlock (slotPairPass Pv) q q₁ b' b) *
        pairsAct F Pu n j q₁ (Fin.tail f, a) (Fin.tail f', a') := by
  rw [pairsAct_apply]
  simp only [pairsRight_succ, slotPairPass_tensor_block, pairsAct_apply, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

/-- **The right action of a point of the first pair through a tensor of carriers**, on the points: the point passes
back through the second carrier, then the first, then back through the later pairs, and multiplies the first pair
from the right. -/
theorem pairsAct_tensor_zero {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (Pu : F.Carrier U)
    (Pv : F.Carrier V) (n : ℕ) (q : F.X false × F.X true) (f f' : Fin (n + 1) → F.X false × F.X true)
    (a a' : U) (b b' : V) :
    pairsAct F (Pu.tensor Pv) (n + 1) 0 q (f, (a, b)) (f', (a', b')) =
      ∑ q₁, star (passageBlock (slotPairPass Pv) q q₁ b' b) * ∑ p', pairRightMul F p' (f 0) (f' 0) *
        ∑ q', slotPairsPass (pairCarrier F) n (p', Fin.tail f) (Fin.tail f', q') *
          star (passageBlock (slotPairPass Pu) q₁ q' a' a) := by
  rw [pairsAct_apply]
  simp only [pairsRight_zero, slotPairPass_tensor_block, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Reordering a fivefold finite sum. -/
theorem sum_perm5 {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (g : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g a b c d e = ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, g a b c d e :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, g a b c d e = ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, g a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d, g a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ d, g a b c d e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, g a b c d e := Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ d, ∑ c, g a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ d, ∑ b, ∑ c, g a b c d e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, g a b c d e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A rearrangement of finite sums for the head pair, left side. -/
theorem sum_shape_k0L {X Wp : Type} [Fintype X] [DecidableEq X] [Fintype Wp] (n : ℕ) (p : X) (c : X → ℂ)
    (R : X → X → ℂ) (S : X → (Fin n → X) → X → ℂ) (T : X → X → Wp → ℂ) (U : (Fin n → X) → Wp → ℂ) :
    ∑ f' : Fin (n + 1) → X, ∑ w, (if f' 0 = p then 1 else 0) *
        ((∑ q₁, c q₁ * ∑ p', R p' (f' 0) * ∑ q', S p' (Fin.tail f') q' * T q₁ q' w) * U (Fin.tail f') w) =
      ∑ q₁, c q₁ * ∑ p', R p' p * ∑ j : (Fin n → X) × Wp, ∑ q', U j.1 j.2 * (S p' j.1 q' * T q₁ q' j.2) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  refine (Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f'' _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

/-- A rearrangement of finite sums for the head pair, right side. -/
theorem sum_shape_k0R {X Wp G : Type} [Fintype X] [Fintype Wp] [Fintype G] (c : X → ℂ) (R : X → ℂ)
    (V : Wp → G → ℂ) (B : X → X → Wp → ℂ) (S : X → G → X → ℂ) :
    ∑ w, ∑ g₁, V w g₁ * ∑ z, ∑ z', R z' * B z z' w * ∑ m, S z g₁ m * c m =
      ∑ m, c m * ∑ z', R z' * ∑ i : Wp × G, ∑ z, V i.1 i.2 * (B z z' i.1 * S z i.2 m) := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine (sum_perm5 (fun w g₁ z z' m => V w g₁ * (R z' * B z z' w * (S z g₁ m * c m)))).trans ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- A rearrangement of finite sums collapsing the head of a tuple against two indicators. -/
theorem sum_shape_head {X Q Wp : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Wp] (n : ℕ) (p c : X)
    (Bv : Q → ℂ) (A : Q → (Fin n → X) → Wp → ℂ) (B : (Fin n → X) → Wp → ℂ) :
    ∑ f' : Fin (n + 1) → X, ∑ w, (if f' 0 = p then 1 else 0) * ((if f' 0 = c then 1 else 0) *
        ∑ q, Bv q * (A q (Fin.tail f') w * B (Fin.tail f') w)) =
      (if c = p then 1 else 0) * ∑ q, Bv q * ∑ f'', ∑ w, A q f'' w * B f'' w := by
  have e1 : ∀ f' : Fin (n + 1) → X, ∑ w, (if f' 0 = p then (1 : ℂ) else 0) * ((if f' 0 = c then 1 else 0) *
      ∑ q, Bv q * (A q (Fin.tail f') w * B (Fin.tail f') w)) =
      (if f' 0 = c then 1 else 0) * ((if c = p then 1 else 0) *
        ∑ w, ∑ q, Bv q * (A q (Fin.tail f') w * B (Fin.tail f') w)) := by
    intro f'
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    by_cases h : f' 0 = c
    · rw [h]
      simp
    · simp [h]
  rw [Finset.sum_congr rfl fun f' _ => e1 f', sum_cons_ite n c
    (fun f'' => (if c = p then (1 : ℂ) else 0) * ∑ w, ∑ q, Bv q * (A q f'' w * B f'' w)), ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_comm).trans ((Finset.sum_congr rfl fun f _ => Finset.sum_comm).trans Finset.sum_comm)

end PairsAct

section PairStrand

variable {F : CodeFamily Bool} {W : Type} [Fintype W] [DecidableEq W]

/-- **The pair passing back through a cell word, as a strand**: the slot of sort `false`, then that of sort `true`. -/
theorem pairStrand_eq (Pc : F.Carrier W) :
    successiveCarrierPassage (Pc.pass false)ᴴ (Pc.pass true)ᴴ = (slotPairPass Pc)ᴴ := by
  rw [successiveCarrierPassage, conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- A slot passing a carrier, with the pair passing back through both. -/
theorem halfBraid_pairStrand (Pc : F.Carrier W) (b : Bool) :
    ProbeHalfBraid (Pc.pass b) ((pairCarrier F).pass b) (slotPairPass Pc)ᴴ := by
  rw [← pairStrand_eq]
  exact (halfBraid_slot Pc false b).successiveCarrier (halfBraid_slot Pc true b)

/-- **The pairs passing back through a cell word, with the pair passing back through both** (the regrouping). -/
theorem halfBraid_regroup_pair (Pc : F.Carrier W) (n : ℕ) :
    ProbeHalfBraid (slotPairsPass Pc n)ᴴ (slotPairPass Pc)ᴴ (slotPairsPass (pairCarrier F) n) :=
  (halfBraid_slotPairs_strand Pc (pairCarrier F) _ (halfBraid_pairStrand Pc) n).reversed
    (slotPairsPass_unitary Pc n).1 (slotPairsPass_unitary Pc n).2

/-- The half-braid of the regrouping for the pair, on the points. -/
theorem halfBraid_regroup_pair_apply (Pc : F.Carrier W) (n : ℕ) (w₂ w₀ : W) (g f : Fin n → F.X false × F.X true)
    (y y' : F.X false × F.X true) :
    ∑ i : W × (Fin n → F.X false × F.X true), ∑ z, star (slotPairsPass Pc n i (f, w₀)) *
        (star (slotPairPass Pc (w₂, z) (y, i.1)) * slotPairsPass (pairCarrier F) n (z, i.2) (g, y')) =
      ∑ j : (Fin n → F.X false × F.X true) × W, ∑ m, star (slotPairsPass Pc n (w₂, g) j) *
        (slotPairsPass (pairCarrier F) n (y, f) (j.1, m) * star (slotPairPass Pc (j.2, y') (m, w₀))) := by
  have h := congrFun (congrFun (halfBraid_regroup_pair Pc n w₂ w₀ g f) y) y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Matrix.conjTranspose_apply, Finset.mul_sum] at h
  exact h

end PairStrand

section PairStrandNatural

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a)) {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The codes passing the pair as a carrier pass its two slots. -/
theorem pairCarrier_pass (b : Bool) : (pairCarrier F).pass b = codePassPair F b := by
  show successiveCarrierPassage (F.cross b false) (F.cross b true) =
    (successiveCablePassage (F.cross false b) (F.cross true b))ᴴ
  rw [successiveCarrierPassage, ← F.opposite b false, ← F.opposite b true]

/-- **The pair passing the pair as a carrier** is a pair passing a pair. -/
theorem slotPairPass_pairCarrier : slotPairPass (pairCarrier F) = pairPassPair F := by
  rw [slotPairPass, pairCarrier_pass, pairCarrier_pass]
  rfl

/-- The pair passing back through the empty cell word passes freely. -/
theorem pairStrand_empty (a b : Fine.wordTy Yl (Word.empty : Word L)) :
    passageBlock (slotPairPass (Fine.wordCar Pcar (Word.empty : Word L)))ᴴ a b = 1 := by
  rw [← pairStrand_eq]
  have : Unique (Fine.wordTy Yl (Word.empty : Word L)) := inferInstanceAs (Unique Unit)
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [passageBlock_successiveCarrier_apply, Fintype.sum_unique]
  have h1 := congrFun (congrFun (passageBlock_unitC_adjoint F false default b) x) x'
  have h2 := congrFun (congrFun (passageBlock_unitC_adjoint F true a default) y) y'
  refine (congrArg₂ (· * ·) h1 h2).trans ?_
  simp only [Matrix.one_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
  by_cases hx : x = x' <;> simp [hx]

/-- The pair passing back through a tensor of cell words passes the second, then the first. -/
theorem pairStrand_tensor (u v : Word L) :
    (slotPairPass (Fine.wordCar Pcar (Word.tensor u v)))ᴴ =
      successiveCablePassage (slotPairPass (Fine.wordCar Pcar u))ᴴ (slotPairPass (Fine.wordCar Pcar v))ᴴ := by
  rw [← pairStrand_eq, ← pairStrand_eq, ← pairStrand_eq]
  show successiveCarrierPassage (successiveCarrierPassage ((Fine.wordCar Pcar u).pass false)
      ((Fine.wordCar Pcar v).pass false))ᴴ (successiveCarrierPassage ((Fine.wordCar Pcar u).pass true)
      ((Fine.wordCar Pcar v).pass true))ᴴ = _
  rw [successiveCarrierPassage_adjoint, successiveCarrierPassage_adjoint,
      successiveCarrierPassage_successiveCablePassage]

/-- **The regrouping is natural for the pair passing back** through the opened codes and the regrouped list. -/
theorem regroup_natural_pair (ts : List τ) :
    MatrixPassNatural (openedListPassV I lw eI (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) ts)
      (regroupPassV lw (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) ts) (regroupMat Pcar I lw eI
          ts) :=
  regroup_natural Pcar I lw eI (pairCarrier F) _ (pairStrand_empty Pcar) (pairStrand_tensor Pcar)
    (fun u n => halfBraid_regroup_pair (Fine.wordCar Pcar u) n) ts

end PairStrandNatural

/-- An intertwining identity of matrix products, used to move a projection through a factored map. -/
theorem intertwine_alg {α β γ δ κ : Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype κ]
    (A : Matrix α β ℂ) (B : Matrix β β ℂ) (T : Matrix β γ ℂ) (Q Q' : Matrix γ γ ℂ) (R : Matrix γ δ ℂ)
    (B' : Matrix δ δ ℂ) (Xl : Matrix α κ ℂ) (Xr : Matrix κ δ ℂ)
    (h2 : Q * R = Q' * R) (hc : B * T = T * Q') (hB : B * B = B) (h3 : Q' * R = R * B') (h : A * T * R = Xl * Xr) :
    A * B * (T * Q) * R = Xl * (Xr * B') := by
  calc A * B * (T * Q) * R = A * B * (T * Q') * R := by simp only [Matrix.mul_assoc]; rw [h2]
    _ = A * B * (B * T) * R := by rw [hc]
    _ = A * B * T * R := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B B, hB]
    _ = A * (T * Q') * R := by rw [Matrix.mul_assoc A B T, hc]
    _ = A * T * (R * B') := by simp only [Matrix.mul_assoc]; rw [h3]
    _ = Xl * (Xr * B') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- Entrywise formula for the passage through the unit: the indicator of equal points. -/
theorem unitPass_apply {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y × Unit) (b : Unit × Y) :
    (unitPass : Matrix (Y × Unit) (Unit × Y) ℂ) a b = if a.1 = b.2 then 1 else 0 := rfl

section Intertwines

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The image of the pair passing back through a new code is intertwined with the pair passing back through the
opened code** (`RelCrossBack`), on the ranges of the codes. -/
theorem relCrossBack_intertwine (hCB : RelCrossBack F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (t₀ t' : τ) :
    PassIntertwine (G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P))
      (openedPassV I lw eI (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) t') (rel t₀)
      (emb t' * (G.code t').P) := by
  have hK : openedPassV I lw eI (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) t' =
      (openedPassPair F Pcar (lw t')).submatrix (Prod.map id (eI t')) (Prod.map (eI t') id) := by
    rw [openedPassV, slotPairPass_pairCarrier]
    rfl
  have hcar : (G.T t₀ t')ᴴ * ((G.code t').P ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) =
      ((1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ (G.code t').P) * (G.T t₀ t')ᴴ := by
    have h := congrArg Matrix.conjTranspose (G.carrier t₀ t')
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (G.code t').adj]
      at h
    exact h.symm
  have hPP : ((1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ (G.code t').P) *
      ((1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ (G.code t').P) =
      (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ (G.code t').P := by
    rw [← mul_kronecker_mul, Matrix.mul_one, (G.code t').idem]
  have e1 : (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ (emb t' * (G.code t').P) =
      ((1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ emb t') *
        ((1 : Matrix (G.code t₀).H (G.code t₀).H ℂ) ⊗ₖ (G.code t').P) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((G.code t').P ⊗ₖ (G.code t₀).P) * ((1 : Matrix (G.code t').H (G.code t').H ℂ) ⊗ₖ rel t₀) =
      ((G.code t').P ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) *
        ((1 : Matrix (G.code t').H (G.code t').H ℂ) ⊗ₖ rel t₀) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hP, Matrix.one_mul]
  have e3 : ((G.code t').P ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) *
      ((1 : Matrix (G.code t').H (G.code t').H ℂ) ⊗ₖ rel t₀) =
      ((1 : Matrix (G.code t').H (G.code t').H ℂ) ⊗ₖ rel t₀) *
        ((G.code t').P ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e4 : (emb t' * (G.code t').P) ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) =
      (emb t' ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) *
        ((G.code t').P ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  unfold PassIntertwine
  rw [hK, G.opposite t₀ t', e1, e4]
  exact intertwine_alg _ _ _ _ _ _ _ _ _ e2 hcar.symm hPP e3 (hCB t' t₀)

/-- The intertwining through a word of new codes, letter by letter. -/
theorem listSrc_intertwine {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (V : F.Carrier Z)
    (XV : ∀ u : Word L, Matrix (Z × Fine.wordTy Yl u) (Fine.wordTy Yl u × Z) ℂ)
    (src : ∀ t, Matrix (Y × (G.code t).H) ((G.code t).H × Y) ℂ) (S : Matrix Y Z ℂ)
    (embP : ∀ t, Matrix (I t) (G.code t).H ℂ) (hT : ∀ t, PassIntertwine (src t) (openedPassV I lw eI V XV t) S (embP
        t)) :
    ∀ ts : List τ, PassIntertwine (listSrc src ts) (openedListPassV I lw eI V XV ts) S (listEmb embP ts)
  | [] => by
    rw [passIntertwine_iff_strand]
    intro y z'
    ext u v
    simp only [Matrix.mul_apply, Matrix.sum_apply, strandBlock, listSrc, openedListPassV, unitPass_apply,
      listEmb, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ∑ c, S c z' * (if y = c then (1 : ℂ) else 0) = ∑ c, S y c * (if c = z' then (1 : ℂ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | t :: ts => (hT t).kronecker (listSrc_intertwine V XV src S embP hT ts)

end Intertwines

section HeadSteps

variable (F : CodeFamily Bool) {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a)) {τ : Type} (lw : τ → Word L)

/-- The regrouping of the head code followed by `1 ⊗ A`, entrywise. -/
theorem regroupHead_mul_kron_apply (t₀ : τ) (ts : List τ)
    (A : Matrix ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))
      ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts)) ℂ)
    (f : Fin (ts.length + 1) → F.X false × F.X true) (w₀ : Fine.wordTy Yl (lw t₀))
    (w₁ : Fine.wordTy Yl (regroupWord lw ts)) (p : F.X false × F.X true) (w₂ : Fine.wordTy Yl (lw t₀))
    (g : Fin ts.length → F.X false × F.X true) (w₃ : Fine.wordTy Yl (regroupWord lw ts)) :
    (regroupHead Pcar lw t₀ ts * ((1 : Matrix ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀))
        ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ℂ) ⊗ₖ A)) (f, (w₀, w₁)) ((p, w₂), (g, w₃)) =
      (if f 0 = p then 1 else 0) * ∑ g₁, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₁)
        (Fin.tail f, w₀)) * A (g₁, w₁) (g, w₃) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (p, w₂)]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_eq_single w₁]
    · simp only [regroupHead_apply, kroneckerMap_apply, Matrix.one_apply_eq, ↓reduceIte, mul_one, one_mul]
      ring
    · intro b _ hb
      simp only [regroupHead_apply, Ne.symm hb, ↓reduceIte, mul_zero, zero_mul]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply_ne hb, zero_mul, mul_zero]
  · simp

/-- The regrouping of the head code followed by a matrix `M`, entrywise. -/
theorem regroupHead_mul_apply (t₀ : τ) (ts : List τ) {Z : Type}
    (M : Matrix (((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ×
      ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))) Z ℂ)
    (f : Fin (ts.length + 1) → F.X false × F.X true) (w₀ : Fine.wordTy Yl (lw t₀))
    (w₁ : Fine.wordTy Yl (regroupWord lw ts)) (y : Z) :
    (regroupHead Pcar lw t₀ ts * M) (f, (w₀, w₁)) y =
      ∑ w₂, ∑ g₁, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₁) (Fin.tail f, w₀)) *
        M ((f 0, w₂), (g₁, w₁)) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (f 0)]
  · refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_eq_single w₁]
    · rw [regroupHead_apply]
      simp only [↓reduceIte, one_mul, mul_one]
    · intro b _ hb
      rw [regroupHead_apply]
      simp only [Ne.symm hb, ↓reduceIte, mul_zero, zero_mul]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun w₂ _ => Finset.sum_eq_zero fun x _ => ?_
    rw [regroupHead_apply]
    simp only [Ne.symm hb, ↓reduceIte, zero_mul]
  · simp

/-- **The operator of the base case**: at the first opened code, the right multiplication of its pair by a point
passed back through its cell word, beside the pair strand passing back through the regrouped later codes. -/
def regZ (t₀ : τ) (ts : List τ) (q : F.X false × F.X true) :
    Matrix (((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ×
        ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts)))
      (((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ×
        ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))) ℂ :=
  ∑ z, ((slotPairPass (Fine.wordCar Pcar (lw t₀)))ᴴ *
      ((1 : Matrix (Fine.wordTy Yl (lw t₀)) (Fine.wordTy Yl (lw t₀)) ℂ) ⊗ₖ pairRightMul F z) *
      slotPairPass (Fine.wordCar Pcar (lw t₀))) ⊗ₖ
    strandBlock (regroupPassV lw (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) ts) z q

/-- Entrywise formula for the regrouped action at the head code. -/
theorem regZ_apply (t₀ : τ) (ts : List τ) (q : F.X false × F.X true) (p₁ : F.X false × F.X true)
    (w₂' : Fine.wordTy Yl (lw t₀)) (g₁ : Fin ts.length → F.X false × F.X true) (w₁ : Fine.wordTy Yl (regroupWord lw ts))
    (p : F.X false × F.X true) (w₂ : Fine.wordTy Yl (lw t₀)) (g : Fin ts.length → F.X false × F.X true)
    (w₃ : Fine.wordTy Yl (regroupWord lw ts)) :
    regZ F Pcar lw t₀ ts q ((p₁, w₂'), (g₁, w₁)) ((p, w₂), (g, w₃)) =
      ∑ z, ∑ z', pairRightMul F z' p₁ p * star (passageBlock (slotPairPass (Fine.wordCar Pcar (lw t₀))) z z' w₂ w₂') *
        ∑ m, slotPairsPass (pairCarrier F) ts.length (z, g₁) (g, m) *
          star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q m w₃ w₁) := by
  simp only [regZ, Matrix.sum_apply, kroneckerMap_apply, pairRight_conj_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rfl

/-- **The right action of a point of a later pair passes the head of the regrouping**: on the regrouped
coordinates it is the right action of the later pairs through their cell words, beside the first opened code. -/
theorem pairsAct_succ_head (t₀ : τ) (ts : List τ) (j : Fin ts.length) (q : F.X false × F.X true) :
    pairsAct F ((Fine.wordCar Pcar (lw t₀)).tensor (Fine.wordCar Pcar (regroupWord lw ts))) (ts.length + 1) j.succ q *
        regroupHead Pcar lw t₀ ts =
      regroupHead Pcar lw t₀ ts * ((1 : Matrix ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀))
        ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ℂ) ⊗ₖ
        pairsAct F (Fine.wordCar Pcar (regroupWord lw ts)) ts.length j q) := by
  ext ⟨f, w₀, w₁⟩ ⟨⟨p, w₂⟩, g, w₃⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc ∑ x, pairsAct F ((Fine.wordCar Pcar (lw t₀)).tensor (Fine.wordCar Pcar (regroupWord lw ts)))
          (ts.length + 1) j.succ q (f, (w₀, w₁)) x * regroupHead Pcar lw t₀ ts x ((p, w₂), (g, w₃))
      = ∑ f' : Fin (ts.length + 1) → F.X false × F.X true, ∑ w₀' : Fine.wordTy Yl (lw t₀),
          (if f' 0 = p then 1 else 0) * ((if f' 0 = f 0 then 1 else 0) *
            ∑ q₁, star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q q₁ w₃ w₁) *
              (pairsAct F (Fine.wordCar Pcar (lw t₀)) ts.length j q₁ (Fin.tail f, w₀) (Fin.tail f', w₀') *
                star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g) (Fin.tail f', w₀')))) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w₀' _ => ?_
        simp only [regroupHead_apply, pairsAct_tensor_succ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        ring
    _ = (if f 0 = p then 1 else 0) * ∑ q₁, star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts)))
          q q₁ w₃ w₁) * ∑ g₁, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₁) (Fin.tail f, w₀)) *
            pairsRight F ts.length j q₁ g₁ g := by
        refine (sum_shape_head ts.length p (f 0)
          (fun q₁ => star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q q₁ w₃ w₁))
          (fun q₁ f'' w₀' => pairsAct F (Fine.wordCar Pcar (lw t₀)) ts.length j q₁ (Fin.tail f, w₀) (f'', w₀'))
          (fun f'' w₀' => star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g) (f'', w₀')))).trans ?_
        rw [show (if f 0 = p then (1 : ℂ) else 0) = if f 0 = p then 1 else 0 from rfl]
        exact congrArg _ (Finset.sum_congr rfl fun q₁ _ => congrArg _ (pairsAct_mul_adj_apply F _ ts.length j q₁ _ g
            w₀ w₂))
    _ = _ := by
        rw [← Matrix.mul_apply, regroupHead_mul_kron_apply]
        congr 1
        simp only [pairsAct_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun g₁ _ => ?_
        ring

/-- **The right action of a point of the first pair passes the head of the regrouping** (the base case): on the
regrouped coordinates it is the right multiplication of the pair of the first code by the point passed back through
the later codes and through its cell word. -/
theorem pairsAct_zero_head (t₀ : τ) (ts : List τ) (q : F.X false × F.X true) :
    pairsAct F ((Fine.wordCar Pcar (lw t₀)).tensor (Fine.wordCar Pcar (regroupWord lw ts))) (ts.length + 1) 0 q *
        regroupHead Pcar lw t₀ ts =
      regroupHead Pcar lw t₀ ts * regZ F Pcar lw t₀ ts q := by
  ext ⟨f, w₀, w₁⟩ ⟨⟨p, w₂⟩, g, w₃⟩
  rw [regroupHead_mul_apply]
  rw [Matrix.mul_apply]
  calc ∑ x, pairsAct F ((Fine.wordCar Pcar (lw t₀)).tensor (Fine.wordCar Pcar (regroupWord lw ts)))
          (ts.length + 1) 0 q (f, (w₀, w₁)) x * regroupHead Pcar lw t₀ ts x ((p, w₂), (g, w₃))
      = ∑ f' : Fin (ts.length + 1) → F.X false × F.X true, ∑ w₀' : Fine.wordTy Yl (lw t₀),
          (if f' 0 = p then 1 else 0) *
          ((∑ q₁, star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q q₁ w₃ w₁) *
            ∑ p', pairRightMul F p' (f 0) (f' 0) * ∑ q', slotPairsPass (pairCarrier F) ts.length (p', Fin.tail f)
              (Fin.tail f', q') * star (passageBlock (slotPairPass (Fine.wordCar Pcar (lw t₀))) q₁ q' w₀' w₀)) *
            star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g) (Fin.tail f', w₀'))) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w₀' _ => ?_
        rw [Finset.sum_eq_single w₃]
        · rw [regroupHead_apply, pairsAct_tensor_zero]
          simp only [↓reduceIte, mul_one]
          ring
        · intro b _ hb
          rw [regroupHead_apply]
          simp only [hb, ↓reduceIte, mul_zero]
        · simp
    _ = ∑ q₁, star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q q₁ w₃ w₁) *
          ∑ p', pairRightMul F p' (f 0) p * ∑ j : (Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (lw t₀),
            ∑ q', star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g) j) *
              (slotPairsPass (pairCarrier F) ts.length (p', Fin.tail f) (j.1, q') *
                star (slotPairPass (Fine.wordCar Pcar (lw t₀)) (j.2, q₁) (q', w₀))) :=
        sum_shape_k0L ts.length p
          (fun q₁ => star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q q₁ w₃ w₁))
          (fun p' x => pairRightMul F p' (f 0) x)
          (fun p' f'' q' => slotPairsPass (pairCarrier F) ts.length (p', Fin.tail f) (f'', q'))
          (fun q₁ q' w₀' => star (passageBlock (slotPairPass (Fine.wordCar Pcar (lw t₀))) q₁ q' w₀' w₀))
          (fun f'' w₀' => star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g) (f'', w₀')))
    _ = ∑ q₁, star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q q₁ w₃ w₁) *
          ∑ p', pairRightMul F p' (f 0) p * ∑ i : Fine.wordTy Yl (lw t₀) × (Fin ts.length → F.X false × F.X true),
            ∑ z, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length i (Fin.tail f, w₀)) *
              (star (slotPairPass (Fine.wordCar Pcar (lw t₀)) (w₂, z) (p', i.1)) *
                slotPairsPass (pairCarrier F) ts.length (z, i.2) (g, q₁)) := by
        refine Finset.sum_congr rfl fun q₁ _ => congrArg _ (Finset.sum_congr rfl fun p' _ => congrArg _ ?_)
        exact (halfBraid_regroup_pair_apply _ ts.length w₂ w₀ g (Fin.tail f) p' q₁).symm
    _ = _ := by
        refine Eq.symm ((Finset.sum_congr rfl fun w₂' _ => Finset.sum_congr rfl fun g₁ _ =>
          congrArg _ (regZ_apply F Pcar lw t₀ ts q (f 0) w₂' g₁ w₁ p w₂ g w₃)).trans ?_)
        exact sum_shape_k0R
          (fun m => star (passageBlock (slotPairPass (Fine.wordCar Pcar (regroupWord lw ts))) q m w₃ w₁))
          (fun z' => pairRightMul F z' (f 0) p)
          (fun w g₁ => star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w, g₁) (Fin.tail f, w₀)))
          (fun z z' w => star (passageBlock (slotPairPass (Fine.wordCar Pcar (lw t₀))) z z' w₂ w))
          (fun z g₁ m => slotPairsPass (pairCarrier F) ts.length (z, g₁) (g, m))

end HeadSteps

/-- If `Pm` fixes `r` (`∑ a, Pm b a * r a = r b`), then `∑ a, (∑ b, L b * Pm b a) * r a = ∑ b, r b
    * L b`. -/
theorem sum_shape_proj {B : Type} [Fintype B] (L : B → ℂ) (Pm : B → B → ℂ) (r : B → ℂ)
    (h : ∀ b, ∑ a, Pm b a * r a = r b) : ∑ a, (∑ b, L b * Pm b a) * r a = ∑ b, r b * L b := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← h b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

section ASide

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- **A new code passing back through a word of new codes**, on the coordinates of the new codes: it passes back
through the new codes letter by letter, on their ranges, and ends on its own range. -/
theorem crossBackPass_newWord_inr (t₀ : τ) : ∀ (ts : List τ) (a₂ : (G.code t₀).H)
    (x z : (F.toFrob.sum G M).word (ts.map (Sum.inr : τ → Bool ⊕ τ))) (a₃ : (G.code t₀).H),
    (F.toFrob.sum G M).crossBackPass (Sum.inr t₀) (ts.map Sum.inr) (a₂, x) (z, a₃) =
      ∑ b, listSrc (fun t' => G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P)) ts (a₂, wordMapInr F G M ts x)
        (wordMapInr F G M ts z, b) * (G.code t₀).P b a₃
  | [], a₂, x, z, a₃ => by
    refine ((F.toFrob.sum G M).crossBackPass_nil (Sum.inr t₀) a₂ x z a₃).trans ?_
    show (G.code t₀).P a₂ a₃ = ∑ b, (if a₂ = b then (1 : ℂ) else 0) * (G.code t₀).P b a₃
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | t :: ts, a₂, x, z, a₃ => by
    obtain ⟨b₁, x', rfl⟩ : ∃ (b₁ : (G.code t).H) (x' : (F.toFrob.sum G M).word (ts.map Sum.inr)),
        x = mapCons F G M t ts (b₁, x') := ⟨x.1, x.2, rfl⟩
    obtain ⟨b₀, z', rfl⟩ : ∃ (b₀ : (G.code t).H) (z' : (F.toFrob.sum G M).word (ts.map Sum.inr)),
        z = mapCons F G M t ts (b₀, z') := ⟨z.1, z.2, rfl⟩
    rw [wordMapInr_cons_apply, wordMapInr_cons_apply]
    have hc := congrFun (congrFun ((F.toFrob.sum G M).crossBackPass_cons (Sum.inr t₀) (Sum.inr t) (ts.map Sum.inr))
      (a₂, mapCons F G M t ts (b₁, x'))) (mapCons F G M t ts (b₀, z'), a₃)
    refine hc.trans ?_
    show ∑ i : (G.code t₀).H, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (a₂, b₁) (b₀, i) *
        (F.toFrob.sum G M).crossBackPass (Sum.inr t₀) (ts.map Sum.inr) (i, x') (z', a₃) =
      ∑ b, (∑ i : (G.code t₀).H, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (a₂, b₁) (b₀, i) *
        listSrc (fun t' => G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P)) ts (i, wordMapInr F G M ts x')
          (wordMapInr F G M ts z', b)) * (G.code t₀).P b a₃
    simp only [crossBackPass_newWord_inr t₀ ts, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring

variable (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The right multiplication of the word of new letters at a place by the image of a point of a pair**, in the
coordinates of the new codes. -/
def placeRight (ts : List τ) (j : ℕ) (hj : j < (ts.map (Sum.inr : τ → Bool ⊕ τ)).length) (t : τ)
    (ht : (ts.map (Sum.inr : τ → Bool ⊕ τ)).get ⟨j, hj⟩ = Sum.inr t) (q : F.X false × F.X true) :
    Matrix (G.word ts) (G.word ts) ℂ :=
  ((F.toFrob.sum G M).placeMulR (ts.map Sum.inr) ⟨j, hj⟩ (Sum.inr t) ht
    (fun a => rel t ((newCodePt F G M t).symm a) q)).submatrix (wordMapInr F G M ts).symm (wordMapInr F G M ts).symm

/-- At a later letter: the identity of the first letter beside the right multiplication of the later letters. -/
theorem placeRight_succ (t₀ : τ) (ts : List τ) (j : ℕ) (hj : j + 1 < ((t₀ :: ts).map (Sum.inr : τ → Bool ⊕ τ)).length)
    (t : τ) (ht : ((t₀ :: ts).map (Sum.inr : τ → Bool ⊕ τ)).get ⟨j + 1, hj⟩ = Sum.inr t) (q : F.X false × F.X true) :
    placeRight F G M rel (t₀ :: ts) (j + 1) hj t ht q =
      (G.code t₀).P ⊗ₖ placeRight F G M rel ts j (Nat.lt_of_succ_lt_succ hj) t ht q := by
  ext ⟨h', v'⟩ ⟨h₀, v⟩
  exact (F.toFrob.sum G M).placeMulR_succ_apply (Sum.inr t₀) (ts.map Sum.inr) j hj (Sum.inr t) ht _ h'
    ((wordMapInr F G M ts).symm v') h₀ ((wordMapInr F G M ts).symm v)

/-- At the first letter: the image of the point passes back through the later letters and multiplies the first
letter from the right. -/
theorem placeRight_zero (hP : ∀ t, (G.code t).P * rel t = rel t) (t₀ : τ) (ts : List τ)
    (hj : 0 < ((t₀ :: ts).map (Sum.inr : τ → Bool ⊕ τ)).length)
    (ht : ((t₀ :: ts).map (Sum.inr : τ → Bool ⊕ τ)).get ⟨0, hj⟩ = Sum.inr t₀) (q : F.X false × F.X true) :
    placeRight F G M rel (t₀ :: ts) 0 hj t₀ ht q =
      ∑ a₂, (Matrix.of fun h' h₀ => ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂)) ⊗ₖ
        ∑ a, rel t₀ a q • strandBlock (listSrc (fun t' => G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P)) ts) a₂ a := by
  ext ⟨h', v'⟩ ⟨h₀, v⟩
  have e := (F.toFrob.sum G M).placeMulR_zero_apply (Sum.inr t₀) (ts.map Sum.inr) hj ht
    (fun a => rel t₀ ((newCodePt F G M t₀).symm a) q) h' ((wordMapInr F G M ts).symm v') h₀ ((wordMapInr F G M
        ts).symm v)
  refine e.trans ?_
  simp only [Matrix.sum_apply, kroneckerMap_apply, of_apply, Matrix.smul_apply, smul_eq_mul, strandBlock]
  refine Finset.sum_congr rfl fun a₂ _ => congrArg _ ?_
  rw [(F.toFrob.sum G M).crossBackCol_eq_pass]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (· * rel t₀ a q)
    (crossBackPass_newWord_inr F G M t₀ ts a₂ ((wordMapInr F G M ts).symm v') ((wordMapInr F G M ts).symm v) a)) ?_
  simp only [Equiv.apply_symm_apply]
  exact sum_shape_proj _ _ _ fun b => by
    have hb := congrFun (congrFun (hP t₀) b) q
    exact Matrix.mul_apply.symm.trans hb

end ASide

section BaseLetter

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The right multiplication of the first code by the image of a point of a pair**, in the opened coordinates
(`RelRight`): the pair passing back through the cell word and the right multiplication of the pair. -/
theorem relRight_letter {B : τ → Prop} (hR : RelRightOn F G Pcar emb lw eI rel B) (t₀ : τ) (hB : B t₀)
    (z : F.X false × F.X true) :
    ∑ a₂, rel t₀ a₂ z • (ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P) *
      Matrix.of fun h' h₀ => ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂)) =
      ((slotPairPass (Fine.wordCar Pcar (lw t₀)))ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (lw t₀)) (Fine.wordTy Yl (lw t₀)) ℂ) ⊗ₖ pairRightMul F z) *
        slotPairPass (Fine.wordCar Pcar (lw t₀))) * (ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) := by
  have hm : (G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P) = (G.code t₀).m := by
    rw [Matrix.mul_assoc, FrobCode.mul_input, (G.code t₀).supp.output]
  have hsum : ∑ a₂, rel t₀ a₂ z • (Matrix.of fun h' h₀ =>
      ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂) : Matrix _ _ ℂ) =
      frobeniusRightAction (G.code t₀).m (Matrix.of fun h (_ : Unit) => rel t₀ h z) := by
    ext h' h₀
    rw [frobeniusRightAction_apply, hm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a₂ _ => mul_comm _ _
  have hP : (G.code t₀).P * frobeniusRightAction (G.code t₀).m (Matrix.of fun h (_ : Unit) => rel t₀ h z) =
      frobeniusRightAction (G.code t₀).m (Matrix.of fun h (_ : Unit) => rel t₀ h z) := by
    rw [frobeniusRightAction, ← Matrix.mul_assoc, (G.code t₀).supp.output]
  simp only [← Matrix.mul_smul, ← Matrix.mul_sum]
  rw [hsum, Matrix.mul_assoc, Matrix.mul_assoc, hP, hR t₀ hB z]
  simp only [← Matrix.mul_assoc]
  rw [ofEquiv_mul_adj, Matrix.one_mul]

/-- **The base case**: the operator of the first opened code and the pair strand through the later codes carries the
right multiplication of the word of new letters at its first place by the image of a point of a pair. -/
theorem regZ_carried {B : τ → Prop} (hR : RelRightOn F G Pcar emb lw eI rel B)
    (hCB : RelCrossBack F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t) (t₀ : τ) (hB : B t₀)
    (ts : List τ) (q : F.X false × F.X true) :
    regZ F Pcar lw t₀ ts q * ((ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
        (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) =
      ((ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
        (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) *
        ∑ a₂, (Matrix.of fun h' h₀ => ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂)) ⊗ₖ
          ∑ a, rel t₀ a q • strandBlock (listSrc (fun t' => G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P)) ts) a₂ a := by
  have hI := (listSrc_intertwine F G lw eI (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ)
    (fun t' => G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P)) (rel t₀) (fun t => emb t * (G.code t).P)
    (fun t' => relCrossBack_intertwine F G Pcar emb lw eI rel hCB hP t₀ t') ts).natural
    (regroup_natural_pair Pcar I lw eI ts)
  rw [passIntertwine_iff_strand] at hI
  symm
  calc ((ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
        (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) *
        ∑ a₂, (Matrix.of fun h' h₀ => ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂)) ⊗ₖ
          ∑ a, rel t₀ a q • strandBlock (listSrc (fun t' => G.T t' t₀ * ((G.code t').P ⊗ₖ (G.code t₀).P)) ts) a₂ a
      = ∑ a₂, (ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P) * Matrix.of fun h' h₀ =>
            ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂)) ⊗ₖ
          ((∑ z, rel t₀ a₂ z • strandBlock (regroupPassV lw (pairCarrier F)
            (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) ts) z q) *
            (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [← mul_kronecker_mul, hI a₂ q]
    _ = ∑ z, (∑ a₂, rel t₀ a₂ z • (ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P) * Matrix.of fun h' h₀ =>
            ((G.code t₀).P * (G.code t₀).m * ((G.code t₀).P ⊗ₖ (G.code t₀).P)) h' (h₀, a₂))) ⊗ₖ
          (strandBlock (regroupPassV lw (pairCarrier F) (fun u => (slotPairPass (Fine.wordCar Pcar u))ᴴ) ts) z q *
            (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) := by
        simp only [Matrix.sum_mul, Matrix.smul_mul, Record.kronecker_sum', Record.sum_kronecker', kronecker_smul,
          smul_kronecker]
        exact Finset.sum_comm
    _ = _ := by
        simp only [relRight_letter F G Pcar emb lw eI rel hR t₀ hB]
        rw [regZ, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_kronecker_mul]

/-- **The right action of a point of a pair through the inverse passage of the pairs of the new letters is carried by
the regrouping** (induction over the new letters): it is carried to the right multiplication of the word of the new
letters at the place of the pair by the image of the point. -/
theorem pair_new_r {B : τ → Prop} (hR : RelRightOn F G Pcar emb lw eI rel B)
    (hCB : RelCrossBack F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t) :
    ∀ (ts : List τ) (j : ℕ) (hj : j < ts.length) (hj' : j < (ts.map (Sum.inr : τ → Bool ⊕ τ)).length) (t : τ)
      (ht : (ts.map (Sum.inr : τ → Bool ⊕ τ)).get ⟨j, hj'⟩ = Sum.inr t) (_hB : B t) (q : F.X false × F.X true),
      pairsAct F (Fine.wordCar Pcar (regroupWord lw ts)) ts.length ⟨j, hj⟩ q *
          (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts) =
        (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts) *
          placeRight F G M rel ts j hj' t ht q
  | [], j, hj, _, _, _, _, _ => absurd hj (Nat.not_lt_zero j)
  | t₀ :: ts, 0, hj, hj', t, ht, hB, q => by
    obtain rfl : t₀ = t := Sum.inr.inj ht
    have hED : (ofEquiv (eI t₀) ⊗ₖ regroupMat Pcar I lw eI ts) *
        ((emb t₀ * (G.code t₀).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts) =
        (ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
          (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts) :=
      (mul_kronecker_mul _ _ _ _).symm
    rw [placeRight_zero F G M rel hP t₀ ts hj' ht q]
    calc pairsAct F ((Fine.wordCar Pcar (lw t₀)).tensor (Fine.wordCar Pcar (regroupWord lw ts))) (ts.length + 1) 0 q *
          (regroupHead Pcar lw t₀ ts * (ofEquiv (eI t₀) ⊗ₖ regroupMat Pcar I lw eI ts) *
            ((emb t₀ * (G.code t₀).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts))
        = regroupHead Pcar lw t₀ ts * (regZ F Pcar lw t₀ ts q * ((ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
            (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts))) := by
          rw [Matrix.mul_assoc (regroupHead Pcar lw t₀ ts), hED, ← Matrix.mul_assoc, pairsAct_zero_head,
            Matrix.mul_assoc]
      _ = _ := by
          rw [regZ_carried F G Pcar emb lw eI rel hR hCB hP t₀ hB ts q, ← hED]
          rw [show regroupMat Pcar I lw eI (t₀ :: ts) = regroupHead Pcar lw t₀ ts *
            (ofEquiv (eI t₀) ⊗ₖ regroupMat Pcar I lw eI ts) from rfl,
            show listEmb (fun t => emb t * (G.code t).P) (t₀ :: ts) =
              (emb t₀ * (G.code t₀).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts from rfl]
          simp only [Matrix.mul_assoc]
          exact ((Matrix.mul_assoc _ _ _).trans (Matrix.mul_assoc _ _ _)).symm
  | t₀ :: ts, j + 1, hj, hj', t, ht, hB, q => by
    have hjr : j < ts.length := Nat.lt_of_succ_lt_succ hj
    have IH := pair_new_r hR hCB hP ts j hjr (Nat.lt_of_succ_lt_succ hj') t ht hB q
    have hED : (ofEquiv (eI t₀) ⊗ₖ regroupMat Pcar I lw eI ts) *
        ((emb t₀ * (G.code t₀).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts) =
        (ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
          (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts) :=
      (mul_kronecker_mul _ _ _ _).symm
    have hXP : ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P) * (G.code t₀).P = ofEquiv (eI t₀) * (emb t₀ * (G.code
        t₀).P) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, (G.code t₀).idem]
    rw [placeRight_succ F G M rel t₀ ts j hj' t ht q]
    calc pairsAct F ((Fine.wordCar Pcar (lw t₀)).tensor (Fine.wordCar Pcar (regroupWord lw ts))) (ts.length + 1)
          (⟨j, hjr⟩ : Fin ts.length).succ q *
          (regroupHead Pcar lw t₀ ts * (ofEquiv (eI t₀) ⊗ₖ regroupMat Pcar I lw eI ts) *
            ((emb t₀ * (G.code t₀).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts))
        = regroupHead Pcar lw t₀ ts * ((ofEquiv (eI t₀) * (emb t₀ * (G.code t₀).P)) ⊗ₖ
            (pairsAct F (Fine.wordCar Pcar (regroupWord lw ts)) ts.length ⟨j, hjr⟩ q *
              (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts))) := by
          rw [Matrix.mul_assoc (regroupHead Pcar lw t₀ ts), hED, ← Matrix.mul_assoc, pairsAct_succ_head,
            Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
      _ = _ := by
          rw [IH, ← hXP, mul_kronecker_mul, ← hED]
          rw [show regroupMat Pcar I lw eI (t₀ :: ts) = regroupHead Pcar lw t₀ ts *
            (ofEquiv (eI t₀) ⊗ₖ regroupMat Pcar I lw eI ts) from rfl,
            show listEmb (fun t => emb t * (G.code t).P) (t₀ :: ts) =
              (emb t₀ * (G.code t₀).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts from rfl]
          simp only [Matrix.mul_assoc]
          exact ((Matrix.mul_assoc _ _ _).trans (Matrix.mul_assoc _ _ _)).symm

end BaseLetter

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
