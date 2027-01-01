module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairFrame
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairRegroup
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairsPass

/-!
# The pairs merged into the pairs of the new letters are carried by the regrouping (Section 15)

Lemma 15.17 (with independent slots, `A` is the underlying algebra of the relative
product over `K'` of the lifts of the extra code factors, with the old regular units in the other
places, `K'` embedded by
their old units; in these coordinates the passage is the `K'`-passage, by the product squares and unit flips before the
restriction), Lemma 13.19 and Section 15.

For maps `rel t` from the points of a pair to the new codes satisfying `RelLeft` and `RelCross` (cut to the codes):

* `FrameChain.regCons`: the regrouping on the codes of a list with a first code, on the points;
* `FrameChain.pairNew_zero_step`, `FrameChain.pairNew_succ_step`: the steps at the first letter (`RelLeft`) and at a
  later letter (`RelCross`, the merge passing back through the cell word of the first letter);
* `FrameChain.pair_new`: by induction over the new letters, the merge of a pair into the pair at `j` of the pairs of the
  new letters is carried by the regrouping to the left multiplication of the word of the new letters at the place `j`
  by the image of the point of the pair.

The sums are reordered through lemmas on nested sums of functions (`sum_comm_34`, `sum_shape0`, `sum_bilinear`,
`sum_shape2`, `sum_shape3`, `sum_shape4`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

/-- The product of a matrix with a column put in front of the unit, on the points. -/
theorem mul_insertLeftUnit_apply {A X : Type} [Fintype X] [DecidableEq X] (N : Matrix A (X × X) ℂ)
    (c : Matrix X Unit ℂ) (a : A) (x : X) :
    (N * insertLeftUnit c) a x = ∑ b, N a (b, x) * c b () := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [insertLeftUnit, submatrix_apply, kroneckerMap_apply, id, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Shapes of nested sums -/

section Shapes

variable {A B C D E F' G' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F']
  [Fintype G']

/-- Three outer sums exchanged with four inner sums. -/
theorem sum_comm_34 (f : A → B → C → D → E → F' → G' → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ x, ∑ y, f a b c d e x y = ∑ d, ∑ e, ∑ x, ∑ y, ∑ a, ∑ b, ∑ c, f a b c d e x y := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ x, ∑ y, f a b c d e x y) =
      ∑ u : A × B × C, ∑ v : D × E × F' × G', f u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : (∑ d, ∑ e, ∑ x, ∑ y, ∑ a, ∑ b, ∑ c, f a b c d e x y) =
      ∑ v : D × E × F' × G', ∑ u : A × B × C, f u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

/-- If `P₀` fixes `RC` (`∑ a', RC a' b * P₀ a' a = RC a b`), then `∑ a', ∑ b, RC a' b * ∑ a, ∑ c,
    P₀ a' a * Lm c b * Cf a c` equals `∑ b, ∑ a, RC a b * ∑ c, Lm c b * Cf a c`. -/
theorem sum_shape0 (RC : A → B → ℂ) (P₀ : A → A → ℂ) (Lm : C → B → ℂ) (Cf : A → C → ℂ)
    (hproj : ∀ a b, ∑ a', RC a' b * P₀ a' a = RC a b) :
    ∑ a', ∑ b, RC a' b * ∑ a, ∑ c, P₀ a' a * Lm c b * Cf a c = ∑ b, ∑ a, RC a b * ∑ c, Lm c b * Cf a c :=
  calc ∑ a', ∑ b, RC a' b * ∑ a, ∑ c, P₀ a' a * Lm c b * Cf a c
      = ∑ b, ∑ a, (∑ a', RC a' b * P₀ a' a) * ∑ c, Lm c b * Cf a c := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans
          (Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ => ?_)))
        ring
    _ = ∑ b, ∑ a, RC a b * ∑ c, Lm c b * Cf a c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hproj]

/-- A reordering of a nested finite sum of products. -/
theorem sum_bilinear (s : A → B → ℂ) (Ef : A → C → ℂ) (R : B → D → ℂ) (Lm : E → D → ℂ) (Cf : C → E → ℂ) :
    ∑ v, ∑ h, (∑ w, ∑ g, s w g * (Ef w h * R g v)) * ∑ a, Lm a v * Cf h a =
      ∑ w, ∑ g, s w g * ∑ a, (∑ h, Ef w h * Cf h a) * ∑ v, R g v * Lm a v :=
  calc ∑ v, ∑ h, (∑ w, ∑ g, s w g * (Ef w h * R g v)) * ∑ a, Lm a v * Cf h a
      = ∑ v, ∑ h, ∑ a, ∑ w, ∑ g, s w g * (Ef w h * R g v) * (Lm a v * Cf h a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ v, ∑ h, ∑ w, ∑ g, ∑ a, s w g * (Ef w h * R g v) * (Lm a v * Cf h a) :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => Finset.sum_comm)
    _ = ∑ w, ∑ g, ∑ v, ∑ h, ∑ a, s w g * (Ef w h * R g v) * (Lm a v * Cf h a) := sum_swap22 _
    _ = ∑ w, ∑ g, ∑ a, ∑ v, ∑ h, s w g * (Ef w h * R g v) * (Lm a v * Cf h a) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g _ =>
          (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ w, ∑ g, s w g * ∑ a, (∑ h, Ef w h * Cf h a) * ∑ v, R g v * Lm a v := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ => ?_
        ring

/-- A reordering of a nested finite sum of products. -/
theorem sum_shape2 (r : A → B → ℂ) (Y : B → ℂ) (R : C → ℂ) (Lm : A → C → ℂ) :
    ∑ a, (∑ p, r a p * Y p) * ∑ v, R v * Lm a v = ∑ p, Y p * ∑ v, R v * ∑ a, Lm a v * r a p := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (sum_comm_three _).trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_)
  ring

/-- A reordering of a nested finite sum of products. -/
theorem sum_shape3 (s : A → B → ℂ) (Qm : E → D → ℂ) (sP : A → C → E → F' → ℂ) (Ef : D → F' → ℂ)
    (pM : B → C → G' → ℂ) (R : G' → ℂ) :
    ∑ w, ∑ g, s w g * ∑ p, (∑ q, ∑ w', (∑ y, Qm y q * sP w p y w') * Ef q w') * ∑ f, pM g p f * R f =
      ∑ q, ∑ y, ∑ w', ∑ f, Qm y q * Ef q w' * R f * ∑ w, ∑ g, ∑ p, s w g * pM g p f * sP w p y w' := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (sum_comm_34 _).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => ?_)
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun w' _ => Finset.sum_comm)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w' _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun p _ => ?_)
  ring

/-- A reordering of a nested finite sum of products. -/
theorem sum_shape4 (Af : A → B → ℂ) (Bf : B → C → ℂ) (S : D → E → C → ℂ) (Ef : A → D → ℂ) (R : E → ℂ) :
    ∑ q, ∑ g, (∑ p, Af q p * Bf p g) * ∑ w, ∑ f, S w f g * (Ef q w * R f) =
      ∑ q, ∑ p, ∑ w, ∑ f, Af q p * Ef q w * R f * ∑ g, Bf p g * S w f g := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine (Finset.sum_congr rfl fun g _ =>
    (Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_))
  ring

end Shapes

/-! ### Entries of products with a Kronecker factor beside an identity -/

section KronEntries

variable {R A B C D : Type}

/-- Entrywise formula for `N (Em ⊗ 1)`. -/
theorem mul_kron_one_entry [Fintype A] [Fintype C] [DecidableEq C] (N : Matrix R (A × C) ℂ) (Em : Matrix A B ℂ)
    (r : R) (b : B) (c : C) : (N * (Em ⊗ₖ (1 : Matrix C C ℂ))) r (b, c) = ∑ a, N r (a, c) * Em a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Entrywise formula for `(Em ⊗ 1) N`. -/
theorem kron_one_mul_entry [Fintype B] [Fintype C] [DecidableEq C] (Em : Matrix A B ℂ) (N : Matrix (B × C) D ℂ)
    (x : A) (c : C) (d : D) : ((Em ⊗ₖ (1 : Matrix C C ℂ)) * N) (x, c) d = ∑ b, Em x b * N (b, c) d := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Entrywise formula for `N (1 ⊗ Em)`. -/
theorem mul_one_kron_entry [Fintype A] [DecidableEq A] [Fintype B] (N : Matrix R (A × B) ℂ) (Em : Matrix B C ℂ)
    (r : R) (a : A) (c : C) : (N * ((1 : Matrix A A ℂ) ⊗ₖ Em)) r (a, c) = ∑ b, N r (a, b) * Em b c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

end KronEntries

namespace FrameChain

section Step

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The regrouping on the codes of a list with a first code**, on the points: the later pairs pass back through the
cell word of the first code. -/
def regCons (t₀ : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true) (w₁ : Fine.wordTy Yl (lw t₀))
    (w' : Fine.wordTy Yl (regroupWord lw ts)) (h : (G.code t₀).H) (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ℂ :=
  ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) *
    ((ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (f 0, w₂) h * regPres F G M Pcar emb lw eI ts (g₂, w') v)

/-- The regrouping of a code in front of a list absorbs the word projection, entrywise. -/
theorem regCons_wordProj (t₀ : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t₀)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (h : (G.code t₀).H)
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ v₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h v₁ * (F.toFrob.sum G M).wordProj (ts.map Sum.inr) v₁ v =
      regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h v := by
  simp only [regCons, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w₂ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun g₂ _ => ?_))
  rw [← regPres_wordProj F G M Pcar emb lw eI ts (g₂, w') v, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  ring

/-- A matrix on the code `t₀` passes through the regrouping of `t₀` in front of a list, entrywise. -/
theorem regCons_mul (t₀ : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t₀)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (N : Matrix (G.code t₀).H (G.code t₀).H ℂ)
    (h : (G.code t₀).H) (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ h', regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v * N h' h =
      ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) *
        ((ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P * N) (f 0, w₂) h * regPres F G M Pcar emb lw eI ts (g₂, w') v) := by
  simp only [regCons, Finset.sum_mul, Matrix.mul_apply (M := ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P),
    Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w₂ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun h' _ => ?_))
  ring

/-- The left multiplication by the image of a point, in the opened coordinates, on the points. -/
theorem relLeft_entry {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (t : τ) (hB : B t)
    (p : F.X false × F.X true)
    (x : (F.X false × F.X true) × Fine.wordTy Yl (lw t)) (h : (G.code t).H) :
    (ofEquiv (eI t) * emb t * (G.code t).P *
        ((G.code t).P * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) * (G.code t).P))
        x h =
      ∑ q, pairLeftMul F p x.1 q * (ofEquiv (eI t) * emb t * (G.code t).P) (q, x.2) h := by
  rw [relLeft_opened F G emb lw eI rel hRL t hB p, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The product of the first new letter on the code, with the image of a point in front, on the points of the codes
of both families. -/
theorem mulGen_inr_apply (hP : ∀ t, (G.code t).P * rel t = rel t) (t : τ) (p : F.X false × F.X true)
    (h' h : (G.code t).H) :
    ∑ a, (((F.toFrob.sum G M).code (Sum.inr t)).P * ((F.toFrob.sum G M).code (Sum.inr t)).m *
        (((F.toFrob.sum G M).code (Sum.inr t)).P ⊗ₖ ((F.toFrob.sum G M).code (Sum.inr t)).P))
        (newCodePt F G M t h') (a, newCodePt F G M t h) * rel t ((newCodePt F G M t).symm a) p =
      ((G.code t).P * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) * (G.code t).P)
        h' h := by
  rw [← mulGen_rel_eq F G rel hP t p, mul_insertLeftUnit_apply, ← (newCodePt F G M t).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The step of the induction at the first letter**: the merge into the first pair is carried to the left
multiplication of the first letter by the image of the point. -/
theorem pairNew_zero_step {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (t₀ : τ) (hB : B t₀)
    (ts : List τ) (hj0 : 0 < (Sum.inr t₀ :: ts.map Sum.inr).length)
    (ht0 : (Sum.inr t₀ :: ts.map Sum.inr).get ⟨0, hj0⟩ = Sum.inr t₀)
    (f : Fin (ts.length + 1) → F.X false × F.X true) (w₁ : Fine.wordTy Yl (lw t₀))
    (w' : Fine.wordTy Yl (regroupWord lw ts)) (p : F.X false × F.X true) (h : (G.code t₀).H)
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ q, ∑ g, pairMerge F (ts.length + 1) 0 f (p, Fin.cons q g) *
        regCons F G M Pcar emb lw eI t₀ ts (Fin.cons q g) w₁ w' h v =
      ∑ h', ∑ v₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v₁ *
        (F.toFrob.sum G M).placeMul (Sum.inr t₀ :: ts.map Sum.inr) ⟨0, hj0⟩ (Sum.inr t₀) ht0
          (fun a => rel t₀ ((newCodePt F G M t₀).symm a) p)
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) (ts.map Sum.inr)).symm
            (newCodePt F G M t₀ h', v₁))
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) (ts.map Sum.inr)).symm
            (newCodePt F G M t₀ h, v)) := by
  simp only [pairMerge_zero F G M, Fin.cons_zero, Fin.tail_cons, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, FrobCodeFamily.placeMul_zero_apply]
  simp only [mulGen_inr_apply F G M rel hP]
  have hR : ∀ h' : (G.code t₀).H, ∑ v₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v₁ *
      (((G.code t₀).P * frobeniusLeftAction (G.code t₀).m (Matrix.of fun h (_ : Unit) => rel t₀ h p) *
        (G.code t₀).P) h' h * (F.toFrob.sum G M).wordProj (ts.map Sum.inr) v₁ v) =
      regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v *
        ((G.code t₀).P * frobeniusLeftAction (G.code t₀).m (Matrix.of fun h (_ : Unit) => rel t₀ h p) *
          (G.code t₀).P) h' h := by
    intro h'
    rw [← regCons_wordProj F G M Pcar emb lw eI t₀ ts f w₁ w' h' v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    ring
  simp only [hR]
  rw [regCons_mul]
  simp only [relLeft_entry F G emb lw eI rel hRL t₀ hB, regCons, Fin.tail_cons, Fin.cons_zero, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w₂ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun q _ => ?_))
  ring

/-- The regrouping of a code in front of a list absorbs the projection of the code, entrywise. -/
theorem regCons_proj (t₀ : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t₀)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (h₁ : (G.code t₀).H)
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ h', regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v * (G.code t₀).P h' h₁ =
      regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h₁ v := by
  rw [regCons_mul, Matrix.mul_assoc (ofEquiv (eI t₀) * emb t₀), (G.code t₀).idem]
  rfl

/-- Entrywise formula for the place multiplication at a new code by the relation of a pair. -/
theorem placeMul_inr_apply (w : List (Bool ⊕ τ)) (q : Fin w.length) (t : τ) (h : w.get q = Sum.inr t)
    (p : F.X false × F.X true) (z v : (F.toFrob.sum G M).word w) :
    (F.toFrob.sum G M).placeMul w q (Sum.inr t) h (fun a => rel t ((newCodePt F G M t).symm a) p) z v =
      ∑ a₁, mat ((F.toFrob.sum G M).leftAt w q (Sum.inr t) h) z
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) w).symm (newCodePt F G M t a₁, v)) *
        rel t a₁ p := by
  rw [FrobCodeFamily.placeMul_apply, ← (newCodePt F G M t).sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- The place multiplication at position `q + 1` of a word headed by a new code `t₀` acts as the place multiplication
at `q` of the tail, entrywise. -/
theorem placeMul_succ_inr_apply (t₀ t : τ) (w : List (Bool ⊕ τ)) (q : ℕ) (hq : q + 1 < (Sum.inr t₀ :: w).length)
    (hq' : q < w.length) (h : (Sum.inr t₀ :: w).get ⟨q + 1, hq⟩ = Sum.inr t) (h'' : w.get ⟨q, hq'⟩ = Sum.inr t)
    (p : F.X false × F.X true) (h' : (G.code t₀).H) (v' : (F.toFrob.sum G M).word w) (h₀ : (G.code t₀).H)
    (v : (F.toFrob.sum G M).word w) :
    (F.toFrob.sum G M).placeMul (Sum.inr t₀ :: w) ⟨q + 1, hq⟩ (Sum.inr t) h
        (fun a => rel t ((newCodePt F G M t).symm a) p)
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) w).symm (newCodePt F G M t₀ h', v'))
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) w).symm (newCodePt F G M t₀ h₀, v)) =
      ∑ h₁, ∑ a₁, (G.code t₀).P h' h₁ *
        mat ((F.toFrob.sum G M).leftAt w ⟨q, hq'⟩ (Sum.inr t) h'') v'
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) w).symm (newCodePt F G M t a₁, v)) *
        ∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h₀) * rel t a p := by
  rw [FrobCodeFamily.placeMul_succ_apply, ← (newCodePt F G M t₀).sum_comp]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [← (newCodePt F G M t).sum_comp]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [← (newCodePt F G M t).sum_comp]
  simp only [Equiv.symm_apply_apply]
  rfl

/-- The crossing relation of the relations of the pairs, entrywise. -/
theorem relCross_entry (hRC : RelCross F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t) (t₀ t : τ)
    (x : (F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) (a₁ : (G.code t).H) (p : F.X false × F.X true)
    (h : (G.code t₀).H) :
    ∑ h₁, (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x h₁ *
        ∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h) * rel t a p =
      ∑ p₁, rel t a₁ p₁ * ∑ x', (openedPassPair F Pcar (lw t₀))ᴴ (x, p₁) (p, x') *
        (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x' h := by
  have e := congrFun (congrFun (relCross_opened F G Pcar emb lw eI rel hRC hP t₀ t) (x, a₁)) (p, h)
  rw [mul_kron_one_entry, mul_one_kron_entry] at e
  simp only [kron_one_mul_entry, one_kron_mul_apply] at e
  calc ∑ h₁, (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x h₁ *
        ∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h) * rel t a p
      = ∑ a, (∑ h₁, (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x h₁ *
          (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h)) * rel t a p := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    _ = ∑ x', (∑ p₁, rel t a₁ p₁ * (openedPassPair F Pcar (lw t₀))ᴴ (x, p₁) (p, x')) *
          (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x' h := e
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- Entrywise formula for the merge of the slot pairs through the passage. -/
theorem slotPairsMerge_apply {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) (n : ℕ) (j : Fin n)
    (g : Fin n → F.X false × F.X true) (w : Y) (y₁ : F.X false × F.X true) (w'' : Y)
    (f₄ : Fin n → F.X false × F.X true) :
    ∑ w₂, ∑ g₂, ∑ p₁, star (slotPairsPass Pc n (w₂, g₂) (g, w)) * pairMerge F n j g₂ (p₁, f₄) *
        slotPairPass Pc (w₂, p₁) (y₁, w'') =
      ∑ g₂, pairMerge F n j g (y₁, g₂) * star (slotPairsPass Pc n (w'', f₄) (g₂, w)) := by
  rw [← slotPairsMerge_lhs_apply, ← slotPairsMerge_rhs_apply, slot_pairs_pass_merge F Pc n j]

/-- **The step of the induction at a later letter**: the merge into a later pair is carried to the left
multiplication at a later place by the image of the point. -/
theorem pairNew_succ_step (hRC : RelCross F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (t₀ : τ) (ts : List τ) (j : ℕ) (hj : j < ts.length) (hj' : j < (ts.map Sum.inr).length)
    (hj'' : j + 1 < (Sum.inr t₀ :: ts.map Sum.inr).length) (t : τ)
    (ht : (ts.map Sum.inr).get ⟨j, hj'⟩ = Sum.inr t)
    (ht' : (Sum.inr t₀ :: ts.map Sum.inr).get ⟨j + 1, hj''⟩ = Sum.inr t)
    (IH : ∀ (g : Fin ts.length → F.X false × F.X true) (w' : Fine.wordTy Yl (regroupWord lw ts))
      (p₁ : F.X false × F.X true) (v' : (F.toFrob.sum G M).word (ts.map Sum.inr)),
      ∑ f₄, pairMerge F ts.length ⟨j, hj⟩ g (p₁, f₄) * regPres F G M Pcar emb lw eI ts (f₄, w') v' =
        ∑ z, regPres F G M Pcar emb lw eI ts (g, w') z *
          (F.toFrob.sum G M).placeMul (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht
            (fun a => rel t ((newCodePt F G M t).symm a) p₁) z v')
    (f : Fin (ts.length + 1) → F.X false × F.X true) (w₁ : Fine.wordTy Yl (lw t₀))
    (w' : Fine.wordTy Yl (regroupWord lw ts)) (p : F.X false × F.X true) (h : (G.code t₀).H)
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ q, ∑ g, pairMerge F (ts.length + 1) (⟨j, hj⟩ : Fin ts.length).succ f (p, Fin.cons q g) *
        regCons F G M Pcar emb lw eI t₀ ts (Fin.cons q g) w₁ w' h v =
      ∑ h', ∑ v₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v₁ *
        (F.toFrob.sum G M).placeMul (Sum.inr t₀ :: ts.map Sum.inr) ⟨j + 1, hj''⟩ (Sum.inr t) ht'
          (fun a => rel t ((newCodePt F G M t).symm a) p)
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) (ts.map Sum.inr)).symm
            (newCodePt F G M t₀ h', v₁))
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) (ts.map Sum.inr)).symm
            (newCodePt F G M t₀ h, v)) := by
  have hE5 : ∀ (g₂ : Fin ts.length → F.X false × F.X true) (p₁ : F.X false × F.X true),
      ∑ v₁, regPres F G M Pcar emb lw eI ts (g₂, w') v₁ * ∑ a₁, mat ((F.toFrob.sum G M).leftAt (ts.map Sum.inr) ⟨j,
          hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) (ts.map
          Sum.inr)).symm (newCodePt F G M t a₁, v)) * rel t a₁ p₁ =
        ∑ f₄, pairMerge F ts.length ⟨j, hj⟩ g₂ (p₁, f₄) * regPres F G M Pcar emb lw eI ts (f₄, w') v := by
    intro g₂ p₁
    rw [IH g₂ w' p₁ v]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [placeMul_inr_apply]
  have hYb : ∀ (w₂ : Fine.wordTy Yl (lw t₀)) (p₁ : F.X false × F.X true),
      ∑ x', (openedPassPair F Pcar (lw t₀))ᴴ ((f 0, w₂), p₁) (p, x') * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x' h =
        ∑ q, ∑ w'', (∑ y, (pairPassPair F)ᴴ (f 0, y) (p, q) * slotPairPass (Fine.wordCar Pcar (lw t₀)) (w₂, p₁) (y,
            w'')) * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q, w'') h := by
    intro w₂ p₁
    rw [Fintype.sum_prod_type]
    simp only [openedPassPair_adj_apply]
  have hL : ∑ q, ∑ g, pairMerge F (ts.length + 1) (⟨j, hj⟩ : Fin ts.length).succ f (p, Fin.cons q g) *
      regCons F G M Pcar emb lw eI t₀ ts (Fin.cons q g) w₁ w' h v =
      ∑ q, ∑ y, ∑ w'', ∑ f₄, (pairPassPair F)ᴴ (f 0, y) (p, q) * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q, w'')
          h * regPres F G M Pcar emb lw eI ts (f₄, w') v * ∑ g, pairMerge F ts.length ⟨j, hj⟩ (Fin.tail f) (y, g) *
          star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w'', f₄) (g, w₁)) := by
    simp only [pairMerge_succ F G M, Fin.cons_zero, Fin.tail_cons, regCons]
    exact sum_shape4 (fun q y => (pairPassPair F)ᴴ (f 0, y) (p, q)) (fun y g => pairMerge F ts.length ⟨j, hj⟩
        (Fin.tail f) (y, g))
      (fun w'' f₄ g => star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w'', f₄) (g, w₁))) (fun q w'' =>
          (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q, w'') h)
      (fun f₄ => regPres F G M Pcar emb lw eI ts (f₄, w') v)
  refine hL.trans (Eq.symm ?_)
  calc ∑ h', ∑ v₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v₁ *
        (F.toFrob.sum G M).placeMul (Sum.inr t₀ :: ts.map Sum.inr) ⟨j + 1, hj''⟩ (Sum.inr t) ht'
          (fun a => rel t ((newCodePt F G M t).symm a) p)
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) (ts.map Sum.inr)).symm
            (newCodePt F G M t₀ h', v₁))
          ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t₀) (ts.map Sum.inr)).symm
            (newCodePt F G M t₀ h, v))
      = ∑ h', ∑ v₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v₁ * ∑ h₁, ∑ a₁, (G.code t₀).P h' h₁ * mat
          ((F.toFrob.sum G M).leftAt (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv (fun y =>
          ((F.toFrob.sum G M).code y).H) (Sum.inr t) (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)) * (∑ a, (G.T t
          t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h) * rel t a p) := by
        simp only [placeMul_succ_inr_apply F G M rel t₀ t (ts.map Sum.inr) j hj'' hj' ht' ht p]
    _ = ∑ v₁, ∑ h₁, regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h₁ v₁ * ∑ a₁, mat ((F.toFrob.sum G M).leftAt (ts.map
        Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t)
        (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)) * (∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁,
        a₁) (a, h) * rel t a p) :=
        sum_shape0 (fun h' v₁ => regCons F G M Pcar emb lw eI t₀ ts f w₁ w' h' v₁) (fun h' h₁ => (G.code t₀).P h' h₁)
            (fun a₁ v₁ => mat ((F.toFrob.sum G M).leftAt (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv
            (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)))
          (fun h₁ a₁ => ∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h) * rel t a p) (fun h₁ v₁ =>
              regCons_proj F G M Pcar emb lw eI t₀ ts f w₁ w' h₁ v₁)
    _ = ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * ∑ a₁, (∑
        h₁, (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (f 0, w₂) h₁ * (∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code
        t₀).P)) (h₁, a₁) (a, h) * rel t a p)) * ∑ v₁, regPres F G M Pcar emb lw eI ts (g₂, w') v₁ * mat
        ((F.toFrob.sum G M).leftAt (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv (fun y =>
        ((F.toFrob.sum G M).code y).H) (Sum.inr t) (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)) :=
        sum_bilinear (fun w₂ g₂ => star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f,
            w₁))) (fun w₂ h₁ => (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (f 0, w₂) h₁) (fun g₂ v₁ => regPres F G M
            Pcar emb lw eI ts (g₂, w') v₁)
          (fun a₁ v₁ => mat ((F.toFrob.sum G M).leftAt (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv
              (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)))
              (fun h₁ a₁ => ∑ a, (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) (h₁, a₁) (a, h) * rel t a p)
    _ = ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * ∑ a₁, (∑
        p₁, rel t a₁ p₁ * (∑ x', (openedPassPair F Pcar (lw t₀))ᴴ ((f 0, w₂), p₁) (p, x') * (ofEquiv (eI t₀) * emb t₀
        * (G.code t₀).P) x' h)) * ∑ v₁, regPres F G M Pcar emb lw eI ts (g₂, w') v₁ * mat ((F.toFrob.sum G M).leftAt
        (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H)
        (Sum.inr t) (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)) := by
        simp only [relCross_entry F G Pcar emb lw eI rel hRC hP t₀ t]
    _ = ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * ∑ p₁, (∑
        x', (openedPassPair F Pcar (lw t₀))ᴴ ((f 0, w₂), p₁) (p, x') * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x'
        h) * ∑ v₁, regPres F G M Pcar emb lw eI ts (g₂, w') v₁ * ∑ a₁, mat ((F.toFrob.sum G M).leftAt (ts.map
        Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁ ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t)
        (ts.map Sum.inr)).symm (newCodePt F G M t a₁, v)) * rel t a₁ p₁ :=
        Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun g₂ _ => congrArg (star (slotPairsPass (Fine.wordCar
            Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * ·)
          (sum_shape2 (fun a₁ p₁ => rel t a₁ p₁) (fun p₁ => ∑ x', (openedPassPair F Pcar (lw t₀))ᴴ ((f 0, w₂), p₁)
              (p, x') * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x' h) (fun v₁ => regPres F G M Pcar emb lw eI ts
              (g₂, w') v₁) (fun a₁ v₁ => mat ((F.toFrob.sum G M).leftAt (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht) v₁
              ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inr t) (ts.map Sum.inr)).symm (newCodePt
              F G M t a₁, v))))
    _ = ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * ∑ p₁, (∑
        x', (openedPassPair F Pcar (lw t₀))ᴴ ((f 0, w₂), p₁) (p, x') * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) x'
        h) * ∑ f₄, pairMerge F ts.length ⟨j, hj⟩ g₂ (p₁, f₄) * regPres F G M Pcar emb lw eI ts (f₄, w') v := by
        simp only [hE5]
    _ = ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * ∑ p₁, (∑
        q, ∑ w'', (∑ y, (pairPassPair F)ᴴ (f 0, y) (p, q) * slotPairPass (Fine.wordCar Pcar (lw t₀)) (w₂, p₁) (y,
        w'')) * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q, w'') h) * ∑ f₄, pairMerge F ts.length ⟨j, hj⟩ g₂ (p₁,
        f₄) * regPres F G M Pcar emb lw eI ts (f₄, w') v := by
        simp only [hYb]
    _ = ∑ q, ∑ y, ∑ w'', ∑ f₄, (pairPassPair F)ᴴ (f 0, y) (p, q) * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q,
        w'') h * regPres F G M Pcar emb lw eI ts (f₄, w') v * ∑ w₂, ∑ g₂, ∑ p₁, star (slotPairsPass (Fine.wordCar
        Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f, w₁)) * pairMerge F ts.length ⟨j, hj⟩ g₂ (p₁, f₄) * slotPairPass
        (Fine.wordCar Pcar (lw t₀)) (w₂, p₁) (y, w'') :=
        sum_shape3 (fun w₂ g₂ => star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w₂, g₂) (Fin.tail f,
            w₁))) (fun y q => (pairPassPair F)ᴴ (f 0, y) (p, q)) (fun w₂ p₁ y w'' => slotPairPass (Fine.wordCar Pcar
            (lw t₀)) (w₂, p₁) (y, w''))
          (fun q w'' => (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q, w'') h) (fun g₂ p₁ f₄ => pairMerge F ts.length
              ⟨j, hj⟩ g₂ (p₁, f₄)) (fun f₄ => regPres F G M Pcar emb lw eI ts (f₄, w') v)
    _ = ∑ q, ∑ y, ∑ w'', ∑ f₄, (pairPassPair F)ᴴ (f 0, y) (p, q) * (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) (q,
        w'') h * regPres F G M Pcar emb lw eI ts (f₄, w') v * ∑ g, pairMerge F ts.length ⟨j, hj⟩ (Fin.tail f) (y, g)
        * star (slotPairsPass (Fine.wordCar Pcar (lw t₀)) ts.length (w'', f₄) (g, w₁)) := by
        simp only [slotPairsMerge_apply F]

/-- **The pairs merged into the pairs of the new letters are carried by the regrouping** (induction over the new
letters): the merge of a pair into the pair at `j` is carried to the left multiplication of the word of the new letters
at the place `j` by the image of the point of the pair. -/
theorem pair_new {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (hRC : RelCross F G Pcar emb lw eI rel)
    (hP : ∀ t, (G.code t).P * rel t = rel t) :
    ∀ (ts : List τ) (j : ℕ) (hj : j < ts.length) (hj' : j < (ts.map Sum.inr).length) (t : τ)
      (ht : (ts.map Sum.inr).get ⟨j, hj'⟩ = Sum.inr t) (_hB : B t) (f : Fin ts.length → F.X false × F.X true)
      (w : Fine.wordTy Yl (regroupWord lw ts)) (p : F.X false × F.X true)
      (v : (F.toFrob.sum G M).word (ts.map Sum.inr)),
      ∑ f', pairMerge F ts.length ⟨j, hj⟩ f (p, f') * regPres F G M Pcar emb lw eI ts (f', w) v =
        ∑ z, regPres F G M Pcar emb lw eI ts (f, w) z *
          (F.toFrob.sum G M).placeMul (ts.map Sum.inr) ⟨j, hj'⟩ (Sum.inr t) ht
            (fun a => rel t ((newCodePt F G M t).symm a) p) z v
  | [], j, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero j)
  | t₀ :: ts, 0, hj, hj', t, ht, hB, f, w, p, v => by
    obtain rfl : t₀ = t := Sum.inr.inj ht
    rw [← (pairsCons t₀ ts).apply_symm_apply f, ← (regWordCons lw t₀ ts).apply_symm_apply w,
      ← (mapCons F G M t₀ ts).apply_symm_apply v]
    generalize (pairsCons t₀ ts).symm f = f₀
    generalize (regWordCons lw t₀ ts).symm w = x
    generalize (mapCons F G M t₀ ts).symm v = y
    obtain ⟨w₁, w'⟩ := x
    obtain ⟨h, v'⟩ := y
    rw [← (mapCons F G M t₀ ts).sum_comp, Fintype.sum_prod_type, ← (pairsCons t₀ ts).sum_comp,
      ← (Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).sum_comp, Fintype.sum_prod_type]
    simp only [regPres_cons_apply]
    exact pairNew_zero_step F G M Pcar emb lw eI rel hRL hP t₀ hB ts hj' ht f₀ w₁ w' p h v'
  | t₀ :: ts, j + 1, hj, hj', t, ht, hB, f, w, p, v => by
    have hjr : j < ts.length := Nat.lt_of_succ_lt_succ hj
    have hjr' : j < (ts.map (Sum.inr : τ → Bool ⊕ τ)).length := by
      rw [List.length_map]
      exact hjr
    have IH := pair_new hRL hRC hP ts j hjr hjr' t ht hB
    rw [← (pairsCons t₀ ts).apply_symm_apply f, ← (regWordCons lw t₀ ts).apply_symm_apply w,
      ← (mapCons F G M t₀ ts).apply_symm_apply v]
    generalize (pairsCons t₀ ts).symm f = f₀
    generalize (regWordCons lw t₀ ts).symm w = x
    generalize (mapCons F G M t₀ ts).symm v = y
    obtain ⟨w₁, w'⟩ := x
    obtain ⟨h, v'⟩ := y
    rw [← (mapCons F G M t₀ ts).sum_comp, Fintype.sum_prod_type, ← (pairsCons t₀ ts).sum_comp,
      ← (Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).sum_comp, Fintype.sum_prod_type]
    simp only [regPres_cons_apply]
    exact pairNew_succ_step F G M Pcar emb lw eI rel hRC hP t₀ ts j hjr hjr' hj' t ht ht IH f₀ w₁ w' p h v'

end Step

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
