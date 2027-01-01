module

public import SymPlGH.Evaluation.Odd.Record.LiftedTerm
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Evaluation.Summation.Marginal

/-!
# The term with lifts summed at prescribed labels (proof of Lemma 14.36, with Lemma 14.43)

The table of a closed text is the marginal of the lifted record on the labels of its variables. To compare two texts
part by part, the terms with lifts of a part are summed over the labellings that carry prescribed codes at some of its
coordinates (`partTerm`, the coordinates those of `Expr.encode`):

* `partTerm_comp`, `partTerm_tensor`: where the root carries no prescribed code, the summed term of a composite or of
  a tensor product is the composition or the tensor node of the summed terms of its arms;
* `partTerm_free`: with no prescribed code, the summed term is the completion of the value;
* `partTerm_coupon`, `partTerm_read`: a coupon with a prescribed list is its term at that list; a reader with a
  prescribed slot is the left extension of the reader;
* `marginal_tupleRecord_eq`: the marginal of a record on the codes at selected coordinates is the sum over the
  labellings with those codes, and `marginal_tupleRecord_linear` reads it through the summed term when the record is
  a linear reading of the term with lifts at a lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.Record.Expr (resolve sum_resolve resolve_sum compNode_sum)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

section Generic

variable {n : ℕ} {S : CouponSignature n} {G : Type} [Fintype G] {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-! ## Labellings with prescribed codes -/

/-- **A labelling carries the prescribed codes**: at every coordinate `j` with a prescribed code `x`, the code of the
labelling at `j` is `x`. -/
def PAgrees (c : ℕ → Option (Fin d)) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) : Prop :=
  ∀ j x, c j = some x → (Expr.encode code hr e ℓ)[j]? = some x

/-- The prescribed codes of the first arm of a composite or a tensor product. -/
def cArmL {u v : List (Fin n)} (f : Expr S u v) (c : ℕ → Option (Fin d)) : ℕ → Option (Fin d) :=
  fun j => if j < Expr.arity f then c (1 + j) else none

/-- The prescribed codes of the second arm of a composite or a tensor product. -/
def cArmR {u v : List (Fin n)} (f : Expr S u v) (c : ℕ → Option (Fin d)) : ℕ → Option (Fin d) :=
  fun j => c (1 + Expr.arity f + j)

omit [Fintype G] in
/-- The codes of a node with two arms at a labelling `(k, ℓf, ℓg)`. -/
theorem pAgrees_arms_iff {a : ℕ} {k : G} {ef eg : List (Fin d)} (hf : ef.length = a) (c : ℕ → Option (Fin d)) :
    (∀ j x, c j = some x → (code k :: (ef ++ eg))[j]? = some x) ↔
      ((∀ x, c 0 = some x → code k = x) ∧
        (∀ j x, (if j < a then c (1 + j) else none) = some x → ef[j]? = some x) ∧
        (∀ j x, c (1 + a + j) = some x → eg[j]? = some x)) := by
  constructor
  · intro h
    refine ⟨fun x hx => by simpa using h 0 x hx, fun j x hx => ?_, fun j x hx => ?_⟩
    · split_ifs at hx with hj
      · have := h (1 + j) x hx
        rwa [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at this
    · have := h (1 + a + j) x hx
      rwa [show 1 + a + j = (a + j) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega), show a + j - ef.length = j by omega] at this
  · rintro ⟨h0, hL, hR⟩ j x hx
    rcases j with _ | j
    · simpa using h0 x hx
    · rw [List.getElem?_cons_succ]
      by_cases hj : j < a
      · rw [List.getElem?_append_left (by omega)]
        exact hL j x (by rw [ite_eq_left_of_eq_true _ _ (eq_true hj), Nat.add_comm]; exact hx)
      · rw [List.getElem?_append_right (by omega), hf]
        exact hR (j - a) x (by rw [show 1 + a + (j - a) = j + 1 by omega]; exact hx)

omit [Fintype G] in
/-- **The codes of a composite**: at its list, and at its two arms. -/
theorem pAgrees_comp_iff (c : ℕ → Option (Fin d)) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) :
    PAgrees code hr c (Expr.comp f g) ℓ ↔ (∀ x, c 0 = some x → code ℓ.1 = x) ∧
      PAgrees code hr (cArmL f c) f ℓ.2.1 ∧ PAgrees code hr (cArmR f c) g ℓ.2.2 :=
  pAgrees_arms_iff code (Expr.length_encode code hr f ℓ.2.1) c

omit [Fintype G] in
/-- **The codes of a tensor product**: at its list, and at its two arms. -/
theorem pAgrees_tensor_iff (c : ℕ → Option (Fin d)) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (ℓ : Expr.Labels G readers (Expr.tensor f g)) :
    PAgrees code hr c (Expr.tensor f g) ℓ ↔ (∀ x, c 0 = some x → code ℓ.1 = x) ∧
      PAgrees code hr (cArmL f c) f ℓ.2.1 ∧ PAgrees code hr (cArmR f c) g ℓ.2.2 :=
  pAgrees_arms_iff code (Expr.length_encode code hr f ℓ.2.1) c

/-! ## The summed term -/

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
  (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)

/-- **The term with lifts summed at prescribed codes**: the sum of the terms with lifts at the right lift `ρ` over the
labellings that carry the codes `c`. -/
def partTerm (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    Matrix (Λ × WordIdx dim v) ((Λ × Λ) × WordIdx dim u) 𝕜 :=
  ∑ ℓ : Expr.Labels G readers e,
    if PAgrees code hr c e ℓ then Expr.liftTerm A dim σ P mat Pi readers Θ ρ e ℓ else 0

omit [DecidableEq Λ] in
theorem partTerm_resolve_zero {Y V : Type} [Fintype Y] [DecidableEq Y] (Pi' : Matrix (Λ × Λ) (Λ × Λ) 𝕜) :
    resolve Pi' (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) = 0 := by
  simp [resolve]

theorem partTerm_compNode_zero_left {Y V W : Type} [Fintype V] (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A (0 : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) X = 0 := by
  ext p q
  simp [compNode]

theorem partTerm_compNode_zero_right {Y V W : Type} [Fintype V] (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) :
    compNode A Z (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) = 0 := by
  ext p q
  simp [compNode]

theorem partTerm_tensorNodeAt_zero_left {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (PF PB : RefPassage Λ Y 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A PF PB (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) X = 0 := by
  have h0 : atUnit A (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) = 0 := by
    ext p q
    simp [atUnit]
  ext p q
  simp [tensorNodeAt, tensorConjAt, h0, leftExtend]

theorem partTerm_tensorNodeAt_zero_right {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (PF PB : RefPassage Λ Y 𝕜) (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    tensorNodeAt A PF PB Z (0 : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) = 0 := by
  have h0 : atUnit A (0 : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) = 0 := by
    ext p q
    simp [atUnit]
  ext p q
  simp [tensorNodeAt, tensorConjAt, h0, leftExtend]

/-- **The summed term of a composite** whose root carries no prescribed code is the composition node of the summed
terms of its arms. -/
theorem partTerm_comp (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    partTerm code hr A dim σ P mat Pi Θ ρ (Expr.comp f g) c =
      compNode A (partTerm code hr A dim σ P mat Pi Θ ρ g (cArmR f c))
        (partTerm code hr A dim σ P mat Pi Θ ρ f (cArmL f c)) := by
  unfold partTerm
  rw [compNode_sum]
  change ∑ ℓ : G × Expr.Labels G readers f × Expr.Labels G readers g, _ = _
  rw [Fintype.sum_prod_type]
  have hk : ∀ k : G, ∑ ℓ' : Expr.Labels G readers f × Expr.Labels G readers g,
      (if PAgrees code hr c (Expr.comp f g) (k, ℓ') then
        Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.comp f g) (k, ℓ') else 0) =
      resolve (Pi (nodeTwist σ u w ρ) k) (∑ ℓg : Expr.Labels G readers g, ∑ ℓf : Expr.Labels G readers f,
        compNode A (if PAgrees code hr (cArmR f c) g ℓg then Expr.liftTerm A dim σ P mat Pi readers Θ ρ g ℓg else 0)
          (if PAgrees code hr (cArmL f c) f ℓf then Expr.liftTerm A dim σ P mat Pi readers Θ ρ f ℓf else 0)) := by
    intro k
    rw [Fintype.sum_prod_type, Finset.sum_comm, resolve_sum]
    refine Finset.sum_congr rfl fun ℓg _ => ?_
    rw [resolve_sum]
    refine Finset.sum_congr rfl fun ℓf _ => ?_
    rw [pAgrees_comp_iff code hr c f g (k, ℓf, ℓg)]
    simp only [h0, reduceCtorEq, false_implies, implies_true, true_and]
    by_cases hf : PAgrees code hr (cArmL f c) f ℓf <;> by_cases hg : PAgrees code hr (cArmR f c) g ℓg <;>
      simp only [hf, hg, and_self, and_true, and_false, ↓reduceIte, partTerm_compNode_zero_left,
        partTerm_compNode_zero_right, partTerm_resolve_zero]
    rfl
  simp only [hk]
  rw [sum_resolve _ (complete _)]

/-- **The summed term of a tensor product** whose root carries no prescribed code is the tensor node of the summed
terms of its arms, the first arm at the left lift. -/
theorem partTerm_tensor (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    partTerm code hr A dim σ P mat Pi Θ ρ (Expr.tensor f g) c =
      (tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (partTerm code hr A dim σ P mat Pi Θ (leftLift σ v' ρ) f (cArmL f c))
          (partTerm code hr A dim σ P mat Pi Θ ρ g (cArmR f c))).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')) := by
  unfold partTerm
  rw [tensorNodeAt_sum, submatrix_finset_sum]
  change ∑ ℓ : G × Expr.Labels G readers f × Expr.Labels G readers g, _ = _
  rw [Fintype.sum_prod_type]
  have hk : ∀ k : G, ∑ ℓ' : Expr.Labels G readers f × Expr.Labels G readers g,
      (if PAgrees code hr c (Expr.tensor f g) (k, ℓ') then
        Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.tensor f g) (k, ℓ') else 0) =
      resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) k) (∑ ℓf : Expr.Labels G readers f,
        (∑ ℓg : Expr.Labels G readers g,
          tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
            (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
            (if PAgrees code hr (cArmL f c) f ℓf then
              Expr.liftTerm A dim σ P mat Pi readers Θ (leftLift σ v' ρ) f ℓf else 0)
            (if PAgrees code hr (cArmR f c) g ℓg then Expr.liftTerm A dim σ P mat Pi readers Θ ρ g ℓg else 0)).submatrix
          (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))) := by
    intro k
    rw [Fintype.sum_prod_type, resolve_sum]
    refine Finset.sum_congr rfl fun ℓf _ => ?_
    rw [submatrix_finset_sum, resolve_sum]
    refine Finset.sum_congr rfl fun ℓg _ => ?_
    rw [pAgrees_tensor_iff code hr c f g (k, ℓf, ℓg)]
    simp only [h0, reduceCtorEq, false_implies, implies_true, true_and]
    by_cases hf : PAgrees code hr (cArmL f c) f ℓf <;> by_cases hg : PAgrees code hr (cArmR f c) g ℓg <;>
      simp only [hf, hg, and_self, and_true, and_false, true_and, false_and, ↓reduceIte, partTerm_tensorNodeAt_zero_left,
        partTerm_tensorNodeAt_zero_right, Matrix.submatrix_zero, partTerm_resolve_zero, Matrix.zero_apply] <;>
      first
        | rfl
        | (ext p q; simp [resolve, Matrix.submatrix, Matrix.mul_apply])
  simp only [hk]
  rw [sum_resolve _ (complete _)]

/-- **With no prescribed code** the summed term is the completion of the value. -/
theorem partTerm_free (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) :
    partTerm code hr A dim σ P mat Pi Θ ρ e (fun _ => none) =
      completion A (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ))
        (Expr.value dim mat e) := by
  unfold partTerm
  have h : ∀ ℓ : Expr.Labels G readers e, PAgrees code hr (fun _ => none) e ℓ := fun ℓ j x hx => by cases hx
  simp only [h, ↓reduceIte]
  exact Expr.sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete ρ e

/-- **A coupon with a prescribed list** is its term with lifts at that list. -/
theorem partTerm_coupon (ρ : H) (k : Fin S.coupons) (c : ℕ → Option (Fin d)) (g : G) (h0 : c 0 = some (code g))
    (hc : ∀ j, 0 < j → c j = none) :
    partTerm code hr A dim σ P mat Pi Θ ρ (Expr.coupon k) c =
      Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon k) g := by
  unfold partTerm
  change ∑ g' : G, _ = _
  rw [Fintype.sum_eq_single g]
  · rw [if_pos]
    intro j x hx
    rcases j with _ | j
    · rw [h0] at hx
      cases hx
      rfl
    · rw [hc (j + 1) (by omega)] at hx
      cases hx
  · intro g' hg'
    rw [if_neg]
    intro ha
    have := ha 0 _ h0
    simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at this
    exact hg' (code.injective this)

/-- **A reader with a prescribed slot** and no prescribed list is the left extension of the reader at its lift. -/
theorem partTerm_read (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) (a : Fin n) (c : ℕ → Option (Fin d))
    (i : Fin (readers a)) (h0 : c 0 = none) (h1 : c 1 = some (Expr.readerLetter hr i))
    (hc : ∀ j, 1 < j → c j = none) :
    partTerm code hr A dim σ P mat Pi Θ ρ (Expr.read a) c = leftExtend A (Θ (leftLift σ [a] ρ) a i) := by
  unfold partTerm
  change ∑ ℓ : G × Fin (readers a), _ = _
  rw [Fintype.sum_prod_type]
  have hi : ∀ (g : G) (i' : Fin (readers a)),
      PAgrees code hr c (Expr.read (S := S) a) ((g, i') : Expr.Labels G readers (Expr.read (S := S) a)) ↔ i' = i := by
    intro g i'
    constructor
    · intro ha
      have := ha 1 _ h1
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Expr.readerLetter] at this
      exact Fin.castLE_injective (hr a) this
    · rintro rfl j x hx
      rcases j with _ | _ | j
      · rw [h0] at hx; cases hx
      · rw [h1] at hx; cases hx; rfl
      · rw [hc (j + 2) (by omega)] at hx; cases hx
  have hs : ∀ g : G, ∑ i' : Fin (readers a),
      (if PAgrees code hr c (Expr.read (S := S) a) ((g, i') : Expr.Labels G readers (Expr.read (S := S) a)) then
        Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.read a) (g, i') else 0) =
      resolve (Pi (nodeTwist σ [a] [a] ρ) g) (leftExtend A (Θ (leftLift σ [a] ρ) a i)) := by
    intro g
    simp only [hi]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
    rfl
  simp only [hs]
  exact sum_resolve _ (complete _) _

/-- **A coupon whose terms vanish off one list, with that list prescribed, is free**: its summed term is that of the
coupon with no prescribed code. -/
theorem partTerm_coupon_eq_free (ρ : H) (k : Fin S.coupons) (g₀ : G)
    (hz : ∀ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon k) g = 0) :
    partTerm code hr A dim σ P mat Pi Θ ρ (Expr.coupon k) (fun j => if j = 0 then some (code g₀) else none) =
      partTerm code hr A dim σ P mat Pi Θ ρ (Expr.coupon k) (fun _ => none) := by
  rw [partTerm_coupon code hr A dim σ P mat Pi Θ ρ k _ g₀ (by simp) (fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj])]
  unfold partTerm
  change _ = ∑ g : G, _
  rw [Fintype.sum_eq_single g₀]
  · have h : PAgrees code hr (fun _ => none) (Expr.coupon (S := S) k) (g₀ : Expr.Labels G readers (Expr.coupon (S := S) k)) :=
      fun j x hx => by cases hx
    rw [if_pos h]
  · intro g hg
    rw [hz g hg]
    split_ifs <;> rfl

/-! ## The marginal on the codes at selected coordinates -/

/-- The prescribed codes of a tuple on selected coordinates. -/
def selCodes {N m : ℕ} (sel : Fin m ↪ Fin N) (y : Fin m → Fin d) : ℕ → Option (Fin d) :=
  fun j => if h : ∃ i, (sel i).val = j then some (y h.choose) else none

variable {code hr} in
theorem pAgrees_selCodes_iff {N m : ℕ} {e : Expr S [] []} (hN : Expr.arity e = N) (sel : Fin m ↪ Fin N)
    (y : Fin m → Fin d) (ℓ : Expr.Labels G readers e) :
    PAgrees code hr (selCodes sel y) e ℓ ↔
      ∀ i, (Expr.encode code hr e ℓ)[(sel i).val]? = some (y i) := by
  constructor
  · intro h i
    have hx : selCodes sel y (sel i).val = some (y i) := by
      have hex : ∃ i', (sel i').val = (sel i).val := ⟨i, rfl⟩
      unfold selCodes
      rw [dif_pos hex]
      have : hex.choose = i := sel.injective (Fin.ext hex.choose_spec)
      rw [this]
    exact h _ _ hx
  · intro h j x hx
    unfold selCodes at hx
    split_ifs at hx with hex
    cases hx
    have hh := h hex.choose
    rw [hex.choose_spec] at hh
    exact hh

/-- **The marginal of a record on the codes at selected coordinates** is the sum of the record over the labellings
carrying those codes. -/
theorem marginal_tupleRecord_eq {𝕂 : Type} [AddCommMonoid 𝕂] {N m : ℕ} (e : Expr S [] []) (hN : Expr.arity e = N)
    (sel : Fin m ↪ Fin (Expr.arity e)) (F : Expr.Labels G readers e → 𝕂) (y : Fin m → Fin d) :
    marginal sel (Expr.tupleRecord code F) y =
      ∑ ℓ : Expr.Labels G readers e, if PAgrees code hr (selCodes sel y) e ℓ then F ℓ else 0 := by
  classical
  unfold marginal
  rw [Finset.sum_filter]
  have inj : Function.Injective (Expr.codeTuple code hr e) := by
    intro ℓ ℓ' h
    have h' := congrArg List.ofFn h
    rw [Expr.ofFn_codeTuple, Expr.ofFn_codeTuple] at h'
    have hl := Expr.decode_encode code hr e ℓ []
    rw [List.append_nil, h', ← List.append_nil (Expr.encode code hr e ℓ'), Expr.decode_encode] at hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    exact hl.1.symm
  have value : ∀ ℓ, Expr.tupleRecord code F (Expr.codeTuple code hr e ℓ) = F ℓ := by
    intro ℓ
    simp only [Expr.tupleRecord, Expr.ofFn_codeTuple]
    have := Expr.decode_encode code hr e ℓ []
    rw [List.append_nil] at this
    rw [this]
  have zero : ∀ t, t ∉ Set.range (Expr.codeTuple code hr e) → Expr.tupleRecord code F t = 0 := by
    intro t ht
    unfold Expr.tupleRecord
    split
    · rename_i ℓ hd
      exfalso
      apply ht
      refine ⟨ℓ, ?_⟩
      apply List.ofFn_injective
      rw [Expr.ofFn_codeTuple]
      have := Expr.eq_encode_of_decode code hr e (List.ofFn t) ℓ [] hd
      rw [List.append_nil] at this
      rw [this]
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Expr.codeTuple code hr e)))
    (fun t _ ht => by
      rw [zero t (fun ⟨z, hz⟩ => ht (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩))]
      simp)]
  rw [Finset.sum_image (fun z _ z' _ h => inj h)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [value]
  have hiff : (Expr.codeTuple code hr e ℓ ∘ sel = y) ↔ PAgrees code hr (selCodes sel y) e ℓ := by
    rw [pAgrees_selCodes_iff (hN := rfl)]
    constructor
    · intro h i
      have hi := congrFun h i
      simp only [Function.comp_apply, Expr.codeTuple] at hi
      rw [List.getElem?_eq_getElem (by rw [Expr.length_encode]; exact (sel i).isLt)]
      rw [← hi]
      rfl
    · intro h
      funext i
      have hi := h i
      rw [List.getElem?_eq_getElem (by rw [Expr.length_encode]; exact (sel i).isLt)] at hi
      simp only [Function.comp_apply, Expr.codeTuple]
      exact Option.some.inj hi
  by_cases hp : PAgrees code hr (selCodes sel y) e ℓ
  · rw [if_pos (hiff.mpr hp), if_pos hp]
  · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]

/-- **The marginal read through the summed term**: when the record is a linear reading `Ψ` of the term with lifts at
the lift `ρ`, its marginal on the codes at selected coordinates is `Ψ` of the summed term at those codes. -/
theorem marginal_tupleRecord_linear {m : ℕ} (ρ : H) (e : Expr S [] []) (sel : Fin m ↪ Fin (Expr.arity e))
    (Ψ : Matrix (Λ × WordIdx dim []) ((Λ × Λ) × WordIdx dim []) 𝕜 →ₗ[𝕜] 𝕜)
    (F : Expr.Labels G readers e → 𝕜) (hF : ∀ ℓ, F ℓ = Ψ (Expr.liftTerm A dim σ P mat Pi readers Θ ρ e ℓ))
    (y : Fin m → Fin d) :
    marginal sel (Expr.tupleRecord code F) y = Ψ (partTerm code hr A dim σ P mat Pi Θ ρ e (selCodes sel y)) := by
  rw [marginal_tupleRecord_eq code hr e rfl sel F y, partTerm, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · exact hF ℓ
  · exact (map_zero Ψ).symm

end Generic

end SymPlGH.Paper.Section14Record
