module

public import SymPlGH.Evaluation.Odd.Record.Entry

/-!
# Colours on a word of legs, and the value of an insertion

Lemma 15.7 (the vertex expansion and the edges of the expanded diagram) and Lemma 15.18 (the tree state inside the
perimeter, the arcs outside it). These are the semantic
lemmas for the expression of a connected input.

* `colours w h y`: the colours of a coordinate `y` of a word `w` all of whose letters have
  dimension `q` (`h`), as a list of `Fin q`; `colours_append` splits it along a concatenation.
* `value_insert`: the value of an expression `s` from the empty word after a map `g` inserted at
  one letter (`comp s ((id l ⊗ g) ⊗ id r)`) is the sum over the colour of that letter of the
  value of `g` times the value of `s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {dim : Fin n → ℕ} {q : ℕ}

/-- **The colours of a coordinate of a word of legs.** -/
def colours : ∀ (w : List (Fin n)), (∀ b ∈ w, dim b = q) → WordIdx dim w → List (Fin q)
  | [], _, _ => []
  | b :: w, h, y => Fin.cast (h b List.mem_cons_self) y.1 ::
      colours w (fun c hc => h c (List.mem_cons_of_mem b hc)) y.2

/-- The colours of an index of a word of legs have the length of the word. -/
theorem length_colours : ∀ (w : List (Fin n)) (h : ∀ b ∈ w, dim b = q) (y : WordIdx dim w),
    (colours w h y).length = w.length
  | [], _, _ => rfl
  | b :: w, h, y => by simp [colours, length_colours w]

/-- The colours of an index of `u ++ v` are the colours of its two parts. -/
theorem colours_append : ∀ (u v : List (Fin n)) (h : ∀ b ∈ u ++ v, dim b = q)
    (y : WordIdx dim (u ++ v)),
    colours (u ++ v) h y =
      colours u (fun b hb => h b (List.mem_append_left v hb)) (appendEquiv dim u v y).1 ++
        colours v (fun b hb => h b (List.mem_append_right u hb)) (appendEquiv dim u v y).2
  | [], v, h, y => rfl
  | b :: u, v, h, y => by
    change colours (b :: (u ++ v)) h y = _
    simp only [colours, List.cons_append, colours_append u v]
    rfl

/-- The colours of `b :: w` are the colour of the head followed by the colours of the tail. -/
theorem colours_cons (b : Fin n) (w : List (Fin n)) (h : ∀ c ∈ b :: w, dim c = q)
    (y : WordIdx dim (b :: w)) :
    colours (b :: w) h y = Fin.cast (h b List.mem_cons_self) y.1 ::
      colours w (fun c hc => h c (List.mem_cons_of_mem b hc)) y.2 := rfl

/-- Summing over the coordinates of a word of legs is summing over colour lists. -/
theorem sum_colours {K : Type} [AddCommMonoid K] : ∀ (w : List (Fin n))
    (h : ∀ b ∈ w, dim b = q) (G : List (Fin q) → K),
    ∑ y : WordIdx dim w, G (colours w h y) = ∑ f : Fin w.length → Fin q, G (List.ofFn f)
  | [], h, G => by
    simp only [colours, List.length_nil, List.ofFn_zero]
    rw [Fintype.sum_unique, Fintype.sum_unique]
  | b :: w, h, G => by
    have hb : dim b = q := h b List.mem_cons_self
    have hw : ∀ c ∈ w, dim c = q := fun c hc => h c (List.mem_cons_of_mem b hc)
    change ∑ y : Fin (dim b) × WordIdx dim w, G (colours (b :: w) h y) = _
    rw [Fintype.sum_prod_type]
    simp only [colours_cons]
    have e1 : ∀ x : Fin (dim b), ∑ y : WordIdx dim w, G (Fin.cast hb x :: colours w hw y) =
        ∑ f : Fin w.length → Fin q, G (Fin.cast hb x :: List.ofFn f) :=
      fun x => sum_colours w hw (fun cs => G (Fin.cast hb x :: cs))
    simp only [e1]
    have e2 : ∑ f : Fin (w.length + 1) → Fin q, G (List.ofFn f) =
        ∑ x : Fin q, ∑ f : Fin w.length → Fin q, G (x :: List.ofFn f) := by
      rw [← (Fin.consEquiv fun _ : Fin (w.length + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    change _ = ∑ f : Fin (w.length + 1) → Fin q, G (List.ofFn f)
    rw [e2]
    exact (finCongr hb).sum_comp (fun x => ∑ f : Fin w.length → Fin q, G (x :: List.ofFn f))

/-! ## States represented by functions of colours -/

variable {S : CouponSignature n} {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- A state `t` from the empty word is represented by `F`: its entry at every coordinate is `F`
of the colours of the coordinate. -/
def Represents {w : List (Fin n)} (t : Expr S [] w) (F : List (Fin q) → K) : Prop :=
  ∀ (h : ∀ b ∈ w, dim b = q) (y : WordIdx dim w), Expr.value dim mat t y () = F (colours w h y)

/-- A map `g` is given by `G` on colours. -/
def GivenBy {u v : List (Fin n)} (g : Expr S u v) (G : List (Fin q) → List (Fin q) → K) : Prop :=
  ∀ (hu : ∀ b ∈ u, dim b = q) (hv : ∀ b ∈ v, dim b = q) (yv : WordIdx dim v) (z : WordIdx dim u),
    Expr.value dim mat g yv z = G (colours v hv yv) (colours u hu z)

/-- The value of a map `g` inserted between `l` and `r` after a state, on colours. -/
def insertValue (l u v : ℕ) (G : List (Fin q) → List (Fin q) → K) (F : List (Fin q) → K)
    (cs : List (Fin q)) : K :=
  ∑ f : Fin u → Fin q, G ((cs.drop l).take v) (List.ofFn f) *
    F (cs.take l ++ List.ofFn f ++ cs.drop (l + v))

/-- The value of a tensor product of expressions is the product of the values of the factors. -/
theorem value_tensor_apply {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (y : WordIdx dim (v ++ v')) (z : WordIdx dim (u ++ u')) :
    Expr.value dim mat (Expr.tensor f g) y z =
      Expr.value dim mat f (appendEquiv dim v v' y).1 (appendEquiv dim u u' z).1 *
        Expr.value dim mat g (appendEquiv dim v v' y).2 (appendEquiv dim u u' z).2 := by
  simp [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

/-- Slicing `A ++ B ++ C` at the lengths of `A` and `B` recovers `A`, `B` and `C`. -/
theorem take_drop_three {α : Type} (A B C : List α) :
    ((A ++ B ++ C).drop A.length).take B.length = B ∧ (A ++ B ++ C).take A.length = A ∧
      (A ++ B ++ C).drop (A.length + B.length) = C := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.append_assoc, List.drop_append]

/-- **Inserting a map into a represented state.** -/
theorem represents_insert {l u v r : List (Fin n)} (hu : ∀ b ∈ u, dim b = q)
    (t : Expr S [] (l ++ u ++ r))
    (F : List (Fin q) → K) (ht : Represents mat t F) (g : Expr S u v)
    (G : List (Fin q) → List (Fin q) → K) (hg : GivenBy mat g G) :
    Represents mat (Expr.comp t (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r)))
      (insertValue l.length u.length v.length G F) := by
  intro h y
  have hl : ∀ b ∈ l, dim b = q := fun b hb => h b (by simp [hb])
  have hv : ∀ b ∈ v, dim b = q := fun b hb => h b (by simp [hb])
  have hr : ∀ b ∈ r, dim b = q := fun b hb => h b (by simp [hb])
  have hlu : ∀ b ∈ l ++ u, dim b = q := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact hl b hb
    · exact hu b hb
  have hlur : ∀ b ∈ l ++ u ++ r, dim b = q := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact hlu b hb
    · exact hr b hb
  change (Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r)) *
    Expr.value dim mat t) y () = _
  rw [Matrix.mul_apply, ← (appendEquiv dim (l ++ u) r).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv dim l u).symm.sum_comp, Fintype.sum_prod_type]
  simp only [value_tensor_apply, Equiv.apply_symm_apply, ht hlur]
  simp only [Expr.value, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul]
  set p := appendEquiv dim (l ++ v) r y
  rw [Fintype.sum_eq_single (appendEquiv dim l v p.1).1 (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ]
  simp only [colours_append, Equiv.apply_symm_apply]
  have e3 := take_drop_three (colours l hl (appendEquiv dim l v p.1).1)
    (colours v hv (appendEquiv dim l v p.1).2) (colours r hr p.2)
  simp only [length_colours] at e3
  rw [insertValue, e3.1, e3.2.1, e3.2.2]
  simp only [hg hu hv]
  exact sum_colours u hu (fun cs => G (colours v hv (appendEquiv dim l v p.1).2) cs *
    F (colours l hl (appendEquiv dim l v p.1).1 ++ cs ++ colours r hr p.2))

/-! ## Recasting along equal words -/

/-- A dependent conditional with a true condition is its first branch. -/
theorem dite_of_pos {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h :=
  dif_pos h

/-- A dependent conditional with a false condition is its second branch. -/
theorem dite_of_neg {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h :=
  dif_neg h

/-- A conditional with a true condition is its first branch. -/
theorem ite_of_pos {α : Sort*} {c : Prop} [Decidable c] {t e : α} (h : c) : ite c t e = t :=
  if_pos h

/-- A conditional with a false condition is its second branch. -/
theorem ite_of_neg {α : Sort*} {c : Prop} [Decidable c] {t e : α} (h : ¬c) : ite c t e = e :=
  if_neg h

/-- A state recast along an equality of words. -/
def recast {w w' : List (Fin n)} (e : w = w') (t : Expr S [] w) : Expr S [] w' := e ▸ t

/-- A closing map recast along an equality of words. -/
def recastDom {w w' : List (Fin n)} (e : w = w') (c : Expr S w []) : Expr S w' [] := e ▸ c

/-- A coupon with its input word recast. -/
def couponAt (k : Fin S.coupons) {u : List (Fin n)} (e : S.input k = u) : Expr S u (S.output k) :=
  e ▸ Expr.coupon k

/-- A closing coupon with its output word recast. -/
def capAt (k : Fin S.coupons) (e : S.output k = []) : Expr S (S.input k) [] :=
  e ▸ Expr.coupon k

/-- Representation by a function is preserved by recasting the tree state. -/
theorem represents_recast {w w' : List (Fin n)} (e : w = w') {t : Expr S [] w}
    {F : List (Fin q) → K} (ht : Represents mat t F) : Represents mat (recast e t) F := by
  subst e
  exact ht

/-- Representation is preserved by functions agreeing on colour lists of the right length. -/
theorem represents_congr {w : List (Fin n)} {t : Expr S [] w} {F F' : List (Fin q) → K}
    (ht : Represents mat t F) (hF : ∀ cs : List (Fin q), cs.length = w.length → F cs = F' cs) :
    Represents mat t F' := by
  intro h y
  rw [ht h y, hF _ (length_colours w h y)]

/-- A coupon given by `G` stays given by `G` when placed at its input. -/
theorem givenBy_couponAt (k : Fin S.coupons) {u : List (Fin n)} (e : S.input k = u)
    {G : List (Fin q) → List (Fin q) → K} (hg : GivenBy mat (Expr.coupon k) G) :
    GivenBy mat (couponAt k e) G := by
  subst e
  exact hg

/-- A map given by `G` stays given by `G` after casting its codomain. -/
theorem givenBy_castCod {u v v' : List (Fin n)} (e : v = v') (g : Expr S u v)
    {G : List (Fin q) → List (Fin q) → K} (hg : GivenBy mat g G) :
    GivenBy mat (e ▸ g : Expr S u v') G := by
  subst e
  exact hg

/-- A coupon given by `G` stays given by `G` when used as a cap. -/
theorem givenBy_capAt (k : Fin S.coupons) (e : S.output k = [])
    {G : List (Fin q) → List (Fin q) → K} (hg : GivenBy mat (Expr.coupon k) G) :
    GivenBy mat (capAt k e) G := by
  unfold capAt
  exact givenBy_castCod mat e (Expr.coupon k) hg

/-- Recasting the domain of a cap system gives a cap system. -/
theorem isCapSystem_recastDom {w w' : List (Fin n)} (e : w = w') {c : Expr S w []}
    (hc : IsCapSystem c) : IsCapSystem (recastDom e c) := by
  subst e
  exact hc

/-- Composing a tree state with a recast cap system has the value of the recast composite. -/
theorem value_comp_recastDom {w w' : List (Fin n)} (e : w = w') (t : Expr S [] w')
    (c : Expr S w []) :
    Expr.value dim mat (Expr.comp t (recastDom e c)) =
      Expr.value dim mat (Expr.comp (recast e.symm t) c) := by
  subst e
  rfl

/-- A map from the empty word given by `G` represents the function `G cs []`. -/
theorem represents_state {u v : List (Fin n)} (e : u = []) (g : Expr S u v)
    {G : List (Fin q) → List (Fin q) → K} (hg : GivenBy mat g G) :
    Represents mat (e ▸ g : Expr S [] v) (fun cs => G cs []) := by
  subst e
  intro h y
  exact hg (by simp) h y ()

/-- Composing a closed expression with the identity of the empty word keeps its value. -/
theorem value_comp_id_nil (t : Expr S [] []) :
    Expr.value dim mat (Expr.comp t (Expr.id [])) () () = Expr.value dim mat t () () := by
  simp [Expr.value]

/-- The value of a composite of three expressions does not depend on the bracketing. -/
theorem value_comp_comp {u v w : List (Fin n)} (t : Expr S [] u) (X : Expr S u v)
    (c : Expr S v w) :
    Expr.value dim mat (Expr.comp t (Expr.comp X c)) =
      Expr.value dim mat (Expr.comp (Expr.comp t X) c) := by
  simp only [Expr.value, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Record
