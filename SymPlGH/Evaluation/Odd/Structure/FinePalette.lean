module

public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Evaluation.Odd.Structure.MixedEntrance

/-!
# The fine palette of a support pair (Lemma 15.16)

Lemma 15.16: `E_0` is the algebra of the functions on `S` in `A_R`, `Y` the range of the mask on
`V_(R,-1)`, and `D_w : E_0 → Y` the neutral action on `w`, whose adjoint `D_w^*` is the neutral action
of the conjugate state, actual by Lemma 15.8; the same holds on the other shore with the field
`U w` on `T`; the negative incidences are bundles of `N − 1` edges (Section 6).

The library gadgets of Lemma 15.16 are stated at a palette with one common modulus, a marked mirror
closed under conjugation of the fields, and a conjugation of the coefficient field. At a support
pair `(S, T, w)` they are read at the fine palette: its right fields are the actual mask `1_S`
(grade `0`), the flat field of grade `−1` and its conjugate (grade `+1`), its left fields the same
for `T`, all placed by original unaries of the support pair (Lemma 15.8); both moduli are `N`, the
grades `0, N − 1, 1`. The mirror fixes the masks and exchanges each field with its conjugate. Every
gadget of the fine palette is legal for the original palette (`rays_regraded_subset`,
`PlacedUnaryPalette.rays_subset_original`), so finite raw type passes to it.

* `ResiduePalette.regraded`, `ResidueBoundaryGadget.rays_regraded_subset`: moduli raised to a
  common multiple `N` with new grades congruent to the old ones.
* `SelectedUnary.exists_flatPair`: a selected unary of grade `±1` with finite one-port rays gives
  placed fields of grades `−1` and `+1`, conjugate to each other, the first zero off the support
  and unimodular on it.
* `OddSupportPair.FlatPalette`, `OddSupportPair.nonempty_flatPalette`: the source vector, the masks and
  the flat fields of a support pair, placed by original unaries, and their placed palette
  `FlatPalette.palette` with the grades `threeGrades` and the mirror `threeSwap`.
* `OddSupportPair.exists_supportFinePalette`: at a support pair of a palette whose field has a
  conjugation and the square roots of `0, …, q`, the fine palette (`SupportFinePalette`).
* `OddSupportPair.exists_supportFinePalette_of_cyclic`, `OddSupportPair.exists_fineFamily_of_cyclic`:
  the same at a cyclic datum with finite raw type, and the fine family of Lemma 15.16 there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

section Regraded

variable {l r : ℕ} {P : Presentation l r}

/-- Both moduli raised to a common multiple `N`, with new grades below `N`. -/
def ResiduePalette.regraded (_R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (left_grade : Fin P.leftFields.length → ℕ) (right_grade : Fin P.rightFields.length → ℕ)
    (leftLt : ∀ m, left_grade m < N) (rightLt : ∀ m, right_grade m < N) : ResiduePalette P where
  leftOrder := N
  rightOrder := N
  leftPositive := positive
  rightPositive := positive
  left_grade := left_grade
  right_grade := right_grade
  leftGrade_lt := leftLt
  rightGrade_lt := rightLt

theorem regraded_law {A : Type*} (new old : A → ℕ) (marks : List A) {order N : ℕ}
    (divides : order ∣ N) (same : ∀ a, (new a : ZMod order) = old a) (degree : ℕ)
    (law : (marks.map new).sum % N = degree % N) :
    (marks.map old).sum % order = degree % order := by
  rw [← ZMod.natCast_eq_natCast_iff'] at law ⊢
  have mapped := congrArg (ZMod.castHom divides (ZMod order)) law
  rw [map_natCast, map_natCast] at mapped
  rw [← mapped, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => (same a).symm)

/-- Every gadget legal at the regraded palette is legal at the original one. -/
theorem ResidueBoundaryGadget.rays_regraded_subset (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (left_grade : Fin P.leftFields.length → ℕ) (right_grade : Fin P.rightFields.length → ℕ)
    (leftLt : ∀ m, left_grade m < N) (rightLt : ∀ m, right_grade m < N)
    (leftSame : ∀ m, (left_grade m : ZMod R.leftOrder) = R.left_grade m)
    (rightSame : ∀ m, (right_grade m : ZMod R.rightOrder) = R.right_grade m)
    {n : ℕ} (word : Fin n → Bool) :
    ResidueBoundaryGadget.rays (R.regraded N positive left_grade right_grade leftLt rightLt) word ⊆
      ResidueBoundaryGadget.rays R word := by
  rintro ray ⟨G, live, rfl⟩
  refine ⟨⟨G.input, G.ports, G.typed, G.ordered, ⟨fun v off => ?_, fun v off => ?_⟩⟩, live, rfl⟩
  · exact regraded_law left_grade R.left_grade _ leftDivides leftSame _ (G.legal.1 v off)
  · exact regraded_law right_grade R.right_grade _ rightDivides rightSame _ (G.legal.2 v off)

/-- A gadget of the regraded palette is a gadget of the original palette, with the same graph,
ports and marks. -/
def ResidueBoundaryGadget.ofRegraded (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (left_grade : Fin P.leftFields.length → ℕ) (right_grade : Fin P.rightFields.length → ℕ)
    (leftLt : ∀ m, left_grade m < N) (rightLt : ∀ m, right_grade m < N)
    (leftSame : ∀ m, (left_grade m : ZMod R.leftOrder) = R.left_grade m)
    (rightSame : ∀ m, (right_grade m : ZMod R.rightOrder) = R.right_grade m)
    {n : ℕ} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget (R.regraded N positive left_grade right_grade leftLt rightLt) word) :
    ResidueBoundaryGadget R word :=
  ⟨G.input, G.ports, G.typed, G.ordered,
    ⟨fun v off => regraded_law left_grade R.left_grade _ leftDivides leftSame _ (G.legal.1 v off),
      fun v off => regraded_law right_grade R.right_grade _ rightDivides rightSame _ (G.legal.2 v off)⟩⟩

private theorem cast_sum_regraded {A : Type*} (new old : A → ℕ) (marks : List A) {order : ℕ}
    (same : ∀ a, (new a : ZMod order) = old a) :
    (((marks.map new).sum : ℕ) : ZMod order) = (((marks.map old).sum : ℕ) : ZMod order) := by
  rw [Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a _ => same a)

private theorem castHom_current {order N : ℕ} (divides : order ∣ N) (d s s' : ℕ)
    (same : (s' : ZMod order) = s) :
    (d : ZMod order) - (s : ZMod order) = ZMod.castHom divides (ZMod order) ((d : ZMod N) - (s' : ZMod N)) := by
  rw [map_sub, map_natCast, map_natCast, same]

theorem castHom_add_zero {order N : ℕ} (divides : order ∣ N) (x y : ZMod N) (zero : x + y = 0) :
    ZMod.castHom divides (ZMod order) x + ZMod.castHom divides (ZMod order) y = 0 := by
  rw [← map_add, zero, map_zero]

theorem castHom_sub_zero {order N : ℕ} (divides : order ∣ N) (x y : ZMod N) (zero : x - y = 0) :
    ZMod.castHom divides (ZMod order) x - ZMod.castHom divides (ZMod order) y = 0 := by
  rw [← map_sub, zero, map_zero]

/-- The port currents of a gadget read at the original palette are those at the regraded palette,
reduced modulo the original moduli. -/
theorem ResidueBoundaryGadget.portCurrent_ofRegraded (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (left_grade : Fin P.leftFields.length → ℕ) (right_grade : Fin P.rightFields.length → ℕ)
    (leftLt : ∀ m, left_grade m < N) (rightLt : ∀ m, right_grade m < N)
    (leftSame : ∀ m, (left_grade m : ZMod R.leftOrder) = R.left_grade m)
    (rightSame : ∀ m, (right_grade m : ZMod R.rightOrder) = R.right_grade m)
    {n : ℕ} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget (R.regraded N positive left_grade right_grade leftLt rightLt) word)
    (i : Fin n) :
    (ResidueBoundaryGadget.ofRegraded R N positive leftDivides rightDivides left_grade right_grade leftLt
      rightLt leftSame rightSame G).portCurrent i =
      (ZMod.castHom leftDivides (ZMod R.leftOrder) (G.portCurrent i).1,
        ZMod.castHom rightDivides (ZMod R.rightOrder) (G.portCurrent i).2) := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
  apply Prod.ext
  · exact castHom_current leftDivides _ _ _ (cast_sum_regraded left_grade R.left_grade _ leftSame)
  · exact castHom_current rightDivides _ _ _ (cast_sum_regraded right_grade R.right_grade _ rightSame)

/-- A placed operator of the regraded palette read at the original palette, with its port currents
reduced modulo the original moduli and the same table. -/
def MarkedRectangularOperator.ofRegraded (R : ResiduePalette P) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (left_grade : Fin P.leftFields.length → ℕ) (right_grade : Fin P.rightFields.length → ℕ)
    (leftLt : ∀ m, left_grade m < N) (rightLt : ∀ m, right_grade m < N)
    (leftSame : ∀ m, (left_grade m : ZMod R.leftOrder) = R.left_grade m)
    (rightSame : ∀ m, (right_grade m : ZMod R.rightOrder) = R.right_grade m)
    {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (R.regraded N positive left_grade right_grade leftLt rightLt).PortCurrent}
    {p' : Fin b → (R.regraded N positive left_grade right_grade leftLt rightLt).PortCurrent}
    (G : MarkedRectangularOperator (R.regraded N positive left_grade right_grade leftLt rightLt) u v p p') :
    MarkedRectangularOperator R u v
      (fun i => (ZMod.castHom leftDivides (ZMod R.leftOrder) (p i).1,
        ZMod.castHom rightDivides (ZMod R.rightOrder) (p i).2))
      (fun i => (ZMod.castHom leftDivides (ZMod R.leftOrder) (p' i).1,
        ZMod.castHom rightDivides (ZMod R.rightOrder) (p' i).2)) where
  gadget := ResidueBoundaryGadget.ofRegraded R N positive leftDivides rightDivides left_grade right_grade
    leftLt rightLt leftSame rightSame G.gadget
  entry i := by
    have key := G.entry i
    rw [ResidueBoundaryGadget.portCurrent_ofRegraded]
    unfold ResiduePalette.CurrentNeutral at key ⊢
    split_ifs at key ⊢
    · exact castHom_add_zero rightDivides _ _ key
    · exact castHom_add_zero leftDivides _ _ key
  exit i := by
    have key := G.exit i
    rw [ResidueBoundaryGadget.portCurrent_ofRegraded]
    unfold ResiduePalette.CurrentNeutral at key ⊢
    split_ifs at key ⊢
    · exact castHom_sub_zero rightDivides _ _ key
    · exact castHom_sub_zero leftDivides _ _ key

end Regraded

section Labels

variable {l r : ℕ} {P : Presentation l r}

/-- The grade of `ZMod n` as an element of `Fin n`. -/
def gradeFin {n : ℕ} (positive : 0 < n) (g : ZMod n) : Fin n :=
  haveI : NeZero n := ⟨positive.ne'⟩
  ⟨g.val, ZMod.val_lt g⟩

/-- Casting the representative of a grade returns the grade. -/
theorem gradeFin_cast {n : ℕ} (positive : 0 < n) (g : ZMod n) :
    (((gradeFin positive g).val : ℕ) : ZMod n) = g := by
  have : NeZero n := ⟨positive.ne'⟩
  exact ZMod.natCast_zmod_val g

/-- A placed field with its grade and table rewritten along equations. -/
def PlacedUnaryField.recast {B : ResiduePalette P} {side : Bool} {g g' : ZMod (B.shoreOrder side)}
    {t t' : Colour l r side → P.field.K} (hg : g = g') (ht : t = t') (A : PlacedUnaryField B side g t) :
    PlacedUnaryField B side g' t' :=
  hg ▸ ht ▸ A

/-- A right field of a palette, placed at an isolated root carrying its one label. -/
def rightLabelPlacement (B : ResiduePalette P) (m : Fin P.rightFields.length) :
    PlacedUnaryField B true ((B.right_grade m : ℕ) : ZMod (B.shoreOrder true))
      (P.rightFields.get m ∘ rightUnaryIndex) := by
  let F := PlacedUnaryField.ofWord B true [m]
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    rfl
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · cases typed
    · congr 1
      refine (shoreWordValue_right [m] b).trans ?_
      show _ = P.rightFields.get m b
      rw [gradedProductTable_apply]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- A left field of a palette, placed at an isolated root carrying its one label. -/
def leftLabelPlacement (B : ResiduePalette P) (m : Fin P.leftFields.length) :
    PlacedUnaryField B false ((B.left_grade m : ℕ) : ZMod (B.shoreOrder false))
      (P.leftFields.get m ∘ leftUnaryIndex) := by
  let F := PlacedUnaryField.ofWord B false [m]
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    rfl
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · congr 1
      refine (shoreWordValue_left [m] a).trans ?_
      show _ = P.leftFields.get m a
      rw [gradedProductTable_apply]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    · cases typed

end Labels

namespace SelectedUnary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- **The flat field of a right unary against the source vector of the pair** (for Lemma 13.12): the
flat pair of `exists_flatPair`, chosen by the case of the source vector `w` (the conjugate of the right
unary when its grade is `−1`, the right unary when its grade is `1`); then the flat field of grade `−1`
is, up to a nonzero scalar, the conjugate of `w`. -/
theorem exists_flatPair_seed {r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (U : SelectedUnary R true) (resources : U.FlatSupportResources) (w : Fin r → ℂ)
    (hcase : (U.grade = -1 ∧ ∀ j,
        w j = star (P.field.complexEmbedding (U.gadget.tensor (fun _ => Sum.inr j)))) ∨
      (U.grade = 1 ∧ ∀ j, w j = P.field.complexEmbedding (U.gadget.tensor (fun _ => Sum.inr j)))) :
    ∃ f g : Colour l r true → P.field.K,
      Nonempty (PlacedUnaryField R true (-1) f) ∧ Nonempty (PlacedUnaryField R true 1 g) ∧
      (∀ x, U.gadget.tensor (fun _ => x.val) = 0 → f x = 0) ∧
      (∀ x, U.gadget.tensor (fun _ => x.val) ≠ 0 →
        star (P.field.complexEmbedding (f x)) * P.field.complexEmbedding (f x) = 1) ∧
      (∀ x, P.field.complexEmbedding (g x) = star (P.field.complexEmbedding (f x))) ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, P.field.complexEmbedding (f ⟨.inr j, rfl⟩) = κ * star (w j) := by
  let e := P.field.complexEmbedding
  have off (x : Colour l r true) (zero : U.gadget.tensor (fun _ => x.val) = 0) : U.normalized x = 0 := by
    change U.gadget.tensor (fun _ => x.val) / _ = 0
    rw [zero, zero_div]
  have unit (x : Colour l r true) (live : U.gadget.tensor (fun _ => x.val) ≠ 0) :
      star (e (U.normalized x)) * e (U.normalized x) = 1 := by
    have norm : ‖e (U.normalized x)‖ = 1 := by simpa [live] using resources.norm x
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm, one_pow,
      Complex.ofReal_one]
  have base : e (U.gadget.tensor (fun _ => U.base.val)) ≠ 0 := (map_ne_zero e).mpr U.live
  have read (j : Fin r) : e (U.normalized ⟨.inr j, rfl⟩) =
      (e (U.gadget.tensor (fun _ => U.base.val)))⁻¹ * e (U.gadget.tensor (fun _ => Sum.inr j)) := by
    change e (U.gadget.tensor (fun _ => Sum.inr j) / U.gadget.tensor (fun _ => U.base.val)) = _
    rw [map_div₀, div_eq_inv_mul]
  obtain ⟨A⟩ := resources.opposite
  rcases hcase with ⟨minus, hw⟩ | ⟨plus, hw⟩
  · have up : -U.grade = 1 := by rw [minus, neg_neg]
    refine ⟨U.normalized, fun x => (U.normalized x)⁻¹, ⟨minus ▸ U.placement⟩, ⟨up ▸ A⟩, off, unit,
      resources.conjugate, (e (U.gadget.tensor (fun _ => U.base.val)))⁻¹, inv_ne_zero base,
      fun j => ?_⟩
    rw [read, hw, star_star]
  · have down : -U.grade = -1 := by rw [plus]
    refine ⟨fun x => (U.normalized x)⁻¹, U.normalized, ⟨down ▸ A⟩, ⟨plus ▸ U.placement⟩,
      fun x zero => show (U.normalized x)⁻¹ = 0 by rw [off x zero, _root_.inv_zero],
      fun x live => ?_, fun x => ?_, (star (e (U.gadget.tensor (fun _ => U.base.val))))⁻¹,
      inv_ne_zero (star_ne_zero.mpr base), fun j => ?_⟩
    · change star (e (U.normalized x)⁻¹) * e (U.normalized x)⁻¹ = 1
      rw [resources.conjugate, star_star, mul_comm]
      exact unit x live
    · change e (U.normalized x) = star (e (U.normalized x)⁻¹)
      rw [resources.conjugate, star_star]
    · change e (U.normalized ⟨.inr j, rfl⟩)⁻¹ = _
      rw [resources.conjugate, read, hw, star_mul', star_inv₀]

/-- **The flat field of a left unary against a vector of the pair** (for Lemma 13.12): the flat pair of
`exists_flatPair`, chosen by the case of the vector `v` (a multiple of the conjugate of the left unary when its
grade is `1`, the left unary when its grade is `−1`); then the flat field of grade `−1` is, up to a nonzero scalar,
`v` itself. -/
theorem exists_flatPair_seed_left {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (U : SelectedUnary R false) (resources : U.FlatSupportResources) (v : Fin l → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hcase : (U.grade = 1 ∧ ∀ j,
        v j = c * star (P.field.complexEmbedding (U.gadget.tensor (fun _ => Sum.inl j)))) ∨
      (U.grade = -1 ∧ ∀ j, v j = P.field.complexEmbedding (U.gadget.tensor (fun _ => Sum.inl j)))) :
    ∃ f g : Colour l r false → P.field.K,
      Nonempty (PlacedUnaryField R false (-1) f) ∧ Nonempty (PlacedUnaryField R false 1 g) ∧
      (∀ x, U.gadget.tensor (fun _ => x.val) = 0 → f x = 0) ∧
      (∀ x, U.gadget.tensor (fun _ => x.val) ≠ 0 →
        star (P.field.complexEmbedding (f x)) * P.field.complexEmbedding (f x) = 1) ∧
      (∀ x, P.field.complexEmbedding (g x) = star (P.field.complexEmbedding (f x))) ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, P.field.complexEmbedding (f ⟨.inl j, rfl⟩) = κ * v j := by
  let e := P.field.complexEmbedding
  have off (x : Colour l r false) (zero : U.gadget.tensor (fun _ => x.val) = 0) : U.normalized x = 0 := by
    change U.gadget.tensor (fun _ => x.val) / _ = 0
    rw [zero, zero_div]
  have unit (x : Colour l r false) (live : U.gadget.tensor (fun _ => x.val) ≠ 0) :
      star (e (U.normalized x)) * e (U.normalized x) = 1 := by
    have norm : ‖e (U.normalized x)‖ = 1 := by simpa [live] using resources.norm x
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm, one_pow,
      Complex.ofReal_one]
  have base : e (U.gadget.tensor (fun _ => U.base.val)) ≠ 0 := (map_ne_zero e).mpr U.live
  have read (j : Fin l) : e (U.normalized ⟨.inl j, rfl⟩) =
      (e (U.gadget.tensor (fun _ => U.base.val)))⁻¹ * e (U.gadget.tensor (fun _ => Sum.inl j)) := by
    change e (U.gadget.tensor (fun _ => Sum.inl j) / U.gadget.tensor (fun _ => U.base.val)) = _
    rw [map_div₀, div_eq_inv_mul]
  obtain ⟨A⟩ := resources.opposite
  rcases hcase with ⟨plus, hv⟩ | ⟨minus, hv⟩
  · have down : -U.grade = -1 := by rw [plus]
    refine ⟨fun x => (U.normalized x)⁻¹, U.normalized, ⟨down ▸ A⟩, ⟨plus ▸ U.placement⟩,
      fun x zero => show (U.normalized x)⁻¹ = 0 by rw [off x zero, _root_.inv_zero],
      fun x live => ?_, fun x => ?_, (star (e (U.gadget.tensor (fun _ => U.base.val))))⁻¹ * c⁻¹,
      mul_ne_zero (inv_ne_zero (star_ne_zero.mpr base)) (inv_ne_zero hc), fun j => ?_⟩
    · change star (e (U.normalized x)⁻¹) * e (U.normalized x)⁻¹ = 1
      rw [resources.conjugate, star_star, mul_comm]
      exact unit x live
    · change e (U.normalized x) = star (e (U.normalized x)⁻¹)
      rw [resources.conjugate, star_star]
    · change e (U.normalized ⟨.inl j, rfl⟩)⁻¹ = _
      rw [resources.conjugate, read, star_mul', star_inv₀, hv, mul_assoc, ← mul_assoc c⁻¹,
        inv_mul_cancel₀ hc, one_mul]
  · have up : -U.grade = 1 := by rw [minus, neg_neg]
    refine ⟨U.normalized, fun x => (U.normalized x)⁻¹, ⟨minus ▸ U.placement⟩, ⟨up ▸ A⟩, off, unit,
      resources.conjugate, (e (U.gadget.tensor (fun _ => U.base.val)))⁻¹, inv_ne_zero base,
      fun j => ?_⟩
    rw [read, hv]

end SelectedUnary

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

private theorem right_comp (f : Colour q q true → P.field.K) :
    (fun j => f ⟨.inr j, rfl⟩) ∘ rightUnaryIndex = f := by
  funext x
  rcases x with ⟨a | b, typed⟩
  · cases typed
  · rfl

private theorem left_comp (f : Colour q q false → P.field.K) :
    (fun j => f ⟨.inl j, rfl⟩) ∘ leftUnaryIndex = f := by
  funext x
  rcases x with ⟨a | b, typed⟩
  · rfl
  · cases typed

private theorem mem_leftSupport (pair : OddSupportPair R) (j : Fin q) :
    j ∈ pair.leftSupport ↔ pair.left.gadget.tensor (fun _ => .inl j) ≠ 0 := by
  have read := pair.left.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inl j)
  change pair.left.swapShores.gadget.tensor (fun _ => Sum.inr j) = _ at read
  simp only [OddSupportPair.leftSupport, SelectedUnary.rightSupport, Finset.mem_filter,
    Finset.mem_univ, true_and, read]
  exact Iff.rfl

private theorem mem_rightSupport (pair : OddSupportPair R) (j : Fin q) :
    j ∈ pair.rightSupport ↔ pair.right.gadget.tensor (fun _ => .inr j) ≠ 0 := by
  simp only [OddSupportPair.rightSupport, SelectedUnary.rightSupport, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The grades `0, N − 1, 1` below `N` of the mask and the two flat fields of a fine palette. -/
def threeGrades (N : ℕ) : Fin 3 → ℕ := ![0, N - 1, 1 % N]

/-- The three grades are below `N`. -/
theorem threeGrades_lt {N : ℕ} (positive : 0 < N) (m : Fin 3) : threeGrades N m < N := by
  fin_cases m
  · exact positive
  · exact Nat.sub_lt positive Nat.one_pos
  · exact Nat.mod_lt _ positive

/-- The mirror of the mask and the two flat fields: the mask fixed, the flat fields exchanged. -/
def threeSwap : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The swap of the three grades negates them. -/
theorem threeSwap_grade {N : ℕ} (positive : 0 < N) (m : Fin 3) :
    ((threeGrades N (threeSwap m) : ℕ) : ZMod N) = -((threeGrades N m : ℕ) : ZMod N) := by
  have pred : ((N - 1 : ℕ) : ZMod N) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt positive), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have one : ((1 % N : ℕ) : ZMod N) = 1 := by rw [ZMod.natCast_mod, Nat.cast_one]
  fin_cases m
  · simp [threeGrades, threeSwap]
  · change ((1 % N : ℕ) : ZMod N) = -((N - 1 : ℕ) : ZMod N)
    rw [one, pred, neg_neg]
  · change ((N - 1 : ℕ) : ZMod N) = -((1 % N : ℕ) : ZMod N)
    rw [one, pred]

/-- The three new grades agree modulo the old order with the old grades `0, -1, 1`. -/
theorem threeGrades_same {N order : ℕ} (divides : order ∣ N) (positive : 0 < N)
    (old : Fin 3 → ℕ) (zero : (old 0 : ZMod order) = 0) (minus : (old 1 : ZMod order) = -1)
    (plus : (old 2 : ZMod order) = 1) (m : Fin 3) :
    ((threeGrades N m : ℕ) : ZMod order) = old m := by
  have vanish : (N : ZMod order) = 0 := (ZMod.natCast_eq_zero_iff N order).mpr divides
  fin_cases m
  · change ((0 : ℕ) : ZMod order) = old 0
    rw [zero, Nat.cast_zero]
  · change ((N - 1 : ℕ) : ZMod order) = old 1
    rw [minus, Nat.cast_sub (Nat.one_le_of_lt positive), vanish, Nat.cast_one, zero_sub]
  · change ((1 % N : ℕ) : ZMod order) = old 2
    rw [plus, ← ZMod.natCast_mod (1 % N) order, Nat.mod_mod_of_dvd 1 divides, ZMod.natCast_mod, Nat.cast_one]

/-- **The masks and the flat fields of a support pair, placed by original unaries** (for
Lemma 13.12): the source vector `w₀` of the pair (`exists_sourceSupport_case`), on the right the mask of the
support and the flat field of grade `−1` with its conjugate of grade `1`, zero off the support, unimodular on
it and a multiple of the conjugate of `w₀`, and on the left the same with a multiple of `H w₀`. -/
structure OddSupportPair.FlatPalette (pair : OddSupportPair R) where
  /-- The source vector of the pair. -/
  source : Fin q → ℂ
  source_ne : source ≠ 0
  source_right : ∀ a, source a ≠ 0 ↔ a ∈ pair.rightSupport
  source_left : ∀ b, (core P *ᵥ source) b ≠ 0 ↔ b ∈ pair.leftSupport
  /-- The right flat field of grade `−1`. -/
  flatR : Fin q → P.field.K
  /-- The right flat field of grade `1`, the conjugate of `flatR`. -/
  coflatR : Fin q → P.field.K
  /-- The left flat field of grade `−1`. -/
  flatL : Fin q → P.field.K
  /-- The left flat field of grade `1`, the conjugate of `flatL`. -/
  coflatL : Fin q → P.field.K
  maskR : PlacedUnaryField R true 0 (pair.right.rightMaskTable ∘ rightUnaryIndex)
  maskL : PlacedUnaryField R false 0 (pair.leftMaskTable ∘ leftUnaryIndex)
  placeFlatR : PlacedUnaryField R true (-1) (flatR ∘ rightUnaryIndex)
  placeCoflatR : PlacedUnaryField R true 1 (coflatR ∘ rightUnaryIndex)
  placeFlatL : PlacedUnaryField R false (-1) (flatL ∘ leftUnaryIndex)
  placeCoflatL : PlacedUnaryField R false 1 (coflatL ∘ leftUnaryIndex)
  conjR : ∀ b, P.field.complexEmbedding (coflatR b) = star (P.field.complexEmbedding (flatR b))
  conjL : ∀ a, P.field.complexEmbedding (coflatL a) = star (P.field.complexEmbedding (flatL a))
  offR : ∀ a, a ∉ pair.rightSupport → flatR a = 0
  unitR : ∀ a ∈ pair.rightSupport,
    star (P.field.complexEmbedding (flatR a)) * P.field.complexEmbedding (flatR a) = 1
  offL : ∀ a, a ∉ pair.leftSupport → flatL a = 0
  unitL : ∀ a ∈ pair.leftSupport,
    star (P.field.complexEmbedding (flatL a)) * P.field.complexEmbedding (flatL a) = 1
  seedR : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, P.field.complexEmbedding (flatR j) = κ * star (source j)
  seedL : ∃ κL : ℂ, κL ≠ 0 ∧ ∀ j, P.field.complexEmbedding (flatL j) = κL * (core P *ᵥ source) j

namespace OddSupportPair.FlatPalette

variable {pair : OddSupportPair R} (F : pair.FlatPalette)

/-- **The placed palette of the mask and the two flat fields** on each shore, at the grades `0, −1, 1`. -/
def palette : PlacedUnaryPalette R where
  leftFields := [pair.leftMaskTable, F.flatL, F.coflatL]
  rightFields := [pair.right.rightMaskTable, F.flatR, F.coflatR]
  left_grade := ![gradeFin R.leftPositive 0, gradeFin R.leftPositive (-1), gradeFin R.leftPositive 1]
  right_grade := ![gradeFin R.rightPositive 0, gradeFin R.rightPositive (-1), gradeFin R.rightPositive 1]
  leftPlacement := fun
    | ⟨0, _⟩ => PlacedUnaryField.recast (gradeFin_cast R.leftPositive 0).symm rfl F.maskL
    | ⟨1, _⟩ => PlacedUnaryField.recast (gradeFin_cast R.leftPositive (-1)).symm rfl F.placeFlatL
    | ⟨2, _⟩ => PlacedUnaryField.recast (gradeFin_cast R.leftPositive 1).symm rfl F.placeCoflatL
    | ⟨k + 3, h⟩ => absurd h (by simp)
  rightPlacement := fun
    | ⟨0, _⟩ => PlacedUnaryField.recast (gradeFin_cast R.rightPositive 0).symm rfl F.maskR
    | ⟨1, _⟩ => PlacedUnaryField.recast (gradeFin_cast R.rightPositive (-1)).symm rfl F.placeFlatR
    | ⟨2, _⟩ => PlacedUnaryField.recast (gradeFin_cast R.rightPositive 1).symm rfl F.placeCoflatR
    | ⟨k + 3, h⟩ => absurd h (by simp)

/-- The mirror `threeSwap` conjugates the left tables of `palette`. -/
theorem palette_leftConj (j : Fin F.palette.leftFields.length) (a : Fin q) :
    P.field.complexEmbedding (F.palette.leftFields.get (threeSwap j) a) =
      star (P.field.complexEmbedding (F.palette.leftFields.get j a)) := by
  change Fin 3 at j
  fin_cases j
  · change P.field.complexEmbedding (pair.leftMaskTable a) = star (P.field.complexEmbedding (pair.leftMaskTable a))
    rw [pair.leftMaskTable_read]
    split_ifs <;> simp
  · exact F.conjL a
  · change P.field.complexEmbedding (F.flatL a) = star (P.field.complexEmbedding (F.coflatL a))
    rw [F.conjL, star_star]

/-- The mirror `threeSwap` conjugates the right tables of `palette`. -/
theorem palette_rightConj (j : Fin F.palette.rightFields.length) (b : Fin q) :
    P.field.complexEmbedding (F.palette.rightFields.get (threeSwap j) b) =
      star (P.field.complexEmbedding (F.palette.rightFields.get j b)) := by
  change Fin 3 at j
  fin_cases j
  · change P.field.complexEmbedding (pair.right.rightMaskTable b) =
      star (P.field.complexEmbedding (pair.right.rightMaskTable b))
    rw [pair.right.rightMaskTable_read]
    split_ifs <;> simp
  · exact F.conjR b
  · change P.field.complexEmbedding (F.flatR b) = star (P.field.complexEmbedding (F.coflatR b))
    rw [F.conjR, star_star]

/-- The grades `threeGrades N` reduce to the left grades of `palette`. -/
theorem palette_leftSame {N : ℕ} (divides : R.leftOrder ∣ N) (positive : 0 < N)
    (j : Fin F.palette.leftFields.length) :
    ((threeGrades N j : ℕ) : ZMod R.leftOrder) = (F.palette.left_grade j).val :=
  threeGrades_same divides positive (fun m => (F.palette.left_grade m).val) (gradeFin_cast R.leftPositive _)
    (gradeFin_cast R.leftPositive _) (gradeFin_cast R.leftPositive _) j

/-- The grades `threeGrades N` reduce to the right grades of `palette`. -/
theorem palette_rightSame {N : ℕ} (divides : R.rightOrder ∣ N) (positive : 0 < N)
    (j : Fin F.palette.rightFields.length) :
    ((threeGrades N j : ℕ) : ZMod R.rightOrder) = (F.palette.right_grade j).val :=
  threeGrades_same divides positive (fun m => (F.palette.right_grade m).val) (gradeFin_cast R.rightPositive _)
    (gradeFin_cast R.rightPositive _) (gradeFin_cast R.rightPositive _) j

end OddSupportPair.FlatPalette

/-- **The masks and the flat fields of a support pair exist** (for Lemma 13.12) when the core is Hadamard and
the palette has finite raw type. -/
theorem OddSupportPair.nonempty_flatPalette (pair : OddSupportPair R) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite) :
    Nonempty pair.FlatPalette := by
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have countLive : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨a₀⟩).ne'
  obtain ⟨w₀, hw₀, hS₀, hT₀, hcase, hcaseL⟩ := pair.exists_sourceSupport_case hadamard
  have resR := pair.right.flatSupportResources_of_finiteRawType (finite 1 _)
  have resL := pair.left.flatSupportResources_of_finiteRawType (finite 1 _)
  obtain ⟨fR, gR, ⟨placeFR⟩, ⟨placeGR⟩, offR, unitR, conjR, seedR⟩ :=
    pair.right.exists_flatPair_seed resR w₀ hcase
  obtain ⟨fL, gL, ⟨placeFL⟩, ⟨placeGL⟩, offL, unitL, conjL, seedL⟩ :=
    pair.left.exists_flatPair_seed_left resL (core P *ᵥ w₀) (Fintype.card (Fin q) : ℂ) countLive hcaseL
  obtain ⟨maskR⟩ := pair.right.nonempty_rightMask resR
  obtain ⟨maskL⟩ := pair.nonempty_leftMask (finite 1 _)
  exact ⟨{
    source := w₀
    source_ne := hw₀
    source_right := hS₀
    source_left := hT₀
    flatR := fun j => fR ⟨.inr j, rfl⟩
    coflatR := fun j => gR ⟨.inr j, rfl⟩
    flatL := fun j => fL ⟨.inl j, rfl⟩
    coflatL := fun j => gL ⟨.inl j, rfl⟩
    maskR := maskR
    maskL := maskL
    placeFlatR := PlacedUnaryField.recast rfl (right_comp fR).symm placeFR
    placeCoflatR := PlacedUnaryField.recast rfl (right_comp gR).symm placeGR
    placeFlatL := PlacedUnaryField.recast rfl (left_comp fL).symm placeFL
    placeCoflatL := PlacedUnaryField.recast rfl (left_comp gL).symm placeGL
    conjR := fun b => conjR ⟨.inr b, rfl⟩
    conjL := fun a => conjL ⟨.inl a, rfl⟩
    offR := fun a out => offR ⟨.inr a, rfl⟩ (not_not.mp fun h => out ((mem_rightSupport pair a).mpr h))
    unitR := fun a hit => unitR ⟨.inr a, rfl⟩ ((mem_rightSupport pair a).mp hit)
    offL := fun a out => offL ⟨.inl a, rfl⟩ (not_not.mp fun h => out ((mem_leftSupport pair a).mpr h))
    unitL := fun a hit => unitL ⟨.inl a, rfl⟩ ((mem_leftSupport pair a).mp hit)
    seedR := seedR
    seedL := seedL }⟩

/-- **(for Lemma 13.12): the fine palette of a support pair.** If the field has a
conjugation and the square roots of `0, …, q`, both moduli divide a period `N` of the interaction,
the core is Hadamard and the palette has finite raw type, the support pair `(S, T, w)` has a fine
palette with core `H`, all of whose gadgets are legal for the original palette; its flat field of grade
`−1` is, up to a nonzero scalar, the conjugate of the source vector `w₀` of the pair
(`exists_sourceSupport_case`), and its left flat field of grade `−1` is, up to a nonzero scalar, `H w₀`
(Lemma 15.8: the field `U w` on `T`). -/
theorem OddSupportPair.exists_supportFinePalette_seed (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core P) pair.rightSupport pair.leftSupport,
      (∃ w₀ : Fin q → ℂ, w₀ ≠ 0 ∧ (∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
        (∀ b, (core P *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
        (∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j)) ∧
        ∃ κL : ℂ, κL ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) = κL * (core P *ᵥ w₀) j) ∧
      (∀ n (word : Fin n → Bool) (G : ResidueBoundaryGadget X.palette word),
        ∃ (G₀ : ResidueBoundaryGadget R word) (s : P.field.K), s ≠ 0 ∧ ∀ pins,
          X.presentation.field.complexEmbedding (G.tensor pins) =
            P.field.complexEmbedding (s * G₀.tensor pins)) ∧
      (∀ s : X.presentation.field.K, ∃ s' : P.field.K,
        X.presentation.field.complexEmbedding s = P.field.complexEmbedding s') ∧
      ∃ (hl : R.leftOrder ∣ X.palette.leftOrder) (hr : R.rightOrder ∣ X.palette.rightOrder),
      ∀ {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → X.palette.PortCurrent)
        (p' : Fin b → X.palette.PortCurrent) (G : MarkedRectangularOperator X.palette u v p p'),
        ∃ (G₀ : MarkedRectangularOperator R u v
            (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p i).1, ZMod.castHom hr (ZMod R.rightOrder) (p i).2))
            (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p' i).1,
              ZMod.castHom hr (ZMod R.rightOrder) (p' i).2)))
          (s : P.field.K), s ≠ 0 ∧ ∀ y x,
          X.presentation.field.complexEmbedding (G.table y x) = P.field.complexEmbedding (s * G₀.table y x) := by
  let e := P.field.complexEmbedding
  obtain ⟨F⟩ := pair.nonempty_flatPalette hadamard finite
  let FP := F.palette
  let Q := FP.presentation
  let G := FP.residuePalette.regraded N positive (threeGrades N) (threeGrades N)
    (threeGrades_lt positive) (threeGrades_lt positive)
  have finiteG : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays G word).Finite := by
    intro n word
    refine ((FP.finite_rays_of_original (finite n word)).subset ?_)
    exact ResidueBoundaryGadget.rays_regraded_subset FP.residuePalette N positive leftDivides rightDivides
      (threeGrades N) (threeGrades N) (threeGrades_lt positive) (threeGrades_lt positive)
      (F.palette_leftSame leftDivides positive) (F.palette_rightSame rightDivides positive) word
  let M : MarkedMirrorPlacement G :=
    { period := N
      positive := positive
      leftDivides := dvd_refl N
      rightDivides := dvd_refl N
      leftLabel := threeSwap
      rightLabel := threeSwap
      left_grade := threeSwap_grade positive
      right_grade := threeSwap_grade positive }
  have pred : ((N - 1 : ℕ) : ZMod N) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt positive), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have zero : ((0 : ℕ) : ZMod N) = 0 := Nat.cast_zero
  let gMaskR : PlacedUnaryField G true 0 (pair.right.rightMaskTable ∘ rightUnaryIndex) :=
    PlacedUnaryField.recast zero rfl (rightLabelPlacement G (0 : Fin 3))
  let gFieldR : PlacedUnaryField G true (-1) (F.flatR ∘ rightUnaryIndex) :=
    PlacedUnaryField.recast pred rfl (rightLabelPlacement G (1 : Fin 3))
  let gMaskL : PlacedUnaryField G false 0 (pair.leftMaskTable ∘ leftUnaryIndex) :=
    PlacedUnaryField.recast zero rfl (leftLabelPlacement G (0 : Fin 3))
  let gFieldL : PlacedUnaryField G false (-1) (F.flatL ∘ leftUnaryIndex) :=
    PlacedUnaryField.recast pred rfl (leftLabelPlacement G (1 : Fin 3))
  have edge (a b : Fin q) : Q.field.complexEmbedding (Q.block a b ^ (M.period - 1)) =
      star (Q.field.complexEmbedding (Q.block a b)) :=
    complexEmbedding_pow_pred Q positive torsion a b
  obtain ⟨hL, readL⟩ := roots (Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))
    (by simp only [Fintype.card_fin]; exact Nat.div_le_self _ _)
  obtain ⟨hR, readR⟩ := roots (Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))
    (by simp only [Fintype.card_fin]; exact Nat.div_le_self _ _)
  have legal : ∀ n (word : Fin n → Bool) (G' : ResidueBoundaryGadget G word),
      ∃ (G₀ : ResidueBoundaryGadget R word) (s : P.field.K), s ≠ 0 ∧ ∀ pins,
        Q.field.complexEmbedding (G'.tensor pins) = e (s * G₀.tensor pins) := by
    intro n word G'
    let G₁ := ResidueBoundaryGadget.ofRegraded FP.residuePalette N positive leftDivides rightDivides
      (threeGrades N) (threeGrades N) (threeGrades_lt positive) (threeGrades_lt positive)
      (F.palette_leftSame leftDivides positive) (F.palette_rightSame rightDivides positive) G'
    let t := PlacedUnaryPalette.OpenInput.totalScale FP G₁
    have live : t ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero FP G₁
    refine ⟨PlacedUnaryPalette.OpenInput.assemble FP G₁, t⁻¹, inv_ne_zero live, fun pins => ?_⟩
    rw [PlacedUnaryPalette.OpenInput.assemble_tensor, inv_mul_cancel_left₀ live]
    rfl
  refine ⟨⟨Q, G, rfl, hadamard, rfl, fun a b => torsion a b, M, fun a b => torsion a b, edge,
    F.palette_leftConj, F.palette_rightConj, conj, keep, finiteG, pair.right.rightSupport_nonempty,
    pair.left.swapShores.rightSupport_nonempty, hL, hR, readL, readR, pair.right.rightMaskTable, gMaskR,
    pair.right.rightMaskTable_read e, F.flatR, gFieldR, F.offR, F.unitR, pair.leftMaskTable, gMaskL,
    pair.leftMaskTable_read, F.flatL, gFieldL, F.offL, F.unitL⟩,
    ⟨F.source, F.source_ne, F.source_right, F.source_left, F.seedR, F.seedL⟩, legal,
    fun s => ⟨s, rfl⟩, leftDivides, rightDivides, fun u v p p' G' => ?_⟩
  let G₁ := MarkedRectangularOperator.ofRegraded FP.residuePalette N positive leftDivides rightDivides
    (threeGrades N) (threeGrades N) (threeGrades_lt positive) (threeGrades_lt positive)
    (F.palette_leftSame leftDivides positive) (F.palette_rightSame rightDivides positive) G'
  let t := PlacedUnaryPalette.OpenInput.totalScale FP G₁.gadget
  have live : t ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero FP G₁.gadget
  refine ⟨FP.assembleOperator G₁, t⁻¹, inv_ne_zero live, fun y x => ?_⟩
  have tab : (FP.assembleOperator G₁).table y x = t * (show P.field.K from G'.table y x) := by
    have h := congrFun (congrFun (FP.assembleOperator_table G₁) y) x
    exact h.trans rfl
  change Q.field.complexEmbedding (G'.table y x) = e (t⁻¹ * (FP.assembleOperator G₁).table y x)
  rw [tab, inv_mul_cancel_left₀ live]
  rfl

/-- **The fine palette of a support pair** (for Lemma 13.12), all of whose gadgets are
legal for the original palette. -/
theorem OddSupportPair.exists_supportFinePalette_actual (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core P) pair.rightSupport pair.leftSupport,
      (∀ n (word : Fin n → Bool) (G : ResidueBoundaryGadget X.palette word),
        ∃ (G₀ : ResidueBoundaryGadget R word) (s : P.field.K), s ≠ 0 ∧ ∀ pins,
          X.presentation.field.complexEmbedding (G.tensor pins) =
            P.field.complexEmbedding (s * G₀.tensor pins)) ∧
      (∀ s : X.presentation.field.K, ∃ s' : P.field.K,
        X.presentation.field.complexEmbedding s = P.field.complexEmbedding s') ∧
      ∃ (hl : R.leftOrder ∣ X.palette.leftOrder) (hr : R.rightOrder ∣ X.palette.rightOrder),
      ∀ {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → X.palette.PortCurrent)
        (p' : Fin b → X.palette.PortCurrent) (G : MarkedRectangularOperator X.palette u v p p'),
        ∃ (G₀ : MarkedRectangularOperator R u v
            (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p i).1, ZMod.castHom hr (ZMod R.rightOrder) (p i).2))
            (fun i => (ZMod.castHom hl (ZMod R.leftOrder) (p' i).1,
              ZMod.castHom hr (ZMod R.rightOrder) (p' i).2)))
          (s : P.field.K), s ≠ 0 ∧ ∀ y x,
          X.presentation.field.complexEmbedding (G.table y x) = P.field.complexEmbedding (s * G₀.table y x) := by
  obtain ⟨X, -, rest⟩ := pair.exists_supportFinePalette_seed N positive leftDivides rightDivides torsion
    hadamard finite conj keep roots
  exact ⟨X, rest⟩

/-- **(for Lemma 13.12): the fine palette of a support pair**, with the transfer of
every gadget to the original palette; every scalar of the field of the fine palette is read as a
scalar of the original field. -/
theorem OddSupportPair.exists_supportFinePalette (pair : OddSupportPair R)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core P) pair.rightSupport pair.leftSupport,
      ∀ n (word : Fin n → Bool) (G : ResidueBoundaryGadget X.palette word),
        ∃ (G₀ : ResidueBoundaryGadget R word) (s : P.field.K), s ≠ 0 ∧ ∀ pins,
          X.presentation.field.complexEmbedding (G.tensor pins) =
            P.field.complexEmbedding (s * G₀.tensor pins) := by
  obtain ⟨X, legal, _⟩ := pair.exists_supportFinePalette_actual N positive leftDivides rightDivides torsion
    hadamard finite conj keep roots
  exact ⟨X, legal⟩

variable {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

/-- **The fine palette at a support pair of a cyclic datum** with finite raw type, the entry
period as the common modulus, for a conjugation of the field and the square roots of `0, …, q`:
every gadget and every placed operator of the fine palette is an original one of the local palette
up to a known nonzero scalar, the port currents reduced modulo the local moduli, and every scalar of
the field of the fine palette is read as a scalar of the local field. -/
theorem OddSupportPair.exists_supportFinePalette_actual_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport,
      (∀ n (word : Fin n → Bool) (G : ResidueBoundaryGadget X.palette word),
        ∃ (G₀ : ResidueBoundaryGadget (FramedCyclicPresentation.localPalette D period) word)
          (s : D.presentation.field.K), s ≠ 0 ∧ ∀ pins,
          X.presentation.field.complexEmbedding (G.tensor pins) =
            D.presentation.field.complexEmbedding (s * G₀.tensor pins)) ∧
      (∀ s : X.presentation.field.K, ∃ s' : D.presentation.field.K,
        X.presentation.field.complexEmbedding s = D.presentation.field.complexEmbedding s') ∧
      ∃ (hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder) (hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder),
      ∀ {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (p : Fin a → X.palette.PortCurrent)
        (p' : Fin b → X.palette.PortCurrent) (G : MarkedRectangularOperator X.palette u v p p'),
        ∃ (G₀ : MarkedRectangularOperator (FramedCyclicPresentation.localPalette D period) u v
            (fun i => (ZMod.castHom hl (ZMod (FramedCyclicPresentation.localPalette D period).leftOrder) (p i).1, ZMod.castHom hr (ZMod (FramedCyclicPresentation.localPalette D period).rightOrder) (p i).2))
            (fun i => (ZMod.castHom hl (ZMod (FramedCyclicPresentation.localPalette D period).leftOrder) (p' i).1,
              ZMod.castHom hr (ZMod (FramedCyclicPresentation.localPalette D period).rightOrder) (p' i).2)))
          (s : D.presentation.field.K), s ≠ 0 ∧ ∀ y x,
          X.presentation.field.complexEmbedding (G.table y x) = D.presentation.field.complexEmbedding (s * G₀.table y x) := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  exact pair.exists_supportFinePalette_actual period C.entryPositive (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _) C.entryPeriodic (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word) conj keep roots

/-- **The fine palette at a support pair of a cyclic datum** with finite raw type, the entry
period as the common modulus, for a conjugation of the field and the square roots of `0, …, q`. -/
theorem OddSupportPair.exists_supportFinePalette_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport,
      ∀ n (word : Fin n → Bool) (G : ResidueBoundaryGadget X.palette word),
        ∃ (G₀ : ResidueBoundaryGadget (FramedCyclicPresentation.localPalette D period) word)
          (s : D.presentation.field.K), s ≠ 0 ∧ ∀ pins,
          X.presentation.field.complexEmbedding (G.tensor pins) =
            D.presentation.field.complexEmbedding (s * G₀.tensor pins) := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  exact pair.exists_supportFinePalette period C.entryPositive (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _) C.entryPeriodic (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word) conj keep roots

/-- **The fine family of Lemma 15.16 at a support pair of a cyclic
datum, with the flat field against the source vector and the formula of `R_L`.** The fine palette's flat
field of grade `−1` is, up to a nonzero scalar, the conjugate of the source vector `w₀` of the pair
(the seed is `U w₀`), the left flat field is a multiple of `H w₀` (Lemma 15.8), and `R_L`, `R_R` are
the library formulas at the two fields. -/
theorem OddSupportPair.exists_fineFamilyRL_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport,
      (∃ w₀ : Fin q → ℂ, w₀ ≠ 0 ∧ (∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
        (∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
        (∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (w₀ j)) ∧
        ∃ κL : ℂ, κL ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) =
          κL * (core D.presentation *ᵥ w₀) j) ∧
      ∃ F : NativeNeutralProbeFamily X.palette (FineProbeLabel pair.rightSupport pair.leftSupport),
      F.shore = id ∧
      F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / pair.rightSupport.card) × pair.rightSupport)
          pair.rightSupport ℂ).submatrix charts.right.row (Equiv.refl _) ∧
      F.chart true = physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / pair.leftSupport.card) × pair.leftSupport)
          pair.leftSupport ℂ).submatrix charts.left.row (Equiv.refl _) ∧
      CheckerboardBlockProjections (F.exchange false false).exchange ∧
      CheckerboardBlockProjections (F.exchange true true).exchange ∧
      (F.exchange false true).exchange = (doubleFineFourCycle charts.right charts.left).map (starRingEnd ℂ) ∧
      (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ ∧
      (∀ i x j, star (F.chart i x j) = F.chart i x j) ∧
      (F.exchange false false).exchange = restrictProbePassage charts.rightForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.rightForm.chargedFineCrossing
          fun s : pair.rightSupport => X.presentation.field.complexEmbedding
            (X.fieldR (charts.right.column.symm (charts.right.referenceClass, s)))))) ∧
      (F.exchange true true).exchange = restrictProbePassage charts.leftForm.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (charts.leftForm.chargedFineCrossing
          fun t : pair.leftSupport => X.presentation.field.complexEmbedding
            (X.fieldL (charts.left.column.symm (charts.left.referenceClass, t)))))) := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  obtain ⟨X, seed, -⟩ := pair.exists_supportFinePalette_seed period C.entryPositive (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _) C.entryPeriodic (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word) conj keep roots
  exact ⟨X, seed, X.exists_fineFamilyRL charts.right charts.rightForm charts.left charts.leftForm⟩

end SymPlGH.Evaluation.Odd
