module

public import SymPlGH.Evaluation.Odd.Fine.CarrierBim
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# The opened letter is spanned by the corner translates of its seeds (Lemma 15.17)

See Lemma 15.17.

For an opened carrier `W = F(V)` over the corner of the reference, the corner translates of the seed vectors
`(Vᴴ η) ⊗ e_y` of the coordinate vectors `e_y` of the carrier span all vectors of the letter: the left regular
action carries the unit `η` to any vector `V v` (`leftAction_unit_right`), so its compression carries `Vᴴ η` to `v`.

* `OpenedCarrierData.left_seed_coord`: `l(x_v) ((Vᴴ η) ⊗ e_y) = v ⊗ e_y`, `x_v` the compression of the left
  multiplication by `V v`;
* `OpenedCarrierData.mem_span_left_seed`: every vector of the letter lies in the span of the `l(x) seedVec e_y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- The coordinate vector `e_y` of the carrier. -/
def coordCol (y : D.Y) : Matrix D.Y Unit ℂ := Matrix.of fun y' _ => if y' = y then 1 else 0

/-- The left multiplication by `V v`, a member of the reference. -/
def leftMulOf (laws : SpecialDaggerFrobeniusMatrix m η 1) (V : Matrix X (Fin r) ℂ) (v : Matrix (Fin r) Unit ℂ) :
    regularAlg m laws :=
  ⟨frobeniusLeftAction m (V * v), frobeniusLeftAction_intertwines _ _ laws.assoc⟩

/-- Its compression to the corner. -/
def cornerOf (hV : CornerData (regularAlg m laws) V) (v : Matrix (Fin r) Unit ℂ) : cornerAlg hV :=
  ⟨cornerHom hV (leftMulOf laws V v), ⟨leftMulOf laws V v, rfl⟩⟩

theorem cornerOf_seed (hV : CornerData (regularAlg m laws) V) (v : Matrix (Fin r) Unit ℂ) (T : Matrix X X ℂ)
    (hT : T ∈ regularAlg m laws)
    (hx : Vᴴ * T * V = Vᴴ * (leftMulOf laws V v : Matrix X X ℂ) * V) : Vᴴ * T * η = v := by
  have e1 : Vᴴ * T * η = Vᴴ * T * V * (Vᴴ * η) := by
    rw [← Matrix.mul_assoc, corner_left laws hV hT]
  have e2 : Vᴴ * (leftMulOf laws V v : Matrix X X ℂ) * V * (Vᴴ * η) =
      Vᴴ * (leftMulOf laws V v : Matrix X X ℂ) * η := by
    rw [← Matrix.mul_assoc, corner_left laws hV (leftMulOf laws V v).2]
  rw [e1, hx, e2, Matrix.mul_assoc, leftMulOf, Codes.FrameChain.leftAction_unit_right laws, ← Matrix.mul_assoc, hV.iso,
    Matrix.one_mul]

/-- **The corner translate of a seed is a coordinate vector**: `l(x_v) ((Vᴴ η) ⊗ w) = v ⊗ w`. -/
theorem left_seed_coord (v : Matrix (Fin r) Unit ℂ) (w : Matrix D.Y Unit ℂ) :
    D.letter.bim.left (cornerOf hV v) * D.seedVec w = (v ⊗ₖ w).submatrix id (fun _ => ((), ())) := by
  rw [letter_left]
  change ((Vᴴ * (Supported.pre (cornerOf hV v) : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
    D.seedCol w = _
  rw [mul_seedCol, leftW_seed w (Supported.pre (cornerOf hV v)).2]
  have hx : Vᴴ * (Supported.pre (cornerOf hV v) : Matrix X X ℂ) * V =
      Vᴴ * (leftMulOf laws V v : Matrix X X ℂ) * V := by
    have e := Supported.pre_spec (cornerOf hV v)
    rw [cornerHom_apply] at e
    rw [e]
    rfl
  rw [cornerOf_seed hV v _ (Supported.pre (cornerOf hV v)).2 hx]

/-- **Every vector of the opened letter is a combination of corner translates of the seeds of the coordinate
vectors.** -/
theorem mem_span_left_seed (u : Matrix D.letter.bim.ι Unit ℂ) :
    u ∈ Submodule.span ℂ
      (Set.range fun p : cornerAlg hV × D.Y => D.letter.bim.left p.1 * D.seedVec (D.coordCol p.2)) := by
  let u' : Matrix (Fin r × D.Y) Unit ℂ := u
  have hu : u' = ∑ i : Fin r, ∑ y : D.Y, u' (i, y) () •
      ((Matrix.of fun i' (_ : Unit) => if i' = i then (1 : ℂ) else 0) ⊗ₖ D.coordCol y).submatrix id
        (fun _ => ((), ())) := by
    ext ⟨i, y⟩ c
    simp only [Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, kroneckerMap_apply, coordCol, of_apply,
      smul_eq_mul, id, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hu2 : u = ∑ i : Fin r, ∑ y : D.Y, u' (i, y) () •
      (D.letter.bim.left (cornerOf hV (Matrix.of fun i' (_ : Unit) => if i' = i then (1 : ℂ) else 0)) *
        D.seedVec (D.coordCol y)) := by
    simp only [left_seed_coord]
    exact hu
  rw [hu2]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨(_, y), rfl⟩

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine
