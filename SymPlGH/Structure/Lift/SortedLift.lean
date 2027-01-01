module

public import SymPlGH.Structure.Lift.ShoreCopies
public import SymPlGH.Structure.Edge
public import SymPlGH.Problem.PairedLaurentAmplitudeLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The sorted lift

Lemma 20.5 in sorted mode, at a specialized zero-free rectangular
edge that satisfies the profile law on both shores, for **every** power `k` meeting `LiftPower`.

Both shores carry the one-shore charts of `ShoreProfile` (rows of
`B` and rows of `Bᵀ`), with a common period. The edge is the paired
amplitude presentation of the two charts on the class block
`core i j = B (o_i, o'_j)`; the lift is the paired lift with the
multiplicities `(D L_a)^k` on both shores. Polynomial time descends from the
lift by the two one-shore forward queries Lemma 20.4, and the
lift is lifted.
-/

noncomputable section

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
open scoped BigOperators Classical

/-- The hypotheses of the sorted lift. -/
structure Input (l r : ℕ) where
  F : ExactFieldPresentation
  B : Fin l → Fin r → F.K
  posL : 0 < l
  posR : 0 < r
  zeroFree : (EdgeProblem.sorted F B).ZeroFree
  specialized : (EdgeProblem.sorted F B).Specialized
  pass : (EdgeProblem.sorted F B).ProfileLaws

namespace Input

variable {l r : ℕ} (I : Input l r)

/-- The row shore. -/
abbrev rows : Shore l r := ⟨I.F, I.B, I.posL, I.posR, I.zeroFree, I.specialized, I.pass.1⟩

/-- The column shore: the rows of the transpose. -/
abbrev cols : Shore r l :=
  ⟨I.F, fun y x => I.B x y, I.posR, I.posL, fun y x => I.zeroFree x y,
    fun y x => I.specialized x y, I.pass.2⟩

/-- The column moduli are the transposed row moduli. -/
theorem cols_ρ (y : Fin r) (x : Fin l) : I.cols.ρ y x = I.rows.ρ x y := rfl

/-- A common period of both shores. -/
def H : ℕ := I.rows.period * I.cols.period

/-- The common period is positive. -/
theorem H_pos : 0 < I.H := Nat.mul_pos I.rows.period_pos I.cols.period_pos

/-- The row period divides the common period. -/
theorem dvd_l : I.rows.period ∣ I.H := dvd_mul_right _ _

/-- The column period divides the common period. -/
theorem dvd_r : I.cols.period ∣ I.H := dvd_mul_left _ _

/-- The row chart at exponent `e`. -/
abbrev L (e : ℕ) := I.rows.chart I.dvd_l I.H_pos e

/-- The column chart at exponent `e`. -/
abbrev R (e : ℕ) := I.cols.chart I.dvd_r I.H_pos e

/-- The class block `B (o_i, o'_j)`, with positive parts raised by `ρ^s`. -/
def core (s : ℕ) (i : Fin I.rows.c) (j : Fin I.cols.c) : I.F.K :=
  I.B (I.rows.o (I.rows.mem i)) (I.cols.o (I.cols.mem j)) *
    I.rows.alg (I.rows.ρ (I.rows.o (I.rows.mem i)) (I.cols.o (I.cols.mem j)) ^ s)

/-- The class member of a row's class has the same reference. -/
theorem rows_o_mem (x : Fin l) : I.rows.o (I.rows.mem (I.rows.classIdx x)) = I.rows.o x :=
  (I.rows.o_eq_iff _ _).mpr ((I.rows.classIdx_eq_iff _ _).mp (I.rows.classIdx_mem _))

/-- The class member of a column's class has the same reference. -/
theorem cols_o_mem (y : Fin r) : I.cols.o (I.cols.mem (I.cols.classIdx y)) = I.cols.o y :=
  (I.cols.o_eq_iff _ _).mpr ((I.cols.classIdx_eq_iff _ _).mp (I.cols.classIdx_mem _))

/-- The edge with positive parts raised to the power `s + 1`. -/
def raised (s : ℕ) (x : Fin l) (y : Fin r) : I.F.K := I.B x y * I.rows.alg (I.rows.ρ x y ^ s)

/-- The zeroth raised block is the block. -/
theorem raised_zero (x y) : I.raised 0 x y = I.B x y := by simp [raised]

/-- The paired amplitude presentation at exponent `s + 1` is the raised edge. -/
theorem paired_eq (s : ℕ) :
    pairedAmplitudePresentation (I.L (s + 1)) (I.R (s + 1)) (I.core s)
        (fun a => I.rows.alg (I.rows.b a ^ (s + 1))) (fun a => I.cols.alg (I.cols.b a ^ (s + 1))) =
      unmarkedPresentation I.F (I.raised s) := by
  apply congrArg (unmarkedPresentation I.F)
  funext x y
  change amplitudeWithLevel (I.L (s + 1)).level (I.L (s + 1)).torsion _
      ((I.L (s + 1)).colours x).1 ((I.L (s + 1)).colours x).2 *
    I.core s ((I.L (s + 1)).colours x).1 ((I.R (s + 1)).colours y).1 *
    amplitudeWithLevel (I.R (s + 1)).level (I.R (s + 1)).torsion _
      ((I.R (s + 1)).colours y).1 ((I.R (s + 1)).colours y).2 = _
  erw [I.rows.chart_amplitude I.dvd_l I.H_pos (s + 1) x,
    I.cols.chart_amplitude I.dvd_r I.H_pos (s + 1) y]
  change I.rows.ξ x * I.rows.alg (I.rows.β x ^ (s + 1)) *
    I.core s (I.rows.classIdx x) (I.cols.classIdx y) *
    (I.cols.ξ y * I.cols.alg (I.cols.β y ^ (s + 1))) = I.B x y * I.rows.alg (I.rows.ρ x y ^ s)
  unfold core
  rw [I.rows_o_mem, I.cols_o_mem]
  -- the two twin factorizations
  have hx := I.rows.b_eq_lam x y
  have hy := I.cols.b_eq_lam y (I.rows.o x)
  change I.B (I.rows.o x) y = I.cols.lam y * I.B (I.rows.o x) (I.cols.o y) at hy
  have ρx := I.rows.ρ_eq x y
  have ρy := I.cols.ρ_eq y (I.rows.o x)
  rw [I.cols_ρ, I.cols_ρ] at ρy
  change I.B x y = I.rows.lam x * I.B (I.rows.o x) y at hx
  rw [hx, hy, ρx, ρy, I.rows.lam_eq, I.cols.lam_eq]
  simp only [Shore.alg, map_mul, map_pow]
  ring

/-! ### Copies and the lift -/

variable (k : ℕ)

/-- The row copies. -/
def copiesL : Fin (Fintype.card (I.rows.Copies k)) ≃ I.rows.Copies k :=
  (Fintype.equivFin _).symm

/-- The column copies. -/
def copiesR : Fin (Fintype.card (I.cols.Copies k)) ≃ I.cols.Copies k :=
  (Fintype.equivFin _).symm

/-- The paired lift at exponent `s + 1` and power `k`. -/
abbrev liftPres (s : ℕ) :=
  pairedLiftPresentation (I.L (s + 1)) (I.R (s + 1)) (I.core s) (I.rows.νAt k) (I.cols.νAt k)
    (I.copiesL k) (I.copiesR k)

/-- The lift of Lemma 20.5 at power `k`. -/
def lift : EdgeProblem := .sorted I.F (I.liftPres k 0).block

/-- The block of the lifted presentation is the product of the row and column units, phases and the
    class core. -/
theorem liftPres_block (s : ℕ) (i j) :
    (I.liftPres k s).block i j =
      I.rows.alg (I.rows.u (I.rows.classIdx (I.rows.E k (I.copiesL k) i)) ^ (s + 1)) *
        I.rows.ξ (I.rows.E k (I.copiesL k) i) *
      I.core s (I.rows.classIdx (I.rows.E k (I.copiesL k) i))
        (I.cols.classIdx (I.cols.E k (I.copiesR k) j)) *
      (I.cols.alg (I.cols.u (I.cols.classIdx (I.cols.E k (I.copiesR k) j)) ^ (s + 1)) *
        I.cols.ξ (I.cols.E k (I.copiesR k) j)) := by
  have hl : ((I.copiesL k) i).1 = I.rows.classIdx (I.rows.E k (I.copiesL k) i) :=
    ((I.copiesL k) i).2.1.2.symm
  have hr : ((I.copiesR k) j).1 = I.cols.classIdx (I.cols.E k (I.copiesR k) j) :=
    ((I.copiesR k) j).2.1.2.symm
  change I.rows.alg (I.rows.u ((I.copiesL k) i).1 ^ (s + 1)) * I.rows.ξ _ *
    I.core s ((I.copiesL k) i).1 ((I.copiesR k) j).1 *
    (I.cols.alg (I.cols.u ((I.copiesR k) j).1 ^ (s + 1)) * I.cols.ξ _) = _
  rw [hl, hr]
  rfl

end Input

/-! ### The forward query -/

/-- Transposing a phased presentation exchanges the class maps and the phases and transposes the
    kernel. -/
theorem phasedPresentation_transpose {l r c d : ℕ}
    (F : ExactFieldPresentation) (i : Fin l → Fin c) (j : Fin r → Fin d)
    (kernel : Fin c → Fin d → F.K) (a : Fin l → F.K) (b : Fin r → F.K) :
    (phasedPresentation F i j kernel a b [] []).transpose =
      phasedPresentation F j i (fun u v => kernel v u) b a [] [] := by
  apply congrArg (unmarkedPresentation F)
  funext x y
  change a y * kernel (i y) (j x) * b x = b x * kernel (i y) (j x) * a y
  ring

namespace Input

variable {l r : ℕ} (I : Input l r) (k : ℕ)

/-- The power meets the test on both shores. -/
def PowerOK : Prop := I.rows.PowerOK I.H k ∧ I.cols.PowerOK I.H k

/-- A lift power of the sorted edge problem is admissible for the sorted lift. -/
theorem powerOK_of_liftPower (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) : I.PowerOK k :=
  ⟨I.rows.powerOK_of_liftPower I.H k hk.2.1, I.cols.powerOK_of_liftPower I.H k hk.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 20.4, sorted mode: one query of the paired lift computes the
paired amplitude presentation at exponent `s + 1`. -/
def forwardQuery (s : ℕ) (hk : I.PowerOK k) :
    PublicFiniteQuery
      (pairedAmplitudePresentation (I.L (s + 1)) (I.R (s + 1)) (I.core s)
        (fun a => I.rows.alg (I.rows.b a ^ (s + 1)))
        (fun a => I.cols.alg (I.cols.b a ^ (s + 1)))).symmetricBlockPresentation
      (I.liftPres k s).symmetricBlockPresentation := by
  let Lc := I.L (s + 1)
  let Rc := I.R (s + 1)
  let baseL := fun a => I.rows.alg (I.rows.b a ^ (s + 1))
  let baseR := fun a => I.cols.alg (I.cols.b a ^ (s + 1))
  let colorL (x : Fin (Fintype.card (I.rows.Copies k))) := ((I.copiesL k) x).1
  let weightL (x : Fin (Fintype.card (I.rows.Copies k))) :=
    multiplicityAmplitude Lc.level (I.rows.νAt k) Lc.torsion ((I.copiesL k) x).1 ((I.copiesL k) x).2
  let kernel (i : Fin I.cols.c) (j : Fin I.rows.c) := I.core s j i
  let M := Lc.liftPresentation (fun y => (Rc.colours y).1)
    (fun y => amplitudeWithLevel Rc.level Rc.torsion baseR (Rc.colours y).1 (Rc.colours y).2)
    (I.core s) (I.rows.νAt k) (I.copiesL k)
  let Q := I.liftPres k s
  have middle : M.transpose = Rc.amplitudePresentation colorL weightL kernel baseR :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have final : Q.transpose = Rc.liftPresentation colorL weightL kernel (I.cols.νAt k) (I.copiesR k) :=
    phasedPresentation_transpose I.F _ _ _ _ _
  let forwardL := Lc.amplitudeToLiftFiniteQuery (fun y => (Rc.colours y).1)
    (fun y => amplitudeWithLevel Rc.level Rc.torsion baseR (Rc.colours y).1 (Rc.colours y).2)
    (I.core s) (I.rows.νAt k) (I.copiesL k) baseL (I.rows.admissible_at I.H k hk.1)
  let forwardRT := Rc.amplitudeToLiftFiniteQuery colorL weightL kernel (I.cols.νAt k) (I.copiesR k)
    baseR (I.cols.admissible_at I.H k hk.2)
  have forwardRT' : PublicFiniteQuery M.transpose.symmetricBlockPresentation
      Q.transpose.symmetricBlockPresentation := by
    rw [middle, final]
    exact forwardRT
  exact (publicFiniteQueryOfTranspose M Q forwardRT').comp forwardL

end Input

namespace Input

variable {l r : ℕ} (I : Input l r) (k : ℕ)

/-- Each entry factors through the representatives with row and column scales. -/
theorem b_factor (x : Fin l) (y : Fin r) :
    I.B x y = I.rows.lam x * I.cols.lam y * I.B (I.rows.o x) (I.cols.o y) := by
  have hx := I.rows.b_eq_lam x y
  have hy := I.cols.b_eq_lam y (I.rows.o x)
  change I.B x y = I.rows.lam x * I.B (I.rows.o x) y at hx
  change I.B (I.rows.o x) y = I.cols.lam y * I.B (I.rows.o x) (I.cols.o y) at hy
  rw [hx, hy]
  ring

/-- The lift is the table on copies divided by the bases of both shores. -/
theorem lift_block (i : Fin (Fintype.card (I.rows.Copies k)))
    (j : Fin (Fintype.card (I.cols.Copies k))) :
    I.F.complexEmbedding ((I.liftPres k 0).block i j) =
      copyTable I.rows.A (I.rows.E k (I.copiesL k)) (I.cols.E k (I.copiesR k))
        I.rows.w I.cols.w i j := by
  rw [I.liftPres_block]
  set x := I.rows.E k (I.copiesL k) i
  set y := I.cols.E k (I.copiesR k) j
  unfold core
  rw [I.rows_o_mem, I.cols_o_mem, I.rows.u_classIdx, I.cols.u_classIdx]
  simp only [copyTable, Shore.w]
  change _ = I.F.complexEmbedding (I.B x y) * _ * _
  rw [I.b_factor x y, I.rows.lam_eq, I.cols.lam_eq, I.rows.β_split, I.cols.β_split]
  simp only [Shore.alg, map_mul, map_pow, pow_zero, map_one, mul_one]
  have e1 := I.rows.ι_alg (I.rows.base x)
  have e2 := I.cols.ι_alg (I.cols.base y)
  have e3 := I.rows.ι_alg (I.rows.unit x)
  have e4 := I.cols.ι_alg (I.cols.unit y)
  simp only [Shore.alg] at e1 e2 e3 e4
  change I.F.complexEmbedding (algebraMap ℚ I.F.K (I.rows.base x)) = _ at e1
  rw [e1, e2, e3, e4]
  have b1 : ((I.rows.base x : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.rows.base_pos x).ne'
  have b2 : ((I.cols.base y : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (I.cols.base_pos y).ne'
  have hx : ((I.rows.base (I.rows.E k (I.copiesL k) i) : ℚ) : ℂ) = I.rows.base x := rfl
  have hy : ((I.cols.base (I.cols.E k (I.copiesR k) j) : ℚ) : ℂ) = I.cols.base y := rfl
  rw [hx, hy]
  field_simp
  ring

end Input

end SymPlGH.Structure.SortedLift

end
