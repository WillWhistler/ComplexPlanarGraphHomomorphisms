module

public import SymPlGH.Evaluation.Ordinary.FermionicPalette

/-!
# Gauges of a regular fibre

See Lemma 17.27. A regular fibre reads every word on an orthonormal basis of its coordinate spaces.
A **gauge** (`FibreGauge`) is a unitary on the coordinate space of every word at every pair of labels, the identity on
the empty word. Conjugating the generated maps by the gauge, and the tensor structure by the gauge of the tensor word
and the blockwise Kronecker product of the gauges of the factors (`FibreGauge.sum`), gives again a regular fibre
(`RegularFibre.gauge`) with the same coordinates: the fibre read on the new orthonormal bases. The palette data
without a fermion move along (`PlainPalette.gauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

/-- **A blockwise Kronecker product on the relative tensor product** acts on a joined vector factorwise. -/
theorem blockKron_mulVec (R : RegularFibre F Lab) {X Y : Word L} {a c : Lab}
    (A : ∀ b, Matrix (R.Idx X a b) (R.Idx X a b) ℂ) (B : ∀ b, Matrix (R.Idx Y b c) (R.Idx Y b c) ℂ)
    (b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    (Matrix.blockDiagonal' fun b' => A b' ⊗ₖ B b') *ᵥ
        relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y =
      relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b (A b *ᵥ x) (B b *ᵥ y) := by
  funext ⟨b', i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single b']
  · simp only [Matrix.blockDiagonal'_apply_eq]
    by_cases hb : b' = b
    · subst hb
      simp only [relTensorVec, dite_true, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      ring
    · simp only [relTensorVec, hb, dite_false, mul_zero, Finset.sum_const_zero]
  · intro b'' _ hne
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne), zero_mul]
  · simp

/-- **A gauge of a regular fibre**: a unitary on the coordinate space of every word at every pair of labels, the
identity on the empty word. -/
structure FibreGauge (R : RegularFibre F Lab) where
  /-- The unitary of a word at a pair of labels. -/
  U : ∀ (W : Word L) (a b : Lab), Matrix (R.Idx W a b) (R.Idx W a b) ℂ
  U_unitary : ∀ W a b, (U W a b)ᴴ * U W a b = 1 ∧ U W a b * (U W a b)ᴴ = 1
  U_empty : ∀ a b, U .empty a b = 1

namespace FibreGauge

variable {R : RegularFibre F Lab} (g : FibreGauge R)

/-- The adjoint of a gauge unitary inverts it on vectors. -/
theorem U_inv_mulVec (W : Word L) (a b : Lab) (v : R.Idx W a b → ℂ) : (g.U W a b)ᴴ *ᵥ (g.U W a b *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (g.U_unitary W a b).1, Matrix.one_mulVec]

/-- A gauge unitary after its adjoint is the identity on vectors. -/
theorem U_mulVec_inv (W : Word L) (a b : Lab) (v : R.Idx W a b → ℂ) : g.U W a b *ᵥ ((g.U W a b)ᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (g.U_unitary W a b).2, Matrix.one_mulVec]

/-- **The gauge on the relative tensor product of two words**: blockwise the Kronecker product of the gauges. -/
def sum (X Y : Word L) (a c : Lab) :
    Matrix (Σ b : Lab, R.Idx X a b × R.Idx Y b c) (Σ b : Lab, R.Idx X a b × R.Idx Y b c) ℂ :=
  Matrix.blockDiagonal' fun b => g.U X a b ⊗ₖ g.U Y b c

/-- The adjoint of the summed gauge is block-diagonal with the Kronecker products of the adjoint
    gauges. -/
theorem sum_conjTranspose (X Y : Word L) (a c : Lab) :
    (g.sum X Y a c)ᴴ = Matrix.blockDiagonal' fun b => (g.U X a b)ᴴ ⊗ₖ (g.U Y b c)ᴴ := by
  rw [sum, Matrix.blockDiagonal'_conjTranspose]
  simp only [conjTranspose_kronecker]

/-- The summed gauge is unitary. -/
theorem sum_unitary (X Y : Word L) (a c : Lab) :
    (g.sum X Y a c)ᴴ * g.sum X Y a c = 1 ∧ g.sum X Y a c * (g.sum X Y a c)ᴴ = 1 := by
  rw [sum_conjTranspose, sum, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  refine ⟨?_, ?_⟩
  · simp only [← mul_kronecker_mul, (g.U_unitary X a _).1, (g.U_unitary Y _ c).1, one_kronecker_one]
    exact Matrix.blockDiagonal'_one
  · simp only [← mul_kronecker_mul, (g.U_unitary X a _).2, (g.U_unitary Y _ c).2, one_kronecker_one]
    exact Matrix.blockDiagonal'_one

/-- The adjoint summed gauge sends a relative tensor to the relative tensor of the adjoint gauges. -/
theorem sum_inv_mulVec (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    (g.sum X Y a c)ᴴ *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y =
      relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b ((g.U X a b)ᴴ *ᵥ x)
        ((g.U Y b c)ᴴ *ᵥ y) := by
  rw [sum_conjTranspose]
  exact blockKron_mulVec R (fun b => (g.U X a b)ᴴ) (fun b => (g.U Y b c)ᴴ) b x y

end FibreGauge

namespace RegularFibre

variable (R : RegularFibre F Lab) (g : FibreGauge R)

/-- **The regular fibre in a gauge**: the generated maps conjugated by the gauges of their words, and the tensor
map conjugated by the gauge of the tensor word and the gauge on the relative tensor product. -/
@[reducible] def gauge : RegularFibre F Lab where
  Idx := R.Idx
  idxFintype := R.idxFintype
  idxDecEq := R.idxDecEq
  map {X Y} f a b := g.U Y a b * R.map f a b * (g.U X a b)ᴴ
  J X Y a c := g.U (.tensor X Y) a c * R.J X Y a c * (g.sum X Y a c)ᴴ
  map_add {X Y} f h a b := by rw [R.map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul {X Y} r f a b := by rw [R.map_smul, Matrix.mul_smul, Matrix.smul_mul]
  faithful {X Y} f h := R.faithful f fun a b => by
    have e := h a b
    calc R.map f a b = (g.U Y a b)ᴴ * (g.U Y a b * R.map f a b * (g.U X a b)ᴴ) * g.U X a b := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, (g.U_unitary X a b).1, Matrix.mul_one, ← Matrix.mul_assoc,
            (g.U_unitary Y a b).1, Matrix.one_mul]
      _ = 0 := by rw [e, Matrix.mul_zero, Matrix.zero_mul]
  map_one X a b := by rw [R.map_one, Matrix.mul_one, (g.U_unitary X a b).2]
  map_comp {X Y Z} f h a b := by
    rw [R.map_comp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g.U Y a b)ᴴ, (g.U_unitary Y a b).1, Matrix.one_mul]
  map_adjoint {X Y} f a b := by
    rw [R.map_adjoint]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  j_unitary X Y a c := by
    have hU := g.U_unitary (.tensor X Y) a c
    have hJ := R.j_unitary X Y a c
    have hS := g.sum_unitary X Y a c
    refine ⟨?_, ?_⟩
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g.U (.tensor X Y) a c)ᴴ, hU.1, Matrix.one_mul, ← Matrix.mul_assoc (R.J X Y a c)ᴴ,
        hJ.1, Matrix.one_mul, hS.2]
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g.sum X Y a c)ᴴ, hS.1, Matrix.one_mul, ← Matrix.mul_assoc (R.J X Y a c),
        hJ.2, Matrix.one_mul, hU.2]
  j_natural {X X' Y Y'} f h a c b x y := by
    simp only [← Matrix.mulVec_mulVec]
    rw [g.sum_inv_mulVec, g.U_inv_mulVec, R.j_natural f h a c b, g.sum_inv_mulVec, g.U_inv_mulVec,
      g.U_inv_mulVec]
  J_assoc X Y Z a b c d x y z := by
    simp only [← Matrix.mulVec_mulVec]
    rw [g.sum_inv_mulVec, g.U_inv_mulVec, g.sum_inv_mulVec, g.U_inv_mulVec, R.J_assoc, g.sum_inv_mulVec,
      g.sum_inv_mulVec, g.U_inv_mulVec]
  unitPt := R.unitPt
  J_unitL X a c x := by
    simp only [← Matrix.mulVec_mulVec]
    rw [g.sum_inv_mulVec, g.U_inv_mulVec, g.U_empty, conjTranspose_one, Matrix.one_mulVec, R.J_unitL,
      g.U_mulVec_inv]
  J_unitR X a c x := by
    simp only [← Matrix.mulVec_mulVec]
    rw [g.sum_inv_mulVec, g.U_inv_mulVec, g.U_empty, conjTranspose_one, Matrix.one_mulVec, R.J_unitR,
      g.U_mulVec_inv]
  unit_dim := R.unit_dim
  closed z b := by rw [R.closed, g.U_empty, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The fibre map of a gauged fibre is the conjugate of the original fibre map by the gauge
    unitaries. -/
theorem gauge_map {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    (R.gauge g).map f a b = g.U Y a b * R.map f a b * (g.U X a b)ᴴ :=
  rfl

/-- The fibre map of a gauged fibre applied to a vector. -/
theorem gauge_map_mulVec {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) (v : R.Idx X a b → ℂ) :
    (R.gauge g).map f a b *ᵥ v = g.U Y a b *ᵥ (R.map f a b *ᵥ ((g.U X a b)ᴴ *ᵥ v)) := by
  show (g.U Y a b * R.map f a b * (g.U X a b)ᴴ) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- The tensor isometry of a gauged fibre applied to a relative tensor. -/
theorem gauge_J_mulVec (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    (R.gauge g).J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y =
      g.U (.tensor X Y) a c *ᵥ (R.J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m)
        (I₂ := fun m => R.Idx Y m c) b ((g.U X a b)ᴴ *ᵥ x) ((g.U Y b c)ᴴ *ᵥ y)) := by
  show (g.U (.tensor X Y) a c * R.J X Y a c * (g.sum X Y a c)ᴴ) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g.sum_inv_mulVec]

/-- A nonzero gauged fibre map comes from a nonzero fibre map. -/
theorem gauge_map_ne_zero {X Y : Word L} {f : F.homSpan X Y} {a b : Lab} (h : (R.gauge g).map f a b ≠ 0) :
    R.map f a b ≠ 0 := fun h0 => h (by rw [gauge_map, h0, Matrix.mul_zero, Matrix.zero_mul])

/-- An operator after a gauge is the gauge after the conjugated operator. -/
theorem mulVec_U {W : Word L} {a b : Lab} (T : Matrix (R.Idx W a b) (R.Idx W a b) ℂ) (w : R.Idx W a b → ℂ) :
    T *ᵥ (g.U W a b *ᵥ w) = g.U W a b *ᵥ (((g.U W a b)ᴴ * T * g.U W a b) *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g.U_mulVec_inv]

end RegularFibre

namespace PlainPalette

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F Lab} (P : PlainPalette R line neutral evenSort reader) (g : FibreGauge R)

/-- **An even strand in a gauge is a simple bimodule up to the centres**: the commutant property of the palette data
read in the gauge. -/
theorem evenCommutant_gauge (ℓ : L) (hℓ : evenSort ℓ) (p : F.homSpan (.letter ℓ) (.letter ℓ))
    (hp : p.1 ∈ reader (.letter ℓ)) (a b : Lab) (T : Matrix (R.Idx (.letter ℓ) a b) (R.Idx (.letter ℓ) a b) ℂ)
    (hT : T * (R.gauge g).map p a b = (R.gauge g).map p a b * T)
    (hL : ∀ ν (hν : neutral ν) (x : R.Idx (.letter ν) a a → ℂ) (v : R.Idx (.letter ℓ) a b → ℂ),
      T *ᵥ ((R.gauge g).map (P.leftAct ν hν ℓ hℓ) a b *ᵥ ((R.gauge g).J (.letter ν) (.letter ℓ) a b *ᵥ
        relTensorVec (I₁ := fun m => R.Idx (.letter ν) a m) (I₂ := fun m => R.Idx (.letter ℓ) m b) a x v)) =
        (R.gauge g).map (P.leftAct ν hν ℓ hℓ) a b *ᵥ ((R.gauge g).J (.letter ν) (.letter ℓ) a b *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ν) a m) (I₂ := fun m => R.Idx (.letter ℓ) m b) a x (T *ᵥ v)))
    (hR : ∀ ν (hν : neutral ν) (x : R.Idx (.letter ν) b b → ℂ) (v : R.Idx (.letter ℓ) a b → ℂ),
      T *ᵥ ((R.gauge g).map (P.rightAct ν hν ℓ hℓ) a b *ᵥ ((R.gauge g).J (.letter ℓ) (.letter ν) a b *ᵥ
        relTensorVec (I₁ := fun m => R.Idx (.letter ℓ) a m) (I₂ := fun m => R.Idx (.letter ν) m b) b v x)) =
        (R.gauge g).map (P.rightAct ν hν ℓ hℓ) a b *ᵥ ((R.gauge g).J (.letter ℓ) (.letter ν) a b *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ℓ) a m) (I₂ := fun m => R.Idx (.letter ν) m b) b (T *ᵥ v) x)) :
    ∃ (ν : L) (hν : neutral ν) (ν' : L) (hν' : neutral ν') (m : ℕ)
      (zl : Fin m → R.Idx (.letter ν) a a → ℂ) (zr : Fin m → R.Idx (.letter ν') b b → ℂ),
      (∀ k (x : R.Idx (.letter ν) a a → ℂ),
        (R.gauge g).map (P.neutralMul ν hν) a a *ᵥ ((R.gauge g).J (.letter ν) (.letter ν) a a *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ν) a m) (I₂ := fun m => R.Idx (.letter ν) m a) a (zl k) x) =
        (R.gauge g).map (P.neutralMul ν hν) a a *ᵥ ((R.gauge g).J (.letter ν) (.letter ν) a a *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ν) a m) (I₂ := fun m => R.Idx (.letter ν) m a) a x (zl k))) ∧
      (∀ k (x : R.Idx (.letter ν') b b → ℂ),
        (R.gauge g).map (P.neutralMul ν' hν') b b *ᵥ ((R.gauge g).J (.letter ν') (.letter ν') b b *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ν') b m) (I₂ := fun m => R.Idx (.letter ν') m b) b (zr k) x) =
        (R.gauge g).map (P.neutralMul ν' hν') b b *ᵥ ((R.gauge g).J (.letter ν') (.letter ν') b b *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ν') b m) (I₂ := fun m => R.Idx (.letter ν') m b) b x (zr k))) ∧
      ∀ v : R.Idx (.letter ℓ) a b → ℂ, T *ᵥ ((R.gauge g).map p a b *ᵥ v) =
        ∑ k, (R.gauge g).map (P.leftAct ν hν ℓ hℓ) a b *ᵥ ((R.gauge g).J (.letter ν) (.letter ℓ) a b *ᵥ
          relTensorVec (I₁ := fun m => R.Idx (.letter ν) a m) (I₂ := fun m => R.Idx (.letter ℓ) m b) a (zl k)
            ((R.gauge g).map (P.rightAct ν' hν' ℓ hℓ) a b *ᵥ ((R.gauge g).J (.letter ℓ) (.letter ν') a b *ᵥ
              relTensorVec (I₁ := fun m => R.Idx (.letter ℓ) a m) (I₂ := fun m => R.Idx (.letter ν') m b) b
                ((R.gauge g).map p a b *ᵥ v) (zr k)))) := by
  set U := g.U (.letter ℓ) a b
  set T₀ := Uᴴ * T * U
  have hT₀ : T₀ * R.map p a b = R.map p a b * T₀ := by
    have e := congrArg (fun M => Uᴴ * M * U) hT
    simp only [Matrix.mul_assoc] at e ⊢
    rw [(g.U_unitary _ a b).1, Matrix.mul_one] at e
    rw [← Matrix.mul_assoc Uᴴ U, (g.U_unitary _ a b).1, Matrix.one_mul] at e
    simpa only [T₀, Matrix.mul_assoc] using e
  have hT₀v : ∀ w, T₀ *ᵥ w = Uᴴ *ᵥ (T *ᵥ (U *ᵥ w)) := fun w => by
    simp only [T₀, ← Matrix.mulVec_mulVec]
  obtain ⟨ν, hν, ν', hν', m, zl₀, zr₀, hl, hr, hTT⟩ := P.evenCommutant ℓ hℓ p hp a b T₀ hT₀
    (fun ν hν x v => by
      have e := hL ν hν (g.U (.letter ν) a a *ᵥ x) (U *ᵥ v)
      rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec,
        g.U_inv_mulVec, RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec,
        g.U_inv_mulVec] at e
      rw [hT₀v, e, g.U_inv_mulVec, ← hT₀v])
    (fun ν hν x v => by
      have e := hR ν hν (g.U (.letter ν) b b *ᵥ x) (U *ᵥ v)
      rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec,
        g.U_inv_mulVec, RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec,
        g.U_inv_mulVec] at e
      rw [hT₀v, e, g.U_inv_mulVec, ← hT₀v])
  refine ⟨ν, hν, ν', hν', m, fun k => g.U (.letter ν) a a *ᵥ zl₀ k, fun k => g.U (.letter ν') b b *ᵥ zr₀ k,
    fun k x => ?_, fun k x => ?_, fun v => ?_⟩
  · rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec, hl,
      RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec]
  · rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec, hr,
      RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec]
  · have hpv : (R.gauge g).map p a b *ᵥ v = U *ᵥ (R.map p a b *ᵥ (Uᴴ *ᵥ v)) :=
      RegularFibre.gauge_map_mulVec R g p a b v
    rw [hpv, RegularFibre.mulVec_U R g T, hTT, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RegularFibre.gauge_J_mulVec, g.U_inv_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec,
      RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, g.U_inv_mulVec,
      g.U_inv_mulVec, g.U_inv_mulVec]

/-- **The palette data without a fermion in a gauge.** -/
def gauge : PlainPalette (R.gauge g) line neutral evenSort reader where
  lineDim := P.lineDim
  gradeLabel W p hp b a a' h h' :=
    P.gradeLabel W p hp b a a' (RegularFibre.gauge_map_ne_zero R g h) (RegularFibre.gauge_map_ne_zero R g h')
  neutralDiagonal := P.neutralDiagonal
  leftAct := P.leftAct
  rightAct := P.rightAct
  neutralMul := P.neutralMul
  evenCommutant ℓ hℓ p hp a b T hT hL hR := P.evenCommutant_gauge g ℓ hℓ p hp a b T hT hL hR
  passage := P.passage
  passageNatural := P.passageNatural
  passageFlip ν hν ν' hν' b x y := by
    rw [RegularFibre.gauge_J_mulVec, RegularFibre.gauge_map_mulVec, g.U_inv_mulVec, P.passageFlip ν hν ν' hν' b,
      RegularFibre.gauge_J_mulVec]

/-- **The fibre of the palette data without a fermion**, with the coordinates of the regular fibre: the labelled fibre
`toLabelled`, with its data unfolded. -/
@[reducible] def fibre : LabelledSuperFibre F Lab line neutral evenSort reader where
  Idx := R.Idx
  idxFintype := R.idxFintype
  idxDecEq := R.idxDecEq
  parity _ _ _ := 1
  map f := R.map f
  J := R.J
  parity_involution := P.toLabelled.parity_involution
  parity_selfAdjoint := P.toLabelled.parity_selfAdjoint
  map_add := R.map_add
  map_smul := R.map_smul
  faithful := R.faithful
  map_one := R.map_one
  map_comp := R.map_comp
  map_adjoint := R.map_adjoint
  even := P.toLabelled.even
  j_unitary := R.j_unitary
  J_even := P.toLabelled.J_even
  j_natural := R.j_natural
  J_assoc := R.J_assoc
  unitPt := R.unitPt
  J_unitL := R.J_unitL
  J_unitR := R.J_unitR
  unit_dim := R.unit_dim
  closed := R.closed
  line_dim := P.lineDim
  grade_label := P.gradeLabel
  neutral_diagonal := P.neutralDiagonal
  passage := P.passage
  passage_natural := P.passageNatural
  passage_flip := P.toLabelled.passage_flip
  leftAct := P.leftAct
  rightAct := P.rightAct
  neutralMul := P.neutralMul
  even_commutant := P.evenCommutant
  fermion := none
  oneF _ h := absurd h (by simp)
  fermion_odd _ h := absurd h (by simp)
  fermion_unit _ h := absurd h (by simp)
  fermion_dim _ h := absurd h (by simp)
  fermion_grading _ h := absurd h (by simp)

end PlainPalette

end SymPlGH.Evaluation.Ordinary
