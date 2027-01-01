module

public import SymPlGH.Paper.ProcedureOrdinary

@[expose] public section

attribute [local simp] Function.swap

/-!
# What a block determines: two normal forms of one block

Let a block (a zero-free table `A`, nonbipartite or bipartite) have two normal
forms `F` and `F'`. The twin classes of `A` are its classes of proportional
rows and of proportional columns; they belong to the block.

* **The magnitudes** (`BipartiteNormalForm.exists_rowMagnitude_rowPhase`): there
  are a number `c ≠ 0`, a root of unity `w(ρ)` for each magnitude `ρ` of `F` and
  a root of unity `γ_C` for each twin class `C` of rows such that every row `x`
  of the class `C` has the magnitude `w(ρ(x)) ρ(x) / c` and the phase
  `γ_C θ_x / w(ρ(x))` in `F'`, where `ρ(x)` and `θ_x` are its magnitude and
  phase in `F`; likewise on the columns. The two forms have the same number of
  twins on each side, and on each twin class the twin numbers of `F'` are a
  renumbering of those of `F` (`BipartiteNormalForm.exists_rowTwin_equiv`).
* **The partitions** (part (a) of the theorem on what a block determines): the
  twin classes, the partition of the twin classes of each side into the sets
  with one bit vector and into the sets with one index, the number `e` of bits
  and the order `m` of the Hadamard factor are the same for `F` and `F'`
  (`BipartiteNormalForm.rowsProportional_iff_rowColour`,
  `BipartiteNormalForm.rowBits_eq_iff`, `BipartiteNormalForm.rowIndex_eq_iff`,
  `BipartiteNormalForm.bits_eq`, `BipartiteNormalForm.order_eq`).
* **The bit vectors** (part (b)): there are a permutation `σ` of the bits and
  `b, b' ∈ 𝔽₂^e` such that a row with bit vector `s` in `F` has the bit vector
  `σ(s) + b` in `F'`, and a column with bit vector `s'` has `σ(s') + b'`, where
  `σ(s)_{σ(j)} = s_j` (`BipartiteNormalForm.exists_bits_affine`); the indices
  change by a bijection on each side (`BipartiteNormalForm.exists_index_equiv`).
* For a nonbipartite block the same holds with one translation `b` for both
  sides and one bijection of the indices (`NormalForm.exists_bits_affine`,
  `NormalForm.exists_index_equiv` and the other `NormalForm` statements below).

The proof divides the magnitudes of `F'` out of the block. The magnitudes of
`F'` are aligned (`alignedMagnitudes_form`), so they are a rescaling of those
of `F` (`AlignedMagnitudes.scale`); the quotient table then has the reduced
presentations given by `F` and by `F'`, and the rigidity of reduced
presentations relates their words and indices (`exists_relabel`, applied to
the labelling read off `F'`).
-/

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices SymPlGH.Paper.Procedure
open SymPlGH.Paper.Procedure.BipartiteData
open scoped BigOperators

variable {l r q : ℕ}

/-- A Boolean bit read in `𝔽₂`: if `decide (u = 1) = decide (s = 1) xor b` then
`u = s + b`. -/
theorem fin2_eq_add_of_decide (u s : Fin 2) (b : Bool)
    (h : decide (u = 1) = xor (decide (s = 1)) b) : u = s + boolBit b := by
  revert u s b
  decide

namespace BipartiteNormalForm

variable {A : Fin l → Fin r → ℂ} (F F' : BipartiteNormalForm A)

/-- The bit vectors and indices of `F'` as a relabelling of those of `F`. -/
def relabelOf : Relabel F (labellingOfForm F') :=
  Classical.choice (exists_relabel (F := F) (classPass_ofForm F') (quotientSpec_ofForm F'))

theorem rw_relabelOf (x : Fin l) :
    rw F' x = relabelWord (F.relabelOf F').perm (F.relabelOf F').rowShift (rw F x) :=
  (F.relabelOf F').rowWord x

theorem cw_relabelOf (y : Fin r) :
    cw F' y = relabelWord (F.relabelOf F').perm (F.relabelOf F').colShift (cw F y) :=
  (F.relabelOf F').colWord y

/-- The bit `σ(j)` of a word of `F'` from the bit `j` of the word of `F`. -/
theorem bit_of_relabel {e e' : ℕ} (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (s : Fin e → Fin 2)
    (s' : Fin e' → Fin 2) (h : (fun j => decide (s' j = 1)) = relabelWord π t fun j => decide (s j = 1))
    (j : Fin e) : s' (π j) = s j + boolBit (t (π j)) := by
  have hj := congrFun h (π j)
  simp only [relabelWord, Equiv.symm_apply_apply] at hj
  exact fin2_eq_add_of_decide _ _ _ hj

/-- **The bit vectors of two normal forms** (part (b) of the theorem on what a
block determines): one permutation `σ` of the bits and translations `b`, `b'`
carry the bit vectors of `F` to those of `F'`, `s ↦ σ(s) + b` on the rows and
`s' ↦ σ(s') + b'` on the columns, with `σ(s)_{σ(j)} = s_j`. -/
theorem exists_bits_affine :
    ∃ (σ : Fin F.bits ≃ Fin F'.bits) (b b' : Fin F'.bits → Fin 2),
      (∀ x j, (F'.rowColour x).1 (σ j) = (F.rowColour x).1 j + b (σ j)) ∧
        ∀ y j, (F'.colColour y).1 (σ j) = (F.colColour y).1 j + b' (σ j) :=
  ⟨(F.relabelOf F').perm, fun j => boolBit ((F.relabelOf F').rowShift j),
    fun j => boolBit ((F.relabelOf F').colShift j),
    fun x j => bit_of_relabel _ _ _ _ (F.rw_relabelOf F' x) j,
    fun y j => bit_of_relabel _ _ _ _ (F.cw_relabelOf F' y) j⟩

/-- **The indices of two normal forms**: a bijection of the indices on each
side carries the indices of `F` to those of `F'`. -/
theorem exists_index_equiv :
    ∃ α α' : Fin F.order ≃ Fin F'.order, (∀ x, (F'.rowColour x).2.1 = α (F.rowColour x).2.1) ∧
      ∀ y, (F'.colColour y).2.1 = α' (F.colColour y).2.1 :=
  ⟨(F.relabelOf F').rowIdx, (F.relabelOf F').colIdx, (F.relabelOf F').rowIndex,
    (F.relabelOf F').colIndex⟩

/-- **The number of bits is the same for every normal form.** -/
theorem bits_eq : F.bits = F'.bits := by
  have h := Fintype.card_congr (F.relabelOf F').perm
  simp only [Fintype.card_fin] at h
  exact h

/-- **The order of the Hadamard factor is the same for every normal form.** -/
theorem order_eq : F.order = F'.order := by
  have h := Fintype.card_congr (F.relabelOf F').rowIdx
  simp only [Fintype.card_fin] at h
  exact h

theorem affine_eq_iff {e e' : ℕ} (σ : Fin e ≃ Fin e') (b : Fin e' → Fin 2) (s₁ s₂ : Fin e → Fin 2)
    (u₁ u₂ : Fin e' → Fin 2) (h₁ : ∀ j, u₁ (σ j) = s₁ j + b (σ j))
    (h₂ : ∀ j, u₂ (σ j) = s₂ j + b (σ j)) : s₁ = s₂ ↔ u₁ = u₂ := by
  constructor
  · rintro rfl
    funext j'
    rw [← σ.apply_symm_apply j', h₁, h₂]
  · rintro rfl
    funext j
    exact add_right_cancel ((h₁ j).symm.trans (h₂ j))

/-- **The partition of the rows by bit vectors is the same for every normal
form.** -/
theorem rowBits_eq_iff (x x' : Fin l) :
    (F.rowColour x).1 = (F.rowColour x').1 ↔ (F'.rowColour x).1 = (F'.rowColour x').1 := by
  obtain ⟨σ, b, -, hb, -⟩ := F.exists_bits_affine F'
  exact affine_eq_iff σ b _ _ _ _ (hb x) (hb x')

/-- **The partition of the columns by bit vectors is the same for every normal
form.** -/
theorem colBits_eq_iff (y y' : Fin r) :
    (F.colColour y).1 = (F.colColour y').1 ↔ (F'.colColour y).1 = (F'.colColour y').1 := by
  obtain ⟨σ, -, b', -, hb'⟩ := F.exists_bits_affine F'
  exact affine_eq_iff σ b' _ _ _ _ (hb' y) (hb' y')

/-- **The partition of the rows by indices is the same for every normal form.** -/
theorem rowIndex_eq_iff (x x' : Fin l) :
    (F.rowColour x).2.1 = (F.rowColour x').2.1 ↔ (F'.rowColour x).2.1 = (F'.rowColour x').2.1 := by
  obtain ⟨α, -, hα, -⟩ := F.exists_index_equiv F'
  rw [hα, hα, α.apply_eq_iff_eq]

/-- **The partition of the columns by indices is the same for every normal
form.** -/
theorem colIndex_eq_iff (y y' : Fin r) :
    (F.colColour y).2.1 = (F.colColour y').2.1 ↔ (F'.colColour y).2.1 = (F'.colColour y').2.1 := by
  obtain ⟨-, α', -, hα'⟩ := F.exists_index_equiv F'
  rw [hα', hα', α'.apply_eq_iff_eq]

theorem rw_eq_iff (x x' : Fin l) : rw F x = rw F x' ↔ (F.rowColour x).1 = (F.rowColour x').1 := by
  rw [colourWord_eq_iff, show (fun j => boolBit (rw F x' j)) = (F.rowColour x').1 from
    boolBit_decide_fun _]

theorem cw_eq_iff (y y' : Fin r) : cw F y = cw F y' ↔ (F.colColour y).1 = (F.colColour y').1 := by
  rw [colourWord_eq_iff, show (fun j => boolBit (cw F y' j)) = (F.colColour y').1 from
    boolBit_decide_fun _]

/-- **The twin classes of the rows** are the classes of proportional rows: the
sets of rows with one bit vector and one index. -/
theorem rowsProportional_iff_rowColour (x x' : Fin l) :
    RowsProportional A x x' ↔
      (F.rowColour x).1 = (F.rowColour x').1 ∧ (F.rowColour x).2.1 = (F.rowColour x').2.1 := by
  rw [rowsProportional_iff_form F, F.rw_eq_iff, and_comm]
  rfl

/-- **The twin classes of the columns** are the classes of proportional
columns: the sets of columns with one bit vector and one index. -/
theorem colsProportional_iff_colColour (y y' : Fin r) :
    RowsProportional (transposeTable A) y y' ↔
      (F.colColour y).1 = (F.colColour y').1 ∧ (F.colColour y).2.1 = (F.colColour y').2.1 :=
  F.transposeForm.rowsProportional_iff_rowColour y y'

/-- **The twin classes of the rows are the same for every normal form.** -/
theorem rowClass_iff (x x' : Fin l) :
    ((F.rowColour x).1 = (F.rowColour x').1 ∧ (F.rowColour x).2.1 = (F.rowColour x').2.1) ↔
      ((F'.rowColour x).1 = (F'.rowColour x').1 ∧ (F'.rowColour x).2.1 = (F'.rowColour x').2.1) := by
  rw [← F.rowsProportional_iff_rowColour, ← F'.rowsProportional_iff_rowColour]

/-- **The twin classes of the columns are the same for every normal form.** -/
theorem colClass_iff (y y' : Fin r) :
    ((F.colColour y).1 = (F.colColour y').1 ∧ (F.colColour y).2.1 = (F.colColour y').2.1) ↔
      ((F'.colColour y).1 = (F'.colColour y').1 ∧ (F'.colColour y).2.1 = (F'.colColour y').2.1) := by
  rw [← F.colsProportional_iff_colColour, ← F'.colsProportional_iff_colColour]

/-! ### The magnitudes -/

/-- The magnitudes of `F'` on the rows as a rescaling of those of `F`. -/
def rowScaleOf : MagScale (rm F') (rm F) := (alignedMagnitudes_form F').scale F

/-- The quotient of a row by a twin, read in one normal form. -/
theorem twin_quotient {x x' : Fin l} (h : RowsProportional A x x') :
    rm F x * rp F x * (rm F' x' * rp F' x') = rm F x' * rp F x' * (rm F' x * rp F' x) := by
  have hF := (rowsProportional_iff_form F x x').mp h
  have hF' := (rowsProportional_iff_form F' x x').mp h
  set y : Fin r := colOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.colTwins_pos⟩
  set P := F.scale * wordFactor F.coupling (rw F x) (cw F y) * F.hadamard (ri F x) (ci F y) *
    cm F y * cp F y
  set P' := F'.scale * wordFactor F'.coupling (rw F' x) (cw F' y) * F'.hadamard (ri F' x) (ci F' y) *
    cm F' y * cp F' y
  have e1 : P * (rm F x * rp F x) = P' * (rm F' x * rp F' x) := by
    have a := entry_colour F x y
    rw [entry_colour F' x y] at a
    linear_combination -a
  have e2 : P * (rm F x' * rp F x') = P' * (rm F' x' * rp F' x') := by
    have a := entry_colour F x' y
    rw [entry_colour F' x' y, ← hF.1, ← hF.2, ← hF'.1, ← hF'.2] at a
    linear_combination -a
  have hP : P ≠ 0 := by
    have := F.scale_ne_zero
    have := wordFactor_ne_zero F.coupling_ne_zero (rw F x) (cw F y)
    have := (F.hadamard_isRootHadamard.1 (ri F x) (ci F y)).isUnit.ne_zero
    have := cm_ne_zero F y
    have := (cp_torsion F y).isUnit.ne_zero
    positivity
  have hP' : P' ≠ 0 := by
    have := F'.scale_ne_zero
    have := wordFactor_ne_zero F'.coupling_ne_zero (rw F' x) (cw F' y)
    have := (F'.hadamard_isRootHadamard.1 (ri F' x) (ci F' y)).isUnit.ne_zero
    have := cm_ne_zero F' y
    have := (cp_torsion F' y).isUnit.ne_zero
    positivity
  apply mul_left_cancel₀ (mul_ne_zero hP hP')
  linear_combination (P' * (rm F' x' * rp F' x')) * e1 - (P' * (rm F' x * rp F' x)) * e2

/-- **The magnitudes of two normal forms, on the rows**: there are a number
`c ≠ 0`, roots of unity `w(ρ)`, one for each magnitude `ρ` of `F`, and roots of
unity `γ_C`, one for each twin class `C` of rows (equal on proportional rows),
such that every row `x` has the magnitude `w(ρ(x)) ρ(x) / c` and the phase
`γ_C θ_x / w(ρ(x))` in `F'`, where `ρ(x)` and `θ_x` are its magnitude and phase
in `F`. -/
theorem exists_rowMagnitude_rowPhase :
    ∃ (c : ℂ) (w : ℂ → ℂ) (γ : Fin l → ℂ), c ≠ 0 ∧ (∀ v, IsOfFinOrder (w v)) ∧
      (∀ x, IsOfFinOrder (γ x)) ∧ (∀ x x', RowsProportional A x x' → γ x = γ x') ∧
      ∀ x, colourMag F'.rowColour F'.rowMagnitude x =
          w (colourMag F.rowColour F.rowMagnitude x) / c * colourMag F.rowColour F.rowMagnitude x ∧
        colourPhase F'.rowColour F'.rowPhase x =
          γ x / w (colourMag F.rowColour F.rowMagnitude x) * colourPhase F.rowColour F.rowPhase x := by
  set R := F.rowScaleOf F'
  have hφ : ∀ v, R.φ v ≠ 0 := fun v => (R.φ_torsion v).isUnit.ne_zero
  refine ⟨R.c⁻¹, R.φ, fun x => R.φ (rm F x) * rp F' x / rp F x, inv_ne_zero R.c_ne_zero,
    R.φ_torsion, fun x => tors_div ((R.φ_torsion _).mul (rp_torsion F' x)) (rp_torsion F x),
    fun x x' h => ?_, fun x => ⟨?_, ?_⟩⟩
  · have q := F.twin_quotient F' h
    have ex := R.eq x
    have ex' := R.eq x'
    rw [ex, ex'] at q
    have h1 := (rp_torsion F x).isUnit.ne_zero
    have h2 := (rp_torsion F x').isUnit.ne_zero
    have h3 := rm_ne_zero F x
    have h4 := rm_ne_zero F x'
    have h5 := R.c_ne_zero
    rw [div_eq_div_iff h1 h2]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h3 h4) h5)
    linear_combination -q
  · change rm F' x = R.φ (rm F x) / R.c⁻¹ * rm F x
    rw [R.eq x, div_inv_eq_mul]
    ring
  · change rp F' x = R.φ (rm F x) * rp F' x / rp F x / R.φ (rm F x) * rp F x
    have h1 := (rp_torsion F x).isUnit.ne_zero
    have h2 := hφ (rm F x)
    field_simp

/-- **The magnitudes of two normal forms, on the columns** (the statement on
the rows for the transposed block). -/
theorem exists_colMagnitude_colPhase :
    ∃ (c : ℂ) (w : ℂ → ℂ) (γ : Fin r → ℂ), c ≠ 0 ∧ (∀ v, IsOfFinOrder (w v)) ∧
      (∀ y, IsOfFinOrder (γ y)) ∧
      (∀ y y', RowsProportional (transposeTable A) y y' → γ y = γ y') ∧
      ∀ y, colourMag F'.colColour F'.colMagnitude y =
          w (colourMag F.colColour F.colMagnitude y) / c * colourMag F.colColour F.colMagnitude y ∧
        colourPhase F'.colColour F'.colPhase y =
          γ y / w (colourMag F.colColour F.colMagnitude y) * colourPhase F.colColour F.colPhase y :=
  F.transposeForm.exists_rowMagnitude_rowPhase F'.transposeForm

/-! ### The twins -/

/-- The rows of one twin class are the rows of one bit vector and one index in
either form. -/
theorem rowClass_filter_eq (x₀ : Fin l) :
    (Finset.univ.filter fun x => ri F x = ri F x₀ ∧ rw F x = rw F x₀) =
      Finset.univ.filter fun x => ri F' x = ri F' x₀ ∧ rw F' x = rw F' x₀ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← rowsProportional_iff_form F, rowsProportional_iff_form F']

/-- **The number of twins of the rows is the same for every normal form.** -/
theorem rowTwins_eq : F.rowTwins = F'.rowTwins := by
  set x₀ : Fin l := rowOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩
  rw [← fibre_card_rows F (ri F x₀) (rw F x₀), ← fibre_card_rows F' (ri F' x₀) (rw F' x₀),
    F.rowClass_filter_eq F' x₀]

/-- **The number of twins of the columns is the same for every normal form.** -/
theorem colTwins_eq : F.colTwins = F'.colTwins :=
  F.transposeForm.rowTwins_eq F'.transposeForm

/-- **Two normal forms number the twins of a class of rows by a bijection**: on
the twin class of the rows with bit vector `s` and index `a` in `F`, the twin
number in `F'` is a bijection `τ` of the twin numbers. -/
theorem exists_rowTwin_equiv (s : Fin F.bits → Fin 2) (a : Fin F.order) :
    ∃ τ : Fin F.rowTwins ≃ Fin F'.rowTwins,
      ∀ k, (F'.rowColour (F.rowColour.symm (s, a, k))).2.2 = τ k := by
  set τ₀ : Fin F.rowTwins → Fin F'.rowTwins := fun k => (F'.rowColour (F.rowColour.symm (s, a, k))).2.2
  have inj : Function.Injective τ₀ := by
    intro k k' h
    have same : (F.rowColour (F.rowColour.symm (s, a, k))).1 =
        (F.rowColour (F.rowColour.symm (s, a, k'))).1 ∧
          (F.rowColour (F.rowColour.symm (s, a, k))).2.1 =
            (F.rowColour (F.rowColour.symm (s, a, k'))).2.1 := by
      simp
    obtain ⟨h1, h2⟩ := (F.rowClass_iff F' _ _).mp same
    have e : F'.rowColour (F.rowColour.symm (s, a, k)) = F'.rowColour (F.rowColour.symm (s, a, k')) :=
      Prod.ext h1 (Prod.ext h2 h)
    have := F.rowColour.symm.injective (F'.rowColour.injective e)
    simpa using this
  have bij : Function.Bijective τ₀ :=
    (Fintype.bijective_iff_injective_and_card τ₀).mpr ⟨inj, by simp [F.rowTwins_eq F']⟩
  exact ⟨Equiv.ofBijective τ₀ bij, fun k => rfl⟩

/-- **Two normal forms number the twins of a class of columns by a
bijection.** -/
theorem exists_colTwin_equiv (s : Fin F.bits → Fin 2) (a : Fin F.order) :
    ∃ τ : Fin F.colTwins ≃ Fin F'.colTwins,
      ∀ k, (F'.colColour (F.colColour.symm (s, a, k))).2.2 = τ k :=
  F.transposeForm.exists_rowTwin_equiv F'.transposeForm s a

end BipartiteNormalForm

/-! ### Nonbipartite blocks -/

namespace NormalForm

variable {A : Fin q → Fin q → ℂ} (F F' : NormalForm A)

/-- **The bit vectors of two normal forms of a nonbipartite block** (part (b)
of the theorem on what a block determines): one permutation `σ` of the bits and
one translation `b` carry the bit vectors of `F` to those of `F'`,
`s ↦ σ(s) + b`, with `σ(s)_{σ(j)} = s_j`. -/
theorem exists_bits_affine :
    ∃ (σ : Fin F.bits ≃ Fin F'.bits) (b : Fin F'.bits → Fin 2),
      ∀ x j, (F'.colour x).1 (σ j) = (F.colour x).1 j + b (σ j) := by
  obtain ⟨σ, b, -, hb, -⟩ := F.toBipartite.exists_bits_affine F'.toBipartite
  exact ⟨σ, b, hb⟩

/-- **The indices of two normal forms of a nonbipartite block** change by one
bijection. -/
theorem exists_index_equiv :
    ∃ α : Fin F.order ≃ Fin F'.order, ∀ x, (F'.colour x).2.1 = α (F.colour x).2.1 := by
  obtain ⟨α, -, hα, -⟩ := F.toBipartite.exists_index_equiv F'.toBipartite
  exact ⟨α, hα⟩

/-- **The number of bits is the same for every normal form.** -/
theorem bits_eq : F.bits = F'.bits := F.toBipartite.bits_eq F'.toBipartite

/-- **The order of the Hadamard factor is the same for every normal form.** -/
theorem order_eq : F.order = F'.order := F.toBipartite.order_eq F'.toBipartite

/-- **The number of twins is the same for every normal form.** -/
theorem twins_eq : F.twins = F'.twins := F.toBipartite.rowTwins_eq F'.toBipartite

/-- **The twin classes** of a nonbipartite block in normal form are its classes
of proportional rows: the sets of colours with one bit vector and one index. -/
theorem rowsProportional_iff_colour (x x' : Fin q) :
    RowsProportional A x x' ↔ (F.colour x).1 = (F.colour x').1 ∧ (F.colour x).2.1 = (F.colour x').2.1 :=
  F.toBipartite.rowsProportional_iff_rowColour x x'

/-- **The twin classes are the same for every normal form.** -/
theorem class_iff (x x' : Fin q) :
    ((F.colour x).1 = (F.colour x').1 ∧ (F.colour x).2.1 = (F.colour x').2.1) ↔
      ((F'.colour x).1 = (F'.colour x').1 ∧ (F'.colour x).2.1 = (F'.colour x').2.1) :=
  F.toBipartite.rowClass_iff F'.toBipartite x x'

/-- **The partition by bit vectors is the same for every normal form.** -/
theorem bits_eq_iff (x x' : Fin q) :
    (F.colour x).1 = (F.colour x').1 ↔ (F'.colour x).1 = (F'.colour x').1 :=
  F.toBipartite.rowBits_eq_iff F'.toBipartite x x'

/-- **The partition by indices is the same for every normal form.** -/
theorem index_eq_iff (x x' : Fin q) :
    (F.colour x).2.1 = (F.colour x').2.1 ↔ (F'.colour x).2.1 = (F'.colour x').2.1 :=
  F.toBipartite.rowIndex_eq_iff F'.toBipartite x x'

/-- **The magnitudes of two normal forms of a nonbipartite block**: there are a
number `c ≠ 0`, roots of unity `w(ρ)`, one for each magnitude `ρ` of `F`, and
roots of unity `γ_C`, one for each twin class `C` (equal on proportional rows),
such that every colour `x` has the magnitude `w(ρ(x)) ρ(x) / c` and the phase
`γ_C θ_x / w(ρ(x))` in `F'`. -/
theorem exists_magnitude_phase :
    ∃ (c : ℂ) (w : ℂ → ℂ) (γ : Fin q → ℂ), c ≠ 0 ∧ (∀ v, IsOfFinOrder (w v)) ∧
      (∀ x, IsOfFinOrder (γ x)) ∧ (∀ x x', RowsProportional A x x' → γ x = γ x') ∧
      ∀ x, colourMag F'.colour F'.magnitude x =
          w (colourMag F.colour F.magnitude x) / c * colourMag F.colour F.magnitude x ∧
        colourPhase F'.colour F'.phase x =
          γ x / w (colourMag F.colour F.magnitude x) * colourPhase F.colour F.phase x :=
  F.toBipartite.exists_rowMagnitude_rowPhase F'.toBipartite

/-- **Two normal forms number the twins of a class by a bijection.** -/
theorem exists_twin_equiv (s : Fin F.bits → Fin 2) (a : Fin F.order) :
    ∃ τ : Fin F.twins ≃ Fin F'.twins, ∀ k, (F'.colour (F.colour.symm (s, a, k))).2.2 = τ k :=
  F.toBipartite.exists_rowTwin_equiv F'.toBipartite s a

end NormalForm

end SymPlGH.Paper
