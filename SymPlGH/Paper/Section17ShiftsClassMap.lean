module

public import SymPlGH.Paper.Section17TrlBijection
public import SymPlGH.Evaluation.Ordinary.ProbeOrderLift
public import SymPlGH.Evaluation.Ordinary.ProbeOddRows
public import SymPlGH.Evaluation.Ordinary.Record.LineOddProbe
public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 17.8(i): each translation is the restriction of a class map

Lemma 17.8(i), for the translations `trl_ℓ = lineTransport ℓ` of the moment vectors of the line
letters, on the commutant `𝒜′ = probeComm` of the grades.

* `translation_classMap`: for every line letter there is a class map `T` on two colour wires (its
  flat rectangle is placed in the class library: a nonzero multiple of the value of a gadget) with
  `T vec(X) = vec(trl X)` for every `X ∈ 𝒜′`. It is the passage of the moment vector, read with
  both pairs of ports exchanged, after the projection `E` onto `vec(𝒜′)`.
* `ColourPassesUnchanged c u`: a colour wire passes the vector `u` of the group unchanged,
  `c (x ⊗ u) = u ⊗ x`; the all-ones vector of every group is such a vector
  (`passesUnchanged_one`).
* `translation_eq_self_of_inner`: if the moment vector has a nonzero inner product with a vector
  that the colour wire passes unchanged, its translation is the identity on `𝒜′`;
  `translation_ref_eq_self`: this is so for the moment vector of `μ_{r₀}` on the odd wire, whose
  entries have a nonzero sum.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType PlanarHom SymPlGH SymPlGH.ChannelProjection
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter lineTransport lineLetterPass lineLetter_laws
  lineLetterPass_eq_even lineLetterPass_eq_odd lineLetterPass_eq_dual lineLetterPass_eq_vanish
  probeTransport_empty_one odd_dualRep dualRep_live)
open scoped Matrix Kronecker

section Unchanged

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]
  {c : Y × Fin n → Fin n × Y → ℂ}

/-- **A colour wire passes the vector `u` of the group unchanged**: `c (x ⊗ u) = u ⊗ x` for every `x`,
in coordinates. -/
def ColourPassesUnchanged (c : Y × Fin n → Fin n × Y → ℂ) (u : Y → ℂ) : Prop :=
  ∀ (o : Y × Fin n) (e : Fin n), ∑ x, c o (e, x) * u x = if o.2 = e then u o.1 else 0

/-- **The all-ones vector of the group is passed unchanged.** -/
theorem passesUnchanged_one (h : CableLaws c) : ColourPassesUnchanged c (fun _ => (1 : ℂ)) := by
  rintro ⟨y, e'⟩ e
  have hs := h.sum_out e' e y
  calc ∑ x, c (y, e') (e, x) * 1 = ∑ x, star (c (x, e') (e, y)) :=
        Finset.sum_congr rfl fun x _ => by rw [mul_one, h.symm x e' e y]
    _ = star (∑ x, c (x, e') (e, y)) := (star_sum _ _).symm
    _ = _ := by rw [hs]; split_ifs <;> simp_all

/-- The adjoint of the passage carries `u ⊗ e_i` back to `e_i ⊗ u`, read in conjugate form. -/
theorem passesUnchanged_adj (h : CableLaws c) {u : Y → ℂ} (hu : ColourPassesUnchanged c u) (i j : Fin n)
    (x : Y) : ∑ z, c (z, i) (j, x) * star (u z) = if i = j then star (u x) else 0 := by
  have hU : ∀ x' : Y, ∑ o : Y × Fin n, star (c o (j, x)) * c o (i, x') =
      if (j, x) = (i, x') then 1 else 0 := by
    intro x'
    have := congrFun (congrFun h.unitary (j, x)) (i, x')
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have h1 : ∑ o : Y × Fin n, star (c o (j, x)) * ∑ x', c o (i, x') * u x' =
      if i = j then u x else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ x' : Y, ∑ o : Y × Fin n, star (c o (j, x)) * (c o (i, x') * u x') =
        (if (j, x) = (i, x') then 1 else 0) * u x' := fun x' => by
      rw [← hU x', Finset.sum_mul]
      exact Finset.sum_congr rfl fun o _ => by ring
    simp_rw [e]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Ne.symm hij, hij]
  have h2 : ∑ o : Y × Fin n, star (c o (j, x)) * ∑ x', c o (i, x') * u x' =
      ∑ z, star (c (z, i) (j, x)) * u z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hu]
      simp
    · intro e _ he
      rw [hu]
      simp [he]
    · simp
  calc ∑ z, c (z, i) (j, x) * star (u z) = star (∑ z, star (c (z, i) (j, x)) * u z) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [star_mul', star_star]
    _ = _ := by rw [← h2, h1]; split_ifs <;> simp

/-- **The blocks of the passage of a state, weighted by `u`**: `Σ_z conj u(z) W_z = ⟨u, t⟩ I`. -/
theorem sum_star_smul_cableBlock (h : CableLaws c) {u : Y → ℂ} (hu : ColourPassesUnchanged c u) (t : Y → ℂ) :
    ∑ z, star (u z) • cableBlock c t z = (∑ x, star (u x) * t x) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, cableBlock, Matrix.of_apply, cableW, smul_eq_mul,
    Matrix.one_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x : Y, ∑ z, star (u z) * (c (z, i) (j, x) * t x) =
      (∑ z, c (z, i) (j, x) * star (u z)) * t x := fun x => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp_rw [e, passesUnchanged_adj h hu]
  split_ifs <;> simp

/-- **The blocks of a state with a nonzero inner product with a vector passed unchanged lie in the
code.** -/
theorem cableBlock_mem_code (h : CableLaws c) {t : Y → ℂ} (hK : KrausProbeLaws C (cableBlock c t))
    {u : Y → ℂ} (hu : ColourPassesUnchanged c u) (hne : ∑ x, star (u x) * t x ≠ 0) (z : Y) :
    cableBlock c t z ∈ C.code := by
  set s : ℂ := ∑ x, star (u x) * t x
  have hsum := sum_star_smul_cableBlock h hu t
  have hadj : ∑ y, u y • (cableBlock c t y)ᴴ = star s • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have := congrArg Matrix.conjTranspose hsum
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_one] at this
    exact this
  have e : cableBlock c t z = (star s)⁻¹ • ∑ y, u y • ((cableBlock c t y)ᴴ * cableBlock c t z) := by
    simp_rw [← Matrix.smul_mul]
    rw [← Finset.sum_mul, hadj, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (star_ne_zero.mpr hne), one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hK.ret y z))

/-- **A state with a nonzero inner product with a vector passed unchanged has the identity
transport** on the commutant. -/
theorem probeTransport_eq_self_of_passesUnchanged (h : CableLaws c) {t : Y → ℂ}
    (hK : KrausProbeLaws C (cableBlock c t)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {u : Y → ℂ}
    (hu : ColourPassesUnchanged c u) (hne : ∑ x, star (u x) * t x ≠ 0) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) : probeTransport c t X = X :=
  probeTransport_eq_self_of_code hK transpose (fun z => cableBlock_mem_code h hK hu hne z) hX

end Unchanged

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- **Lemma 17.8(i), the class map**: for every line letter `ℓ` there is a class map `T` on two colour
wires, a matrix whose flat rectangle is placed in the class library, with `T vec(X) = vec(trl_ℓ X)`
for every `X` in the commutant `𝒜′` of the grades. -/
theorem translation_classMap (ℓ : LineLetter N) :
    ∃ T : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ,
      Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
        (T.submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) ∧
      ∀ X ∈ probeComm (liftAtoms L frt),
        T *ᵥ entries X = entries (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X) := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have gen : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (c : Y × Fin L.order → Fin L.order × Y → ℂ)
      (t : Y → ℂ), PlacedRectangular (classLibrary L) (RingHom.id ℂ)
        ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order))) →
      ∃ T : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ,
        Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
          (T.submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) ∧
        ∀ X ∈ probeComm (liftAtoms L frt), T *ᵥ entries X = entries (probeTransport c t X) :=
    fun c t P => ⟨_, ⟨transportPinchPlace (liftAtoms L frt) c t P FK⟩, fun X hX => by
      rw [← Matrix.mulVec_mulVec, pinch_mulVec_of_mem hX, transportMatrix_mulVec]⟩
  unfold lineTransport
  by_cases hW : ∃ a, liftMoment L a ((ℓ.1 : ℕ) + N) ≠ 0
  · by_cases hd : Even ((ℓ.1 : ℕ) + N)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
      rw [e]
      obtain ⟨P⟩ := letterChannel_placed L hdiag scale (evenLineT_placed L hdiag hd (by omega) hW)
        (codePK (liftAtoms L frt))
      exact gen _ _ P
    · have ho : Odd ((ℓ.1 : ℕ) + N) := Nat.not_even_iff_odd.mp hd
      by_cases hb : ℓ.2 = true
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
        rw [e]
        obtain ⟨P⟩ := pairChannel_placed L hdiag scale
          (dualLineT_placed L hdiag scale hr₀ (odd_dualRep L ho) hrh₀ hW₀ (dualRep_live L hW))
          (codePK (liftAtoms L frt))
        exact gen _ _ P
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
          (by simpa using hb)
        rw [e]
        obtain ⟨P⟩ := pairChannel_placed L hdiag scale (lineT_placed L hdiag hr₀ ho hrh₀ hW₀ hW)
          (codePK (liftAtoms L frt))
        exact gen _ _ P
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW
    rw [e]
    refine ⟨pinchChannel (liftAtoms L frt), ⟨pinchPlace (liftAtoms L frt) FK⟩, fun X hX => ?_⟩
    rw [pinch_mulVec_of_mem hX]
    exact congrArg entries (probeTransport_empty_one _ _ X).symm

/-- **Lemma 17.8(i), the identity translations**: if the moment vector of a line letter has a nonzero
inner product with a vector of its group that the colour wire passes unchanged, its translation is the
identity on the commutant of the grades. -/
theorem translation_eq_self_of_inner (ℓ : LineLetter N)
    (u : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
      (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word → ℂ)
    (hu : ColourPassesUnchanged (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
      (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word) u)
    (hne : ∑ x, star (u x) * (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x ≠ 0) :
    ∀ X ∈ probeComm (liftAtoms L frt), lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X = X :=
  fun _ hX => probeTransport_eq_self_of_passesUnchanged (wordCable_laws _ _ _)
    (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1 (liftAtoms_transpose L frt) hu hne hX

/-- **Lemma 17.8(i) at the odd wire**: the moment vector of `μ_{r₀}` on the odd wire, the state of the
line letter of degree `r₀` read along the line, has a nonzero inner product with the all-ones vector
of two colour wires, which is passed unchanged; so its translation is the identity. -/
theorem translation_ref_eq_self (ℓ : LineLetter N) (hℓ : (ℓ.1 : ℕ) + N = r₀) (hb : ℓ.2 = false) :
    ∀ X ∈ probeComm (liftAtoms L frt), lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X = X := by
  have hW : ∃ a, liftMoment L a ((ℓ.1 : ℕ) + N) ≠ 0 := hℓ ▸ hW₀
  have hd : ¬ Even ((ℓ.1 : ℕ) + N) := by
    rw [hℓ]
    exact Nat.not_even_iff_odd.mpr hr₀
  obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
  have hs : ∑ p, lineT L r₀ ((ℓ.1 : ℕ) + N) p ≠ 0 := by
    rw [hℓ]
    exact lineT_self_sum_ne_zero L hW₀
  intro X hX
  have hK := (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
  unfold lineTransport
  rw [e] at hK ⊢
  refine probeTransport_eq_self_of_passesUnchanged (wordCable_laws _ _ pair) hK (liftAtoms_transpose L frt)
    (passesUnchanged_one (wordCable_laws _ _ pair)) ?_ hX
  convert hs using 1
  simp only [star_one, one_mul]
  rfl

end SymPlGH.Paper.OddMoment
