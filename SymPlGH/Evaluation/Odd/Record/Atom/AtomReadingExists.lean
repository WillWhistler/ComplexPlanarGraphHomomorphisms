module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCoords

@[expose] public section

attribute [local simp] Function.swap

/-!
# Every atom carries a reading of the whole neutral maps

Lemma 15.17 (on each simple component of the endomorphisms of the unit the verification category
carries the graded fibre functor of Theorem 13.32, with standard positive bends, and `H_Y = End(S_Y)`,
`dim S_Y = d_B`), Lemma 15.16 (the faithful symmetric `*`-functor `ω`), Lemma 15.24
(the curl and the graded dimensions of a letter).

The coordinate reading `AtomWord.Phi` of the maps of the neutral category at an atom descends to the complex readings
of the neutral maps at the atom (`AtomDatum.thetaL`: the value at the unit, projected onto the matrices of the maps of
the category along a chosen complement; it is injective on the span of the complex readings of the neutral maps,
`AtomDatum.thetaL_injective`).

`WholeLifts.exists_atomReading`: at an atom inside the incidence of the types of the pieces, the field splitting the
scalar algebra, a unitary super fibre of the ranges (`AtomWord.exists_unitarySuperFibre`) with charts of the letter
algebras with the even indices first (`AtomWord.exists_atomChart`) gives a reading `AtomReading` satisfying its laws:
the twists are the differences of the even and the odd spin dimensions, their squares the loops
(`AtomWord.trace_γ_of_loop`); the reading is a faithful even `*`-functor, monoidal, reading the products, the units and
the crossings of the whole letters as `siteMul`, `siteUnit` and `siteSwap`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace AtomDatum

open AtomWord

variable {D : AtomDatum laws}

variable (D) in
/-- The matrix of a map of the neutral category at the atom. -/
def matV (U V : List (Fin D.p)) :
    ((⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) →ₗ[ℂ]
      Matrix (R.Reg × WordIdx R.letterDim (D.wd V)) (R.Reg × WordIdx R.letterDim (D.wd U)) ℂ :=
  (Chains.BimCat.matLinear (D.obj U) (D.obj V)).comp (D.homSpan U V).subtype

/-- The matrix of maps of the neutral category between two words is injective. -/
theorem matV_injective (U V : List (Fin D.p)) : Function.Injective (matV D U V) :=
  fun _ _ h => Subtype.ext (Chains.BimCat.mat_injective h)

/-- The matrix of the map attached to a neutral map is the atom coordinate of its complexification. -/
theorem matV_ofAt {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f) :
    matV D U V (ofAt f hf) = VWord.atC laws (cplx f) := by
  rw [VWord.atC_cplx]
  rfl

variable (D) in
/-- **The descent of complex readings to maps of the neutral category at the atom**: the value at the unit,
projected onto the matrices of the maps along a chosen complement. -/
def thetaL (U V : List (Fin D.p)) : R.OMapC (D.wd U) (D.wd V) →ₗ[ℂ] ((⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) :=
  (LinearMap.linearProjOfIsCompl _ (matV D U V) (matV_injective U V)
    (Submodule.exists_isCompl (LinearMap.range (matV D U V))).choose_spec).comp (VWord.atC laws)

/-- The inverse reading sends the complexification of a neutral map to the attached map. -/
theorem thetaL_ofAt {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f) :
    thetaL D U V (cplx f) = ofAt f hf := by
  rw [thetaL, LinearMap.comp_apply, ← matV_ofAt f hf, LinearMap.linearProjOfIsCompl_apply_left]

variable (D) in
/-- The complex span of the readings of the neutral maps at the atom. -/
def cspan (U V : List (Fin D.p)) : Submodule ℂ (R.OMapC (D.wd U) (D.wd V)) :=
  Submodule.span ℂ {w | ∃ (f : R.OMap (D.wd U) (D.wd V)) (_ : D.At f), cplx f = w}

/-- An element of the complex span is recovered from its atom coordinates. -/
theorem cspan_eq_lxC {U V : List (Fin D.p)} {w : R.OMapC (D.wd U) (D.wd V)} (hw : w ∈ D.cspan U V) :
    w = VWord.lxC laws (VWord.atC laws w) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact VWord.cplx_eq_lxC hf.1.1.1
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, map_add, ← h1, ← h2]
  | smul c x _ h1 => rw [map_smul, map_smul, ← h1]

/-- The atom coordinates of an element of the complex span lie in the range of the matrix of maps. -/
theorem atC_mem_range {U V : List (Fin D.p)} {w : R.OMapC (D.wd U) (D.wd V)} (hw : w ∈ D.cspan U V) :
    VWord.atC laws w ∈ LinearMap.range (matV D U V) := by
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨f, hf, rfl⟩ := hx; exact ⟨ofAt f hf, matV_ofAt f hf⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- **The descent is injective on the span of the neutral maps at the atom.** -/
theorem thetaL_injective {U V : List (Fin D.p)} {w : R.OMapC (D.wd U) (D.wd V)} (hw : w ∈ D.cspan U V)
    (h0 : thetaL D U V w = 0) : w = 0 := by
  obtain ⟨x, hx⟩ := atC_mem_range hw
  have hx0 : x = 0 := by
    rw [thetaL, LinearMap.comp_apply, ← hx, LinearMap.linearProjOfIsCompl_apply_left] at h0
    exact h0
  rw [cspan_eq_lxC hw, ← hx, hx0, map_zero, map_zero]

end AtomDatum

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws} (ω : UnitarySuperFibre (Ranges D) (rangesDagger D)) {par : Fin D.p → ℕ → ZMod 2}
  (Wa : ∀ a : Fin D.p, Matrix (Overlap.SiteIdx (sites D par) a) (Fin (ω.n (XR D [a]))) ℂ)

/-- **The reading of the complex readings of the neutral maps at the atom**: the descent followed by the coordinate
reading. -/
def omegaA (U V : List (Fin D.p)) : R.OMapC (D.wd U) (D.wd V) →ₗ[ℂ] SiteMatrix ℂ (sites D par) U V :=
  (PhiL ω Wa U V).comp (thetaL D U V)

/-- The coordinates of the complexification of a neutral map are the matrix of the attached map. -/
theorem omegaA_cplx {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f) :
    omegaA ω Wa U V (cplx f) = Phi ω Wa (ofAt f hf) := by
  rw [omegaA, LinearMap.comp_apply, thetaL_ofAt f hf, PhiL_apply]

end AtomWord

namespace RecordDatum.WholeLifts

open AtomWord AtomDatum

variable {W : R.WholeLifts laws} {p : ℕ}

/-- **A reading at an atom exists** (Lemma 15.16): at an atom inside the incidence
of the types of the pieces, when the field splits the scalar algebra, there are parities of the spin spaces and a
reading of the neutral maps at the atom satisfying the laws of `AtomReading`. -/
theorem exists_atomReading (hW : W.Laws) (hsplit : W.Split) (ty : Fin p → W.T) (sp : Fin p → ℕ)
    (hsp : sp = W.dim ∘ ty) (e : W.Atom) (hinc : ∀ a, R.prod e.1 (W.inc (ty a)) = e.1) :
    ∃ (par : Fin p → ℕ → ZMod 2) (ρ : W.AtomReading ty sp par e), ρ.Laws := by
  subst hsp
  let D : AtomDatum laws := ⟨W, hW, p, ty, e.1, e.2⟩
  obtain ⟨ω⟩ := AtomWord.exists_unitarySuperFibre (D := D) hsplit
  have hch : ∀ a : Fin p, ∃ t : ℕ, t ≤ W.dim (ty a) ∧ Even (W.dim (ty a) + t) ∧
      (ω.γ (XR D [a])).trace = (t : ℂ) ^ 2 ∧ Nonempty (AtomChart ω a (evenFirst (W.dim (ty a)) t)) :=
    fun a => exists_atomChart (D := D) a (hinc a)
  choose t ht hte htr hcharts using hch
  let par : Fin p → ℕ → ZMod 2 := fun a i => if 2 * i < W.dim (ty a) + t a then 0 else 1
  let ch : ∀ a, AtomChart ω a (fun i => par a i.val) := fun a => (hcharts a).some
  let Wa := chartWa (D := D) ω (par := par) ch
  have hWa : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1 := chartWa_unitary ω ch
  have hpar : ∀ a, Wa a * ω.γ (XR D [a]) * (Wa a)ᴴ = siteSign par a := chartWa_parity ω ch
  refine ⟨par, ⟨t, fun U V => omegaA ω Wa U V⟩, ?_⟩
  refine
    { spin_eq := rfl
      twist_sq := fun a => ?_
      twist_le := fun a => ⟨ht a, hte a⟩
      parity_eq := fun a i => rfl
      omega_comp := fun {U V X} f g hf hg => ?_
      omega_id := fun U => ?_
      omega_tensor := fun {U V U' V'} f g hf hg => ?_
      omega_adj := fun {U V} f hf => ?_
      omega_mul := fun a => ?_
      omega_unit := fun a => ?_
      omega_cross := fun a c => ?_
      omega_even := fun {U V} f hf => ?_
      omega_faithful := fun {U V} s z hs h0 => ?_ }
  · -- the twist squares to the loop
    obtain ⟨c, hc⟩ := neutral_nil_eq_smul (D := D) hsplit (at_loopMap a)
    have h1 := trace_γ_of_loop (ω := ω) a (hinc a) hc
    rw [htr a] at h1
    have hcK : c = ((t a : L.K)) ^ 2 := by
      apply L.complexEmbedding.injective
      rw [← h1, map_pow, map_natCast]
    exact hc.trans (by rw [hcK]; rfl)
  · have hf' : D.At f := hf
    have hg' : D.At g := hg
    show omegaA ω Wa U X (cplx (ocomp laws g f)) = omegaA ω Wa V X (cplx g) * omegaA ω Wa U V (cplx f)
    rw [omegaA_cplx ω Wa _ (at_ocomp hf' hg'), omegaA_cplx ω Wa _ hg', omegaA_cplx ω Wa _ hf', ofAt_comp,
      Phi_comp ω hWa]
  · show omegaA ω Wa U U (cplx (D.idm U)) = 1
    rw [omegaA_cplx ω Wa _ (D.at_idm U), ofAt_idm, Phi_id ω hWa]
  · have hf' : D.At f := hf
    have hg' : D.At g := hg
    show omegaA ω Wa (U ++ U') (V ++ V') (cplx (tens (D := D) f g)) =
      siteKron (omegaA ω Wa U V (cplx f)) (omegaA ω Wa U' V' (cplx g))
    rw [omegaA_cplx ω Wa _ (at_tens hf' hg'), omegaA_cplx ω Wa _ hf', omegaA_cplx ω Wa _ hg',
      ← tensorHom_ofAt, Phi_tensor]
  · have hf' : D.At f := hf
    show omegaA ω Wa V U (cplx (oadj laws f)) = siteAdj (starRingEnd ℂ) (omegaA ω Wa U V (cplx f))
    rw [omegaA_cplx ω Wa _ (at_oadj hf'), omegaA_cplx ω Wa _ hf', ← adjoint_ofAt]
    exact Phi_adjoint ω (ofAt f hf')
  · show omegaA ω Wa [a, a] [a] (cplx (D.mulMap a)) = siteMul (𝕜 := ℂ) (S := sites D par) a
    rw [omegaA_cplx ω Wa _ (at_mulMap a)]
    exact chart_mul_phi ω ch a
  · show omegaA ω Wa [] [a] (cplx (D.unitMap a)) = siteUnit (𝕜 := ℂ) (S := sites D par) a
    rw [omegaA_cplx ω Wa _ (at_unitMap a)]
    exact chart_unit_phi ω ch a
  · show omegaA ω Wa [a, c] [c, a] (cplx (D.symMap a c)) = siteSwap (𝕜 := ℂ) (S := sites D par) a c
    rw [omegaA_cplx ω Wa _ (at_symMap a c)]
    exact Phi_sym ω hWa hpar a c
  · have hf' : D.At f := hf
    show omegaA ω Wa U V (cplx f) * parityOp (𝕜 := ℂ) (S := sites D par) U =
      parityOp (𝕜 := ℂ) (S := sites D par) V * omegaA ω Wa U V (cplx f)
    rw [omegaA_cplx ω Wa _ hf']
    exact Phi_parity ω hWa hpar (ofAt f hf')
  · have hmem : ∑ f ∈ s, z f • cplx f ∈ D.cspan U V :=
      Submodule.sum_mem _ fun f hf => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hs f hf, rfl⟩)
    apply thetaL_injective hmem
    apply Phi_injective ω hWa
    have e1 : Phi ω Wa (0 : (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩) = 0 := (PhiL ω Wa U V).map_zero
    rw [e1]
    have e2 : omegaA ω Wa U V (∑ f ∈ s, z f • cplx f) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact h0
    exact e2

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
