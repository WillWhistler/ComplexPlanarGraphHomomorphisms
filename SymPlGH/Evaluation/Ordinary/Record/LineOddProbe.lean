module

public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge
public import SymPlGH.Evaluation.Ordinary.ProbePairTwoControl

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd lines on the aggregate probe: good rows from the reference line

On an ordinary sheet, the odd line of residue `r`, read through the reference residue `r₀`, is the state
`g(q) = c S̄(q₁, q₂) W_(q₁)(r) V_(q₂)(r₀)` of the pair, `V(r₀) = S conj W(r₀)` (`lineT_factor`). The
reference line `r = r₀` has nonzero sum, so it is transparent through the probe
(`lineT_self_sum_ne_zero`). The two states differ by a factor of the first strand. So every row `a`
of the first strand with `W_a(r₀) ≠ 0 ≠ W_a(r)` is a good row for the two-control test of the
line (`lineT_good`). For the dual line, the conjugate with the strands exchanged, the same
holds on the second strand (`dualLineT_good`).

With one good row, the two-control test (`pair_transport_commute_all_of_good`) makes the transport
of the line commute with the transport of every line letter. This gives the commutation of two
odd lines on the aggregate probe (`oddProbeTransportsCommute_of_overlap`) whenever the support of
every odd line residue meets the support of the reference residue (`OddLineOverlap`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The normalisation of the odd line. -/
abbrev oddLineScale (r₀ r : ℕ) : ℂ := ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ)⁻¹

/-- **The odd line as a product**: `lineT(q) = (S̄(q₁, q₂) V_(q₂)(r₀)) (c W_(q₁)(r))`. -/
theorem lineT_factor (r₀ r : ℕ) (p : Fin L.order × Fin L.order) :
    lineT L r₀ r p = (star (L.core p.1 p.2) * fieldV L r₀ p.2) * (oddLineScale L r₀ r * liftMoment L p.1 r) := by
  simp only [lineT, lineG, oddLineScale]
  ring

/-- **The dual odd line as a product**: `(S(q₂, q₁) conj V_(q₁)(r₀)) (c conj W_(q₂)(r))`. -/
theorem dualLineT_factor (r₀ r : ℕ) (p : Fin L.order × Fin L.order) :
    dualLineT L r₀ r p =
      (L.core p.2 p.1 * star (fieldV L r₀ p.1)) * (oddLineScale L r₀ r * star (liftMoment L p.2 r)) := by
  simp only [dualLineT, lineT, lineG, oddLineScale, star_mul', star_inv₀, star_star, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem oddLineScale_ne_zero {r₀ r : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    (hW : ∃ a, liftMoment L a r ≠ 0) : oddLineScale L r₀ r ≠ 0 := by
  have hpos := lineNorm_pos L hW₀ hW
  have hs : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  exact inv_ne_zero hs

/-- Some entry of `V(r) = S conj W(r)` is nonzero when `W(r) ≠ 0`. -/
theorem exists_fieldV_ne_zero {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∃ b, fieldV L r b ≠ 0 := by
  by_contra hV
  simp only [not_exists, not_not] at hV
  have := fieldV_norm L r
  simp only [hV, star_zero, zero_mul, Finset.sum_const_zero] at this
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  exact (mul_ne_zero hn (momentNorm_ne_zero L hW)) this.symm

theorem lift_core_ne_zero (a b : Fin L.order) : L.core a b ≠ 0 := by
  intro h0
  have := core_unit L a b
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- **The reference line has nonzero sum**: `Σ lineT(r₀, r₀) = c n ‖W(r₀)‖²`. -/
theorem lineT_self_sum_ne_zero {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ∑ p, lineT L r₀ r₀ p ≠ 0 := by
  have e : ∑ p, lineT L r₀ r₀ p = oddLineScale L r₀ r₀ * ∑ p, fieldG L r₀ p := by
    rw [Finset.mul_sum]
    rfl
  rw [e, fieldG_sum]
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  exact mul_ne_zero (oddLineScale_ne_zero L hW₀ hW₀) (mul_ne_zero hn (momentNorm_ne_zero L hW₀))

/-- **The dual reference line has nonzero sum.** -/
theorem dualLineT_self_sum_ne_zero {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ∑ p, dualLineT L r₀ r₀ p ≠ 0 := by
  have e : ∑ p, dualLineT L r₀ r₀ p = star (∑ p, lineT L r₀ r₀ p) := by
    rw [star_sum]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => rfl)
  rw [e]
  exact star_ne_zero.mpr (lineT_self_sum_ne_zero L hW₀)

/-- The rows of the strand blocks, in one formula. -/
theorem pairTwoControl_row (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (y z x : Fin L.order) :
    (pairTwoControl L hdiag scale frt ht hT).M y z * (pairTwoControl L hdiag scale frt ht hT).M y x =
      if z = x then (pairTwoControl L hdiag scale frt ht hT).M y x else 0 := by
  split_ifs with h
  · subst h; exact (pairTwoControl L hdiag scale frt ht hT).M_idem y z
  · exact (pairTwoControl L hdiag scale frt ht hT).row_orth y x z (Ne.symm h)

/-- **A good row of the odd line**: a row `a` with `W_a(r₀) ≠ 0` and `W_a(r) ≠ 0`. -/
theorem lineT_good (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) {a : Fin L.order}
    (ha₀ : liftMoment L a r₀ ≠ 0) (ha : liftMoment L a r ≠ 0) (x : Fin L.order) :
    (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).T *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).Tᴴ *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).P =
    (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)).P := by
  set C := pairTwoControl L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)
  obtain ⟨b, hb⟩ := exists_fieldV_ne_zero L hW₀
  have hh := pair_transparent_row L hdiag scale frt (lineT_norm L hW₀ hW₀) (lineT_self_sum_ne_zero L hW₀)
    (lineT_placed L hdiag hr₀ hr₀ hrh₀ hW₀ hW₀)
  have hg := pair_row L hdiag scale frt (lineT_norm L hW₀ hW) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)
  simp only [lineT_factor] at hh hg
  obtain ⟨lam, hlam⟩ := left_scalar_of_factor (M := C.M) (P := C.P) (T := C.T)
    (pairTwoControl_row L hdiag scale frt _ _) C.M_P C.row_sum
    (κ := fun p => star (L.core p.1 p.2) * fieldV L r₀ p.2)
    (a := fun x => oddLineScale L r₀ r₀ * liftMoment L x r₀)
    (b := fun x => oddLineScale L r₀ r * liftMoment L x r) hh hg (a, b)
    (mul_ne_zero (star_ne_zero.mpr (lift_core_ne_zero L a b)) hb)
    (mul_ne_zero (oddLineScale_ne_zero L hW₀ hW₀) ha₀) (mul_ne_zero (oddLineScale_ne_zero L hW₀ hW) ha) x
  exact C.good_of_left hlam

/-- **A good row of the dual odd line**: a row `a` of the second strand with `W_a(r₀) ≠ 0` and
`W_a(r) ≠ 0`. -/
theorem dualLineT_good (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) {a : Fin L.order}
    (ha₀ : liftMoment L a r₀ ≠ 0) (ha : liftMoment L a r ≠ 0) (x : Fin L.order) :
    (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).T *
      (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).Tᴴ *
      (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).P =
    (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).M a x *
      (pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW) (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)).P := by
  set C := pairTwoControl L hdiag scale frt (dualLineT_norm L hW₀ hW)
    (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)
  obtain ⟨b, hb⟩ := exists_fieldV_ne_zero L hW₀
  have hh := pair_transparent_row L hdiag scale frt (dualLineT_norm L hW₀ hW₀)
    (dualLineT_self_sum_ne_zero L hW₀) (dualLineT_placed L hdiag scale hr₀ hr₀ hrh₀ hW₀ hW₀)
  have hg := pair_row L hdiag scale frt (dualLineT_norm L hW₀ hW)
    (dualLineT_placed L hdiag scale hr₀ hr hrh₀ hW₀ hW)
  simp only [dualLineT_factor] at hh hg
  obtain ⟨lam, hlam⟩ := right_scalar_of_factor (M := C.M) (P := C.P) (T := C.T)
    (pairTwoControl_row L hdiag scale frt _ _) C.M_P C.row_sum
    (κ := fun p => L.core p.2 p.1 * star (fieldV L r₀ p.1))
    (a := fun x => oddLineScale L r₀ r₀ * star (liftMoment L x r₀))
    (b := fun x => oddLineScale L r₀ r * star (liftMoment L x r)) hh hg (b, a)
    (mul_ne_zero (lift_core_ne_zero L a b) (star_ne_zero.mpr hb))
    (mul_ne_zero (oddLineScale_ne_zero L hW₀ hW₀) (star_ne_zero.mpr ha₀))
    (mul_ne_zero (oddLineScale_ne_zero L hW₀ hW) (star_ne_zero.mpr ha)) x
  exact C.good_of_right hlam

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The overlap of the odd residues with the reference residue**: the support of the moments of
every odd line letter meets the support of `W(r₀)`. -/
def OddLineOverlap (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (N r₀ : ℕ) : Prop :=
  ∀ ℓ : LineLetter N, OddLine Lf ℓ → ∃ a, liftMoment Lf a r₀ ≠ 0 ∧ liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0

/-- **The transport of an odd line letter commutes with the transport of every line letter on the
aggregate probe**, when its residue meets the reference residue. -/
theorem oddLine_commute_all (ℓ : LineLetter N) (hℓ : OddLine Lf ℓ)
    {a : Fin Lf.order} (ha₀ : liftMoment Lf a r₀ ≠ 0) (ha : liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0)
    (o : LineLetter N) {X : Matrix (Fin Lf.order) (Fin Lf.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms Lf frt)) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o X) =
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ X) := by
  obtain ⟨hW, hd⟩ := hℓ
  have ho : Odd ((ℓ.1 : ℕ) + N) := Nat.not_even_iff_odd.mp hd
  have hm := probeMoves_of_laws (liftAtoms_transpose Lf frt) _
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).2
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).1
  have hne := probe_exists_ne_zero_of_norm (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).2
  by_cases hb : ℓ.2 = true
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
    have ha' : liftMoment Lf a (dualRep Lf ((ℓ.1 : ℕ) + N)) ≠ 0 := by
      rw [liftMoment_dualRep]; exact star_ne_zero.mpr ha
    have key := pair_transport_commute_all_of_good Lf hdiag scale frt
      (dualLineT_norm Lf hW₀ (dualRep_live Lf hW))
      (dualLineT_placed Lf hdiag scale hr₀ (odd_dualRep Lf ho) hrh₀ hW₀ (dualRep_live Lf hW)) a
      (dualLineT_good Lf hdiag scale frt hr₀ (odd_dualRep Lf ho) hrh₀ hW₀ (dualRep_live Lf hW) ha₀ ha')
      hm hne hX
    unfold lineTransport
    rw [e]
    exact key
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
      (by simpa using hb)
    have key := pair_transport_commute_all_of_good Lf hdiag scale frt (lineT_norm Lf hW₀ hW)
      (lineT_placed Lf hdiag hr₀ ho hrh₀ hW₀ hW) a
      (lineT_good Lf hdiag scale frt hr₀ ho hrh₀ hW₀ hW ha₀ ha) hm hne hX
    unfold lineTransport
    rw [e]
    exact key

/-- **The transports of two odd lines commute on the aggregate probe**,
when every odd residue meets the reference residue. -/
theorem oddProbeTransportsCommute_of_overlap (hov : OddLineOverlap Lf N r₀) :
    OddProbeTransportsCommute Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀ := by
  intro ℓ ℓ' hℓ _ X hX
  obtain ⟨a, ha₀, ha⟩ := hov ℓ hℓ
  exact oddLine_commute_all Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hℓ ha₀ ha ℓ' hX

/-- **`Γ_E` is finite** when every odd residue meets the reference residue. -/
theorem lineProbeGroup_finite_of_overlap (hov : OddLineOverlap Lf N r₀) :
    Finite (lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) :=
  lineProbeGroup_finite Lf hdiag scale frt hr₀ hrh₀ hW₀
    (oddProbeTransportsCommute_of_overlap Lf hdiag scale frt hr₀ hrh₀ hW₀ hov)

end SymPlGH.Evaluation.Ordinary.TypedRecord
