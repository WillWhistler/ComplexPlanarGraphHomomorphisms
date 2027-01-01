module

public import SymPlGH.Evaluation.Ordinary.Record.LineTransportCommute
public import SymPlGH.Evaluation.Ordinary.ProbeChargeGroup
public import SymPlGH.Evaluation.Ordinary.ProbeCodeCharge
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerCollect

@[expose] public section

attribute [local simp] Function.swap

/-!
# The probe charge group of the compiled lines

See Section 17. The state of every line letter
(`lineLetterPass`) is a unit state with the transport laws (`lineLetter_laws`); its transport is a
linear automorphism of the aggregate probe, the probe charge of the letter (`lineProbeCharge`), of
finite order (`lineProbeCharge_isOfFinOrder`). The probe charges of two letters commute unless both
are odd lines (`lineProbeCharge_commute_of_not_odd`); given the commutation of two odd lines on the
probe (`OddProbeTransportsCommute`) they generate a finite abelian group `Γ_E`
(`lineProbeGroup`, `lineProbeGroup_finite`), in which the collector of Lemma 17.9 computes total
charges. On the code the probe charge is the code charge of the letter (`lineProbeCharge_atom`), so
a word of trivial total probe charge has trivial total code charge
(`codeCharge_prod_eq_one_of_probe`): one charge group suffices for the probe and the code.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

section Records

/-- The record of an odd line letter read along the line. -/
theorem lineLetterPass_eq_odd (ℓ : LineLetter N) (hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0)
    (hd : ¬ Even ((ℓ.1 : ℕ) + N)) (hb : ℓ.2 = false) :
    ∃ ch ps, lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ =
      { word := pair, state := lineT Lf r₀ ((ℓ.1 : ℕ) + N), charge := ch, passes := ps } := by
  unfold lineLetterPass
  rw [dite_eq_left_of_eq_true (eq_true hW), dite_eq_right_of_eq_false (eq_false hd),
    ite_eq_right_of_eq_false _ _ (eq_false (by simp [hb]))]
  exact ⟨_, _, rfl⟩

/-- The record of an odd line letter read against the line. -/
theorem lineLetterPass_eq_dual (ℓ : LineLetter N) (hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0)
    (hd : ¬ Even ((ℓ.1 : ℕ) + N)) (hb : ℓ.2 = true) :
    ∃ ch ps, lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ =
      { word := pair, state := dualLineT Lf r₀ (dualRep Lf ((ℓ.1 : ℕ) + N)), charge := ch, passes := ps } := by
  unfold lineLetterPass
  rw [dite_eq_left_of_eq_true (eq_true hW), dite_eq_right_of_eq_false (eq_false hd),
    ite_eq_left_of_eq_true _ _ (eq_true hb)]
  exact ⟨_, _, rfl⟩

/-- The record of a line letter with vanishing moments. -/
theorem lineLetterPass_eq_vanish (ℓ : LineLetter N)
    (hW : ¬ ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0) :
    ∃ ch ps, lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ =
      { word := .empty, state := fun _ => 1, charge := ch, passes := ps } := by
  unfold lineLetterPass
  rw [dite_eq_right_of_eq_false (eq_false hW)]
  exact ⟨_, _, rfl⟩

end Records

/-- The empty state has the transport laws. -/
theorem empty_probeLaws {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    KrausProbeLaws C (cableBlock (wordCable D PK .empty) (fun _ => (1 : ℂ))) := by
  have e : ∀ u : Unit, cableBlock (wordCable D PK .empty) (fun _ => (1 : ℂ)) u = 1 := by
    intro u
    ext i j
    show ∑ x : Unit, wordCable D PK .empty (u, i) (j, x) * 1 = _
    simp only [mul_one, Finset.univ_unique, Finset.sum_singleton]
    rfl
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ C.code := by
    rw [← C.total]
    exact Submodule.sum_mem _ fun a _ => C.atom_mem a
  refine ⟨?_, ?_, fun y z => ?_, ⟨Equiv.refl _, fun y b => ?_⟩⟩
  · simp [e]
  · simp [e]
  · simp only [e, Matrix.conjTranspose_one, Matrix.one_mul]; exact h1
  · rw [e]; simp

/-- The empty state has the identity transport. -/
theorem probeTransport_empty_one {n : ℕ} (D : TriangleData n)
    (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    probeTransport (wordCable D PK .empty) (fun _ => (1 : ℂ)) X = X := by
  refine (codeTransport_cableBlock (wordCable D PK .empty) (fun _ => (1 : ℂ)) X).symm.trans ?_
  unfold codeTransport
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have e : cableBlock (wordCable D PK .empty) (fun _ => (1 : ℂ)) default = 1 := by
    ext i j
    show ∑ x : Unit, wordCable D PK .empty (default, i) (j, x) * 1 = _
    simp only [mul_one, Finset.univ_unique, Finset.sum_singleton]
    rfl
  rw [e]
  simp

/-- **The state of every line letter is a unit state with the transport laws.** -/
theorem lineLetter_laws (ℓ : LineLetter N) :
    KrausProbeLaws (liftAtoms Lf frt)
        (cableBlock (wordCable (triangleDataOfLift Lf hdiag) (codePK (liftAtoms Lf frt))
          (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word)
          (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state) ∧
      ∑ x, star ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x) *
        (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x = 1 := by
  by_cases hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0
  · by_cases hd : Even ((ℓ.1 : ℕ) + N)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
      rw [e]
      have hn := evenLineT_norm Lf hW
      exact ⟨letterState_probeLaws Lf hdiag scale frt hn (evenLineT_placed Lf hdiag hd (by omega) hW), hn⟩
    · have ho : Odd ((ℓ.1 : ℕ) + N) := Nat.not_even_iff_odd.mp hd
      by_cases hb : ℓ.2 = true
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
        rw [e]
        have hn := dualLineT_norm Lf hW₀ (dualRep_live Lf hW)
        exact ⟨pairState_probeLaws Lf hdiag scale frt hn
          (dualLineT_placed Lf hdiag scale hr₀ (odd_dualRep Lf ho) hrh₀ hW₀ (dualRep_live Lf hW)), hn⟩
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
          (by simpa using hb)
        rw [e]
        have hn := lineT_norm Lf hW₀ hW
        exact ⟨pairState_probeLaws Lf hdiag scale frt hn (lineT_placed Lf hdiag hr₀ ho hrh₀ hW₀ hW), hn⟩
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW
    rw [e]
    exact ⟨empty_probeLaws _ _ _, by simp⟩

/-- The transport of the state of a line letter, as a linear map. -/
abbrev lineTransport (ℓ : LineLetter N) :
    Matrix (Fin Lf.order) (Fin Lf.order) ℂ →ₗ[ℂ] Matrix (Fin Lf.order) (Fin Lf.order) ℂ :=
  probeTransportₗ (wordCable (triangleDataOfLift Lf hdiag) (codePK (liftAtoms Lf frt))
    (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word) (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state

/-- **The transport of every line letter has finite order on the aggregate probe** (Lemma 17.8). -/
theorem lineTransport_finite_order (ℓ : LineLetter N) :
    ∃ m, 0 < m ∧ ∀ X ∈ probeComm (liftAtoms Lf frt),
      (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ^ m) X = X := by
  unfold lineTransport
  by_cases hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0
  · by_cases hd : Even ((ℓ.1 : ℕ) + N)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
      rw [e]
      exact letterProbeLetter_finite_order Lf hdiag scale frt (evenLineT_norm Lf hW)
        (evenLineT_placed Lf hdiag hd (by omega) hW)
    · have ho : Odd ((ℓ.1 : ℕ) + N) := Nat.not_even_iff_odd.mp hd
      by_cases hb : ℓ.2 = true
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
        rw [e]
        exact pairProbeLetter_finite_order Lf hdiag scale frt (dualLineT_norm Lf hW₀ (dualRep_live Lf hW))
          (dualLineT_placed Lf hdiag scale hr₀ (odd_dualRep Lf ho) hrh₀ hW₀ (dualRep_live Lf hW))
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
          (by simpa using hb)
        rw [e]
        exact pairProbeLetter_finite_order Lf hdiag scale frt (lineT_norm Lf hW₀ hW)
          (lineT_placed Lf hdiag hr₀ ho hrh₀ hW₀ hW)
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW
    rw [e]
    refine ⟨1, one_pos, fun X _ => ?_⟩
    rw [pow_one]
    exact probeTransport_empty_one _ _ X

/-- **The probe charge of a line letter**: the automorphism of the aggregate probe induced by the
transport of its state. -/
def lineProbeCharge (ℓ : LineLetter N) : probeComm (liftAtoms Lf frt) ≃ₗ[ℂ] probeComm (liftAtoms Lf frt) :=
  probeCharge (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
    (fun _ hX => probeTransport_mem (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
      (liftAtoms_transpose Lf frt) hX)
    (fun _ hX h0 => probeTransport_inj (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
      (liftAtoms_transpose Lf frt) hX h0)

/-- The probe charge of a line acts on the probe commutant by its transport. -/
theorem lineProbeCharge_apply (ℓ : LineLetter N) (x : probeComm (liftAtoms Lf frt)) :
    (lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ x : Matrix (Fin Lf.order) (Fin Lf.order) ℂ) =
      probeTransport (wordCable (triangleDataOfLift Lf hdiag) (codePK (liftAtoms Lf frt))
        (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word)
        (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x := rfl

/-- The probe charge of each line has finite order. -/
theorem lineProbeCharge_isOfFinOrder (ℓ : LineLetter N) :
    IsOfFinOrder (lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ) :=
  probeCharge_isOfFinOrder _ _ (lineTransport_finite_order Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)

/-- **The transports of two line letters commute on the aggregate probe unless both are odd
lines.** -/
theorem lineTransport_commute_of_not_odd (ℓ ℓ' : LineLetter N)
    (h : ¬ OddLine Lf ℓ ∨ ¬ OddLine Lf ℓ') {X : Matrix (Fin Lf.order) (Fin Lf.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms Lf frt)) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' X) =
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ X) := by
  -- the even letter `e` commutes with the other letter `o`
  have even_case : ∀ e o : LineLetter N, (∃ a, liftMoment Lf a ((e.1 : ℕ) + N) ≠ 0) →
      Even ((e.1 : ℕ) + N) →
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ e (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o X) =
        lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ e X) := by
    intro e o hW hd
    have hm := probeMoves_of_laws (liftAtoms_transpose Lf frt) _
      (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).2
      (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).1
    have hne := probe_exists_ne_zero_of_norm (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).2
    have key := letter_transport_commute_closed Lf hdiag scale frt (evenLineT_norm Lf hW)
      (evenLineT_placed Lf hdiag hd (by omega) hW) hm hne hX
    obtain ⟨ch, ps, eq⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ e hW hd
    unfold lineTransport
    rw [eq]
    exact key
  have vanish_case : ∀ v : LineLetter N, ¬ (∃ a, liftMoment Lf a ((v.1 : ℕ) + N) ≠ 0) →
      ∀ Y, lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ v Y = Y := by
    intro v hW Y
    obtain ⟨ch, ps, eq⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ v hW
    unfold lineTransport
    rw [eq]
    exact probeTransport_empty_one _ _ Y
  have one_case : ∀ e o : LineLetter N, ¬ OddLine Lf e →
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ e (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o X) =
        lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ e X) := by
    intro e o he
    by_cases hW : ∃ a, liftMoment Lf a ((e.1 : ℕ) + N) ≠ 0
    · have hd : Even ((e.1 : ℕ) + N) := by
        by_contra hd; exact he ⟨hW, hd⟩
      exact even_case e o hW hd
    · rw [vanish_case e hW, vanish_case e hW]
  rcases h with h | h
  · exact one_case ℓ ℓ' h
  · exact (one_case ℓ' ℓ h).symm

/-- The commutation of the transports of two odd lines on the aggregate probe (Lemma 17.8, for two
lines on the pair). -/
def OddProbeTransportsCommute : Prop :=
  ∀ ℓ ℓ' : LineLetter N, OddLine Lf ℓ → OddLine Lf ℓ' →
    ∀ X ∈ probeComm (liftAtoms Lf frt),
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' X) =
        lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ X)

/-- **The probe charges of the line letters commute**, given the commutation of two odd lines. -/
theorem lineProbeCharge_commute
    (hodd : OddProbeTransportsCommute Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) (ℓ ℓ' : LineLetter N) :
    lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ * lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' =
      lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' * lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ := by
  refine LinearEquiv.ext fun x => Subtype.ext ?_
  show lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' x) =
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ' (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ x)
  by_cases h1 : OddLine Lf ℓ
  · by_cases h2 : OddLine Lf ℓ'
    · exact hodd ℓ ℓ' h1 h2 x x.2
    · exact lineTransport_commute_of_not_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ℓ' (.inr h2) x.2
  · exact lineTransport_commute_of_not_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ℓ' (.inl h1) x.2

/-- **The probe charge group `Γ_E`** of the line letters Lemma 17.8. -/
abbrev lineProbeGroup : Subgroup (probeComm (liftAtoms Lf frt) ≃ₗ[ℂ] probeComm (liftAtoms Lf frt)) :=
  probeGroup (lineProbeCharge (N := N) Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **`Γ_E` is finite.** -/
theorem lineProbeGroup_finite
    (hodd : OddProbeTransportsCommute Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) :
    Finite (lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) :=
  probeGroup_finite _ (lineProbeCharge_commute Lf hdiag scale frt hr₀ hrh₀ hW₀ hodd)
    (lineProbeCharge_isOfFinOrder Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The probe charge of a line letter as an element of `Γ_E`. -/
def lineProbeChargeOf (ℓ : LineLetter N) : lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀ :=
  ⟨lineProbeCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ, Subgroup.subset_closure ⟨ℓ, rfl⟩⟩

/-- **On the transposed atoms the probe charge is the code charge of the letter.** -/
theorem lineTransport_atom (ℓ : LineLetter N) (b : (liftAtoms Lf frt).A) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ ((liftAtoms Lf frt).P b)ᵀ =
      ((liftAtoms Lf frt).P (codeLineCharge Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ b))ᵀ :=
  probeTransport_atom (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).2
    (fun b y x' => (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).passes b y x') b

end SymPlGH.Evaluation.Ordinary.TypedRecord
