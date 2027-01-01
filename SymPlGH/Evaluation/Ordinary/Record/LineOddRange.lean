module

public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge
public import SymPlGH.Evaluation.Ordinary.ProbeOddLines

@[expose] public section

attribute [local simp] Function.swap

/-!
# The commutation of two odd lines on the aggregate probe

Lemmas 17.8 and 17.7, on an
ordinary sheet. Take the finite type of the closed operator of Lemma 17.7 for the reference chart
(`OddRangeRays`). Then the transport of every odd line letter, read along the line or against it,
commutes with every block of the passage of the probe over a strand. It therefore commutes with
the transport of every line letter (`oddLine_commute_all_of_rays`). The probe charges of the line
letters commute (`oddProbeTransportsCommute_of_rays`) and generate the finite abelian group `Γ_E`
(`lineProbeGroup_finite_of_rays`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The transport of an odd line letter commutes with the transport of every line letter on the
aggregate probe**, given the finite type of the closed operator of Lemma 17.7. -/
theorem oddLine_commute_all_of_rays (rays : OddRangeRays Lf hdiag scale frt r₀) (ℓ : LineLetter N)
    (hℓ : OddLine Lf ℓ) (o : LineLetter N) {X : Matrix (Fin Lf.order) (Fin Lf.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms Lf frt)) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o X) =
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ o (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ X) := by
  obtain ⟨hW, hd⟩ := hℓ
  have ho : Odd ((ℓ.1 : ℕ) + N) := Nat.not_even_iff_odd.mp hd
  have hm := probeMoves_of_laws (liftAtoms_transpose Lf frt) _
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).2
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).1
  have hne := probe_exists_ne_zero_of_norm (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ o).2
  have hMP := probeBlock_comm_of_natural (lift_pairCross_pinch Lf hdiag scale frt)
  by_cases hb : ℓ.2 = true
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
    have hW' := dualRep_live Lf hW
    have hr' := odd_dualRep Lf ho
    have key := transport_commute_of_blocks hMP
      (dualLineT_transport_commutes_of_rays Lf hdiag scale frt hr₀ hr' hrh₀ hW₀ hW' rays)
      (transportMatrix_mulVec _ (dualLineT Lf r₀ (dualRep Lf ((ℓ.1 : ℕ) + N))))
      (fun _ hY => probeTransport_mem (pairState_probeLaws Lf hdiag scale frt
        (dualLineT_norm Lf hW₀ hW') (dualLineT_placed Lf hdiag scale hr₀ hr' hrh₀ hW₀ hW'))
        (liftAtoms_transpose Lf frt) hY) hm hne hX
    unfold lineTransport
    rw [e]
    exact key
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
      (by simpa using hb)
    have key := transport_commute_of_blocks hMP
      (lineT_transport_commutes_of_rays Lf hdiag scale frt hr₀ ho hrh₀ hW₀ hW rays)
      (transportMatrix_mulVec _ (lineT Lf r₀ ((ℓ.1 : ℕ) + N)))
      (fun _ hY => probeTransport_mem (pairState_probeLaws Lf hdiag scale frt
        (lineT_norm Lf hW₀ hW) (lineT_placed Lf hdiag hr₀ ho hrh₀ hW₀ hW))
        (liftAtoms_transpose Lf frt) hY) hm hne hX
    unfold lineTransport
    rw [e]
    exact key

/-- **The transports of two odd lines commute on the aggregate probe** (for Lemma 17.8),
given the finite type of the closed operator of Lemma 17.7. -/
theorem oddProbeTransportsCommute_of_rays (rays : OddRangeRays Lf hdiag scale frt r₀) :
    OddProbeTransportsCommute Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀ :=
  fun ℓ ℓ' hℓ _ _ hX => oddLine_commute_all_of_rays Lf hdiag scale frt hr₀ hrh₀ hW₀ rays ℓ hℓ ℓ' hX

/-- **`Γ_E` is finite**, given the finite type of the closed operator of Lemma 17.7. -/
theorem lineProbeGroup_finite_of_rays (rays : OddRangeRays Lf hdiag scale frt r₀) :
    Finite (lineProbeGroup Lf hdiag scale frt (N := N) hr₀ hrh₀ hW₀) :=
  lineProbeGroup_finite Lf hdiag scale frt hr₀ hrh₀ hW₀
    (oddProbeTransportsCommute_of_rays Lf hdiag scale frt hr₀ hrh₀ hW₀ rays)

end SymPlGH.Evaluation.Ordinary.TypedRecord
