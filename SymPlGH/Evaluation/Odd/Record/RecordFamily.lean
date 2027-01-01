module

public import SymPlGH.Evaluation.Odd.Record.VerificationAssembly
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.PhysicalTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.OCutLeftLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The members of a verification input and their verification data

Lemma 15.17 (the available supports, their transport `h Y = Y k` through a piece),
Lemma 15.23 (a state hangs at the support reached at its left end; a juxtaposition reads its
second factor at the transported support), Lemma 15.16 (the fibre of the diagrams).

The members are the supports in a class `M` closed under the slot actions and the nonzero transports, with the
facts of a component. At each member the verification datum is the one of `exists_verComp_coherent`: its actual maps
are the span of the diagrams of the generators cut by the member, and its fibre reads every diagram by `VDiag.omega`
with the fibre values of the generators at the member (`VerificationInput.gensAt`). The member reached after a word
is the transport along its pieces (`trmF`); the cut readers of the word at `e_i` are the readers cut on the right by
the member reached (`trmF_some`).

The juxtaposition of a state `e_i A` fixed by the projection onto the selected pieces of `U₁` with a neutral state
`B` acts as `e_i A` followed by `e_j B` at the member `j` reached (`act_cut_juxt`): the right cut by `e_j` of the
readers of `U₁` is the left cut of the second factor (`otensor_ocomp_rcut`). For two readings of the same diagrams
the fibre of a juxtaposition is the Kronecker product of the fibres (`omega_cross`).

* `trmF`, `trmF_some`: the member reached after a word.
* `act_cut_juxt`, `omega_cross`: the juxtaposition of two states.
* `VerificationInput.FamilyInput`, `VerificationInput.memberComp`: the members and their verification data.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}


/-- For central `z`, the right cut of the identity of the empty word is its cut. -/
theorem rcut_oid_nil {z : R.Reg → L.K} (hz : R.IsCentral z) :
    rcut laws z (oid laws []) = ocut R z (oid laws []) := by
  unfold rcut
  exact oid_nil_otensor laws _ (leftLinear_ocut_central laws hz (leftLinear_oid laws []))

/-- A right cut passes a left tensor factor: `f ⊗ (g k) = (f ⊗ g) k`. -/
theorem otensor_rcut_right {u v u' v' : List (Fin R.letters)} (k : R.Reg → L.K)
    (f : R.OMap u v) (g : R.OMap u' v') :
    otensor laws f (rcut laws k g) = rcut laws k (otensor laws f g) := by
  unfold rcut
  rw [otensor_ocast_right, otensor_assoc, ocast_ocast]

/-- The cut by zero is zero. -/
theorem ocut_zero_left {u v : List (Fin R.letters)} (f : R.OMap u v) : ocut R (0 : R.Reg → L.K) f = 0 := by
  ext p q
  simp [ocut, RecordDatum.leftMul]

/-- The right cut by zero is zero. -/
theorem rcut_zero_left {u v : List (Fin R.letters)} (f : R.OMap u v) : rcut laws (0 : R.Reg → L.K) f = 0 := by
  unfold rcut
  rw [ocut_zero_left, otensor_zero_right, ocast_zero]

namespace VerificationInput

variable (I : VerificationInput R laws)

variable {I}

end VerificationInput


section Generic

variable {G : VGens R} (N : ∀ U V : List (Fin G.pieces), Submodule L.K (R.OMap (R.jflat G.base U) (R.jflat G.base V)))
  (hid : ∀ U, projWord laws G.proj U ∈ N U U)
  (hmul : ∀ a, compress laws G.proj (letterMul laws a) ∈ N [a, a] [a])
  (hunit : ∀ a, compress laws G.proj (letterUnit laws a) ∈ N [] [a])
  (hsymm : ∀ a c, compress laws G.proj (RecordDatum.symm laws G.pass a c) ∈ N [a, c] [c, a])
  (hgen : ∀ k, G.val k ∈ N (G.src k) (G.tgt k))
  (hcomp : ∀ {U V W} (f : R.OMap (R.jflat G.base U) (R.jflat G.base V))
    (g : R.OMap (R.jflat G.base V) (R.jflat G.base W)), f ∈ N U V → g ∈ N V W → ocomp laws g f ∈ N U W)
  (htensor : ∀ {U V U' V'} (f : R.OMap (R.jflat G.base U) (R.jflat G.base V))
    (g : R.OMap (R.jflat G.base U') (R.jflat G.base V')), f ∈ N U V → g ∈ N U' V' →
      ocast R (jflat_append G.base U U').symm (jflat_append G.base V V').symm (otensor laws f g) ∈ N (U ++ U') (V ++ V'))
  (hadj : ∀ {U V} (f : R.OMap (R.jflat G.base U) (R.jflat G.base V)), f ∈ N U V → oadj laws f ∈ N V U)
include hid hmul hunit hsymm hgen hcomp htensor hadj

end Generic

section Cuts

variable {G : VGens R} (hG : G.Laws laws) {e : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e)
  (hes : R.star e = e) (hep : PassesWords (laws := laws) G e)
include hG he hee hes hep

end Cuts


section Cross

variable {G : VGens R} {ei ej : R.Reg → L.K}
  {ωi ωj : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V}
  (hωi : ∀ U V (d : VDiag G U V), ωi U V (cplx (d.phys laws ei)) = d.omega)
  (hωj : ∀ U V (d : VDiag G U V), ωj U V (cplx (d.phys laws ej)) = d.omega)
  (hpi : ∀ {U V} (d : VDiag G U V), d.phys laws ei = ocut R ei (d.phys laws R.unit))
  (hpj : ∀ {U V} (d : VDiag G U V), d.phys laws ej = ocut R ej (d.phys laws R.unit))
include hωi hωj hpi hpj

/-- **The fibre of a juxtaposition across two supports** (for Lemma 15.16): for uncut spans `A`, `B`, the fibre at
`e_i` of the cut juxtaposition `e_i (A ⊗ B)` is the Kronecker product of the fibre of `e_i A` at `e_i` and that of
`e_j B` at `e_j`; the fibre reads the diagrams in the same way at every support. -/
theorem omega_cross {U V U' V' : List (Fin G.pieces)}
    {A : R.OMap (R.jflat G.base U) (R.jflat G.base V)}
    {B : R.OMap (R.jflat G.base U') (R.jflat G.base V')}
    (hA : A ∈ genSpan laws (G := G) R.unit U V) (hB : B ∈ genSpan laws (G := G) R.unit U' V') :
    ωi (U ++ U') (V ++ V') (cplx (ocut R ei (ocast R (jflat_append G.base U U').symm
        (jflat_append G.base V V').symm (otensor laws A B)))) =
      siteKron (ωi U V (cplx (ocut R ei A))) (ωj U' V' (cplx (ocut R ej B))) := by
  refine two_span_induction (fun f g => ωi (U ++ U') (V ++ V') (cplx (ocut R ei (ocast R
      (jflat_append G.base U U').symm (jflat_append G.base V V').symm (otensor laws f g)))) =
        siteKron (ωi U V (cplx (ocut R ei f))) (ωj U' V' (cplx (ocut R ej g))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · intro g
    rw [← otensorL_apply, map_zero, LinearMap.zero_apply, ocast_zero, ocut_zero, cplx_zero, map_zero, ocut_zero,
      cplx_zero, map_zero, siteKron_zero_left]
  · intro f
    rw [← otensorL_apply, map_zero, ocast_zero, ocut_zero, cplx_zero, map_zero, ocut_zero, cplx_zero, map_zero,
      siteKron_zero_right]
  · intro f f' g h1 h2
    rw [← otensorL_apply] at h1 h2 ⊢
    rw [map_add, LinearMap.add_apply, ocast_add, ocut_add, cplx_add, map_add, h1, h2, ocut_add, cplx_add, map_add,
      siteKron_add_left]
  · intro f g g' h1 h2
    rw [← otensorL_apply] at h1 h2 ⊢
    rw [map_add, ocast_add, ocut_add, cplx_add, map_add, h1, h2, ocut_add, cplx_add, map_add, siteKron_add_right]
  · intro c f g h1
    rw [← otensorL_apply] at h1 ⊢
    rw [map_smul, LinearMap.smul_apply, ocast_smul, ocut_smul, cplx_smul, map_smul, h1, ocut_smul, cplx_smul,
      map_smul, siteKron_smul_left]
  · intro c f g h1
    rw [← otensorL_apply] at h1 ⊢
    rw [map_smul, ocast_smul, ocut_smul, cplx_smul, map_smul, h1, ocut_smul, cplx_smul, map_smul,
      siteKron_smul_right]
  · rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩
    have ht : ocut R ei (ocast R (jflat_append G.base U U').symm (jflat_append G.base V V').symm
        (otensor laws (d.phys laws R.unit) (d'.phys laws R.unit))) = (VDiag.tensor d d').phys laws ei :=
      (hpi (VDiag.tensor d d')).symm
    rw [ht, hωi, ← hpi, hωi, ← hpj, hωj]
    rfl

end Cross

namespace VerificationData

variable (V : VerificationData R laws)

/-- The action on a bimodule state is a bimodule map. -/
theorem obimod_act_of (U : List (Fin V.pieces)) {y : R.OMap [] (R.jflat V.base U)} (hy : R.OBimod laws y) :
    R.OBimod laws (RecordDatum.act laws V.pass U y) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_capWord laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_nest laws V.pass V.obimod_pass U) hy)
      (obimod_oid laws _))))

/-- **The action of a juxtaposition across two supports** (Section 15): if the cut readers of `U₁` at
`e_i` are the readers cut on the right by `e_j`, and the action of `e_i A` is fixed by the projection onto its
selected pieces, then the action of `e_i (A ⊗ B)`, `B` neutral, is the tensor product of the actions of `e_i A`
and `e_j B`. -/
theorem act_cut_juxt {ei ej : R.Reg → L.K} (hi : R.IsCentral ei) (hj : R.IsCentral ej) (hjj : R.prod ej ej = ej)
    (U₁ U₂ : List (Fin V.pieces))
    (htrm : ocut R ei (readerWord laws V.reader U₁) = rcut laws ej (readerWord laws V.reader U₁))
    (A : R.OMap [] (R.jflat V.base U₁)) (hA : R.OBimod laws A)
    (B : R.OMap [] (R.jflat V.base U₂)) (hB : B ∈ V.neutral [] U₂)
    (hP : ocomp laws (pieceProj laws V.reader ei U₁) (RecordDatum.act laws V.pass U₁ (ocut R ei A)) =
      RecordDatum.act laws V.pass U₁ (ocut R ei A)) :
    RecordDatum.act laws V.pass (U₁ ++ U₂)
        (ocut R ei (ocast R rfl (jflat_append V.base U₁ U₂).symm (otensor laws A B))) =
      ocast R (List.map_append ..).symm (List.map_append ..).symm
        (otensor laws (RecordDatum.act laws V.pass U₁ (ocut R ei A))
          (RecordDatum.act laws V.pass U₂ (ocut R ej B))) := by
  have hBb : R.OBimod laws B := V.obimod_neutral hB
  have hT : R.OBimod laws (RecordDatum.act laws V.pass U₁ (ocut R ei A)) :=
    V.obimod_act_of U₁ (obimod_ocut hi hA)
  have hQ : R.OBimod laws (RecordDatum.act laws V.pass U₂ B) := V.obimod_act_of U₂ hBb
  have hcore := V.act_tensor_core A hA B hB
  have hX : RecordDatum.act laws V.pass (U₁ ++ U₂) (ocast R rfl (jflat_append V.base U₁ U₂).symm (otensor laws A B)) =
      ocast R (List.map_append ..).symm (List.map_append ..).symm
        (otensor laws (RecordDatum.act laws V.pass U₁ A) (RecordDatum.act laws V.pass U₂ B)) :=
    eq_of_heq (hcore.trans (heq_ocast _ _ _).symm)
  rw [V.act_ocut hi, hX, ocut_ocast]
  congr 1
  -- the core identity
  have hPr : ocomp laws (rcut laws ej (readerWord laws V.reader U₁)) (RecordDatum.act laws V.pass U₁ (ocut R ei A)) =
      RecordDatum.act laws V.pass U₁ (ocut R ei A) := by
    rw [← htrm]; exact hP
  have hQ2 : RecordDatum.act laws V.pass U₂ (ocut R ej B) = ocut R ej (RecordDatum.act laws V.pass U₂ B) :=
    V.act_ocut hj U₂ B
  have hQ3 : ocut R ej (RecordDatum.act laws V.pass U₂ (ocut R ej B)) = RecordDatum.act laws V.pass U₂ (ocut R ej B) := by
    rw [hQ2, ocut_ocut (laws := laws), hjj]
  have hL : ocut R ei (otensor laws (RecordDatum.act laws V.pass U₁ A) (RecordDatum.act laws V.pass U₂ B)) =
      otensor laws (ocomp laws (readerWord laws V.reader U₁) (RecordDatum.act laws V.pass U₁ (ocut R ei A)))
        (RecordDatum.act laws V.pass U₂ (ocut R ej B)) := by
    rw [← otensor_ocut_left laws hi, ← V.act_ocut hi]
    conv_lhs => rw [← hPr]
    rw [otensor_ocomp_rcut hj _ _ rfl _ _ hT hQ, hQ2]
  have hR : otensor laws (RecordDatum.act laws V.pass U₁ (ocut R ei A)) (RecordDatum.act laws V.pass U₂ (ocut R ej B)) =
      otensor laws (ocomp laws (readerWord laws V.reader U₁) (RecordDatum.act laws V.pass U₁ (ocut R ei A)))
        (RecordDatum.act laws V.pass U₂ (ocut R ej B)) := by
    conv_lhs => rw [← hPr]
    rw [otensor_ocomp_rcut hj _ _ rfl _ _ hT (V.obimod_act_of U₂ (obimod_ocut hj hBb)), hQ3]
  rw [hL, hR]

end VerificationData

namespace VerificationInput

variable (I : VerificationInput R laws)

/-- **The members of the family** (Section 15): a class of supports, available, with the closed diagrams
scalars on them and the facts of a component, closed under the slot actions; with the transport of the members
through the pieces (`h Y = Y k`, Lemma 15.17), closed under the nonzero transports. -/
structure FamilyInput where
  Mem : (R.Reg → L.K) → Prop
  support : ∀ e, Mem e → I.IsSupport e
  avail : ∀ e, Mem e → e ∈ I.avail
  scalar : ∀ e, Mem e → ∀ d : VDiag I.gens [] [], ∃ c : L.K, d.phys laws e = c • ocut R e (projWord laws I.proj [])
  facts : ∀ e (he : Mem e), I.ComponentFacts ⟨e, avail e he⟩
  slot : ∀ g e, Mem e → Mem (R.slotAction g *ᵥ e)
  /-- The transport of a member through a piece: the support at the right end of its reader. -/
  trans : (R.Reg → L.K) → Fin I.pieces → (R.Reg → L.K)
  trans_law : ∀ e, Mem e → ∀ a, ocut R e (I.reader a) = rcut laws (trans e a) (I.reader a)
  trans_mem : ∀ e, Mem e → ∀ a, trans e a ≠ 0 → Mem (trans e a)

variable {I}
variable (P : I.FamilyInput) (hfinite : ∀ i : {e // P.Mem e}, I.FiniteTypeAt i.1)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
