module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.PhysWholeVacua
public import SymPlGH.Evaluation.Odd.Record.PhysMemberUnit
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellIncidence
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of the cell at the positions of a slot orbit realized physically

Lemmas 13.27, 15.16 and 15.17, Lemmas 13.27 and 13.28 (reflection takes the adjoint), Lemma 15.19.

At every position of a slot orbit the projection, product, unit and passages of the host of the cell
(`WireCell.ofOrbit`) are the slot twists of those at the base, and the copy cut of a label is the twisted product after
the twisted copy beside the identity. So when the twists of the maps at the base and of the copies of the centre are
realized physically with their adjoints in a frame with the physical closure of the frame operations, and the cuts of
the empty word by the incidences are realized, the host of the cell is realized physically
(`WireCell.ofOrbit_physVacua`). The same holds for any host whose maps are realized physically with their adjoints
(`WireCell.physVacua_of`).

Realization physically with the adjoint passes to the transported cable of two passages along a letter read on two
letters (`OPhys.fusedPassO`); the cut of the empty word by the unit incidence is the identity
(`phys0_ocut_unitIncZ`). At the member frame of a merged frame, the value at the unit being realized passes to casts and
multiples (`LinePlacement.uRealized_ocast`, `LinePlacement.uRealized_smul`,
`LinePlacement.uRealized_oadj_smul`), and a bimodule map whose value at the
unit is realized with that of its adjoint has all its slot twists realized physically with their adjoints, when the
slot action is realized (`LinePlacement.ophys_otwist_of_uRealized`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

section Host

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {PF : PhysicalFrame R q}
  {CL : RecordCodeLegs R laws q}

namespace OPhys

open RecordDatum

/-- **The transported cable of two passages along a letter read on two letters** is realized physically with its
adjoint when the passages and the reading are. -/
theorem fusedPassO (Cl : PhysicalClosure PF laws CL) {h : List (Fin R.letters)} {x y c : Fin R.letters}
    {px : R.OMap (h ++ [x]) ([x] ++ h)} {py : R.OMap (h ++ [y]) ([y] ++ h)} {φ : R.OMap [c] [x, y]}
    (hx : OPhys laws PF px) (hy : OPhys laws PF py) (hφ : OPhys laws PF φ) :
    OPhys laws PF (RecordDatum.fusedPassO laws px py φ) := by
  have hφa : OPhys laws PF (RecordDatum.oadj laws φ) :=
    ⟨obimod_oadj laws hφ.1, hφ.2.2, by rw [oadj_oadj laws φ hφ.1.1]; exact hφ.2.1⟩
  unfold RecordDatum.fusedPassO passCableO
  exact OPhys.ocomp Cl (OPhys.otensor Cl hφa (OPhys.oid Cl h))
    (OPhys.ocomp Cl (OPhys.ocast _ _ (OPhys.ocomp Cl (OPhys.otensor Cl (OPhys.oid Cl [x]) hy)
      (OPhys.ocast _ _ (OPhys.otensor Cl hx (OPhys.oid Cl [y]))))) (OPhys.otensor Cl (OPhys.oid Cl h) hφ))

end OPhys

namespace RecordDatum

/-- **The cut of the empty word by the unit incidence is realized**: it is the identity. -/
theorem phys0_ocut_unitIncZ (Cl : PhysicalClosure PF laws CL) (d : Unit) :
    Phys0 PF (ocut R (R.unitIncZ d) (oid laws [])) := by
  show Phys0 PF (ocut R R.unit (oid laws []))
  rw [ocut_unit laws]
  exact phys0_oid Cl []

/-- **A host of the cell whose maps are realized physically with their adjoints is realized physically**, when the
cuts of the empty word by the incidences are realized. -/
theorem WireCell.physVacua_of (C : WireCell laws) (he : ∀ v, OPhys laws PF (C.e v))
    (hm : ∀ v, OPhys laws PF (C.mul v)) (hu : ∀ v, OPhys laws PF (C.unit v))
    (hp : ∀ v c, OPhys laws PF (C.pass v c)) (hQ : ∀ v i, OPhys laws PF (C.Q v i))
    (hz : ∀ d, Phys0 PF (ocut R (C.z d) (oid laws []))) : C.vacua.PhysVacua PF where
  e v := (he v).2
  mul v := (hm v).2
  unit v := (hu v).2
  pass v c := (hp v c).2
  Q v i := (hQ v i).2
  z _ d := hz d

variable (Cl : PhysicalClosure PF laws CL) (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)
  {h : List (Fin R.letters)} (e₀ : R.OMap h h) (mul₀ : R.OMap (h ++ h) h) (unit₀ : R.OMap [] h)
  (pass₀ : ∀ c : Fin R.letters, R.OMap (h ++ [c]) ([c] ++ h)) (X₀ : R.OMap (h ++ h) (h ++ h))
  (c₀ : ι → R.OMap [] h) (s₀ : ι → R.Reg → L.K) (Inc : Type) (z : Inc → R.Reg → L.K) (dB : ℕ) (root : L.K)
  (slotInc : R.Perms → Inc → Inc) (slotGroup : Subgroup R.Perms)
  (he : R.OBimod laws e₀) (hm : R.OBimod laws mul₀) (hu : R.OBimod laws unit₀)
  (hp : ∀ c, R.OBimod laws (pass₀ c)) (hX : R.OBimod laws X₀)
  (hcd : ∀ i, CopyCutData laws e₀ mul₀ unit₀ X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, ocut R (s₀ i) (copyCutO laws mul₀ (c₀ i)) = copyCutO laws mul₀ (c₀ i))
  (z_central : ∀ d, R.IsCentral (z d)) (z_star : ∀ d, R.star (z d) = z d)
  (z_idem : ∀ d, R.prod (z d) (z d) = z d)
  (z_letter : ∀ d c, ocut R (z d) (oid laws [c]) = rcut laws (z d) (oid laws [c]))
  (root_spec : L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → otwist laws k mul₀ = mul₀)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, otwist laws k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, R.slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, R.slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

include Cl in
/-- **The host of the cell at the positions of a slot orbit is realized physically**
(Lemmas 13.27, 13.28, 15.16 and 15.19): when the slot twists of the projection, product, unit and
passages at the base and of the copies of the
centre are realized physically with their adjoints, and the cuts of the empty word by the incidences are realized. The
copy cut at a position is the twisted product after the twisted copy beside the identity. -/
theorem WireCell.ofOrbit_physVacua (hPe : ∀ g, OPhys laws PF (otwist laws g e₀))
    (hPm : ∀ g, OPhys laws PF (otwist laws g mul₀)) (hPu : ∀ g, OPhys laws PF (otwist laws g unit₀))
    (hPp : ∀ g c, OPhys laws PF (otwist laws g (pass₀ c))) (hPc : ∀ g i, OPhys laws PF (otwist laws g (c₀ i)))
    (hPz : ∀ d, Phys0 PF (ocut R (z d) (oid laws []))) :
    (WireCell.ofOrbit laws O A e₀ mul₀ unit₀ pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup he hm hu hp hX hcd hQs
      z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj).vacua.PhysVacua PF :=
  WireCell.physVacua_of _ (fun v => hPe (O.shift v)) (fun v => hPm (O.shift v)) (fun v => hPu (O.shift v))
    (fun v c => hPp (O.shift v) c)
    (fun v _ => OPhys.ocomp Cl (hPm (O.shift v)) (OPhys.otensor Cl (hPc (O.shift v) _) (OPhys.oid Cl h))) hPz

end RecordDatum

end Host

namespace LinePlacement

open RecordDatum

section Unit

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} {Lp : LinePlacement D sortP T (Rp := Rp)} {ι : Matrix T D.Reg ℂ} {lawsD : D.Laws}

/-- **An ordered product chart is carried along an equality of the second word** with its chart. -/
theorem heq_orderedProductChart_right {w₀ : Word (Letter Rp)} {I J : Type}
    (A : Matrix (Fin (len w₀) → Fin qP ⊕ Fin qP) I ℂ) {w w' : Word (Letter Rp)} (h : w = w')
    {B : Matrix (Fin (len w) → Fin qP ⊕ Fin qP) J ℂ} {B' : Matrix (Fin (len w') → Fin qP ⊕ Fin qP) J ℂ}
    (hB : HEq B B') : HEq (orderedProductChart A B) (orderedProductChart A B') := by
  subst h
  rw [eq_of_heq hB]

/-- **Membership is carried along equalities of the words** with their charts. -/
theorem scaledMem_of_heq {u u' v v' : Word (Letter Rp)} {I J : Type} {_ : Fintype I} {_ : Fintype J}
    {A : Matrix (Fin (len u) → Fin qP ⊕ Fin qP) I ℂ} {A' : Matrix (Fin (len u') → Fin qP ⊕ Fin qP) I ℂ}
    {B : Matrix (Fin (len v) → Fin qP ⊕ Fin qP) J ℂ} {B' : Matrix (Fin (len v') → Fin qP ⊕ Fin qP) J ℂ}
    {M : Matrix J I ℂ} (hu : u = u') (hv : v = v') (hA : HEq A A') (hB : HEq B B')
    (h : M ∈ Rp.ScaledMem (shores u) (shores v) (currents u) (currents v) A B) :
    M ∈ Rp.ScaledMem (shores u') (shores v') (currents u') (currents v') A' B' := by
  subst hu hv
  rw [← eq_of_heq hA, ← eq_of_heq hB]
  exact h

/-- **The value at the unit of a multiple is realized** when that of the map is. -/
theorem uRealized_smul {u v : List (Fin D.letters)} {f : D.OMap u v} (c : L.K) (h : Lp.URealized ι lawsD f) :
    Lp.URealized ι lawsD (c • f) := by
  obtain ⟨M, hM, hO⟩ := h
  have e : ∀ p q, atUnit (D.regAlgebra lawsD) (c • f) p q = c * atUnit (D.regAlgebra lawsD) f p q := by
    intro p q
    simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨L.complexEmbedding c • M, Lp.shapeMem_smul hM _, ?_⟩
  rw [Matrix.mul_smul, hO]
  ext p y
  simp only [Matrix.smul_apply, Matrix.map_apply, RecordDatum.unitRead, Matrix.of_apply, smul_eq_mul, e,
    Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **The value at the unit of the adjoint of a multiple is realized** when that of the adjoint of the map is. -/
theorem uRealized_oadj_smul {u v : List (Fin D.letters)} {f : D.OMap u v} (c : L.K)
    (h : Lp.URealized ι lawsD (RecordDatum.oadj lawsD f)) :
    Lp.URealized ι lawsD (RecordDatum.oadj lawsD (c • f)) := by
  rw [oadj_smul lawsD c f]
  exact uRealized_smul _ h

end Unit

section Merged

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim)
  (slotOf : Fin D.slotWidth → MF.Q) (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)
  (hslot : Function.Injective slotOf) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))

local notation "MMFz" => mergedMemberFrame D MF slotOf typed hslot Lp.ZeroMem

/-- **The slot twists of a bimodule map whose value at the unit is realized with that of its adjoint are realized
physically with their adjoints** at the member frame of a merged frame Lemma 13.19, when the slot action is
realized: the twist of the value at the unit is the value at the unit of the twist, and the twist of the adjoint is
the adjoint of the twist. -/
theorem ophys_otwist_of_uRealized (lawsD : D.Laws) {CL : RecordCodeLegs D lawsD D.slotWidth}
    (C : PhysicalClosure (MMFz).toPhysical lawsD CL)
    (hα : ∀ g : D.Perms, Lp.Realized MF.ι .ref .ref ((D.slotAction g).map L.complexEmbedding))
    {u v : List (Fin D.letters)} {f : D.OMap u v} (hf : D.OBimod lawsD f) (h : Lp.URealized MF.ι lawsD f)
    (ha : Lp.URealized MF.ι lawsD (RecordDatum.oadj lawsD f)) (g : D.Perms) :
    OPhys lawsD (MMFz).toPhysical (otwist lawsD g f) := by
  have hg := obimod_otwist lawsD g hf
  have hga := obimod_otwist lawsD g (obimod_oadj lawsD hf)
  refine ⟨hg, phys0_of_uRealized MF slotOf typed hslot Lp lawsD C hg.1 hg.2.1
    (Lp.uRealized_otwist MF.ι lawsD (hα g) h), ?_⟩
  rw [← otwist_oadj]
  exact phys0_of_uRealized MF slotOf typed hslot Lp lawsD C hga.1 hga.2.1 (Lp.uRealized_otwist MF.ι lawsD (hα g) ha)

end Merged

end LinePlacement

end SymPlGH.Evaluation.Odd.Record
