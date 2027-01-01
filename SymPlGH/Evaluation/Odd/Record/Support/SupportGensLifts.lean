module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportGens
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPassagesNeutral
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPassageLaws
public import SymPlGH.Evaluation.Odd.Record.ProjCorners
public import SymPlGH.Evaluation.Odd.Record.LetterNaturalCable

/-!
# The support generators from the lifts of the neutral ranges

Lemma 15.16 (the half-passages of the bundles through `V` and `V^v`), Lemma 15.17.

At the datum with the wire letters adjoined, the three pieces `V`, `V^v`, `b` of a selected piece have the lifts of
their neutral ranges (`LiftPassageData`), whose passages `ρ` and neutral projections `P` satisfy the passage laws
(`LiftPassageData.passageLaws`). At the piece over `V` they are the neutral passages of the wire
(`NeutralWirePassages.ofPassageLaws`): unitary on the neutral range, passing the cups of `V^v` and `V` by the passage
laws of the cups, and natural for the product of the neutral range by the naturality of the passages for the compressed
letter product and the closure of the range under the product. With the pivotal bends of the wire letters, they give
the inputs of the support generators (`SupportGensInput.ofLifts`): the neutral projections, the passages `ρ`, and the
support passages of the neutral range at the piece over `V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

section Reindex

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p p' : ℕ} {base : Fin p → Fin R.letters}

/-- **The passage laws restrict along a map of the pieces**: the passages and the projections of the pieces `f a`
(for the lifts of the neutral ranges of all letters, the pieces of a selected piece). -/
theorem PassageLaws.reindex {π : R.Passages base} {Q : R.LetterProjections base} (h : PassageLaws laws π Q)
    (f : Fin p' → Fin p) :
    PassageLaws laws (base := base ∘ f) (fun a c => π (f a) c) (fun a => Q (f a)) where
  bimod a c := h.bimod (f a) c
  proj a c := h.proj (f a) c
  unitary_left a c := h.unitary_left (f a) c
  unitary_right a c := h.unitary_right (f a) c
  cup a c := h.cup (f a) (f c)
  natural_mul a := h.natural_mul (f a)
  natural_unit a := h.natural_unit (f a)
  natural_symm a c := h.natural_symm (f a) (f c)

end Reindex

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}
  {b : Fin R.letters} {ρ : (R.adjoinWire W).Passages (supportBase b)}
  {P : (R.adjoinWire W).LetterProjections (supportBase b)}

local notation "xl" => adjoinWire_laws laws hW
local notation "V" => (wire : Fin (R.letters + 2))
local notation "D" => (wireDual : Fin (R.letters + 2))

/-- The passage of two copies of the support piece over `V` past a letter is the cable of the two passages. -/
theorem heq_passWord_JJ (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (x : Fin (R.letters + 2)) :
    HEq (passWord xl ρ x [supportPieceJ, supportPieceJ])
      (ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
        (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) (ρ supportPieceJ x)
          (oid xl [V, D]))
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D])
          (ρ supportPieceJ x))) := by
  refine (heq_passWord_cons (laws := xl) ρ x supportPieceJ [supportPieceJ]).trans ?_
  refine heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans ?_)
  exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_passWord_single ρ hρb x supportPieceJ)

/-- The passage of the support piece over `V` past the letter algebra of the piece over `V^v`. -/
theorem heq_passLetter_IJ (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c)) :
    HEq (passLetter xl ρ supportPieceI [supportPieceJ])
      (ocomp xl (u := [V, D, D, V]) (v := [D, V, D, V]) (w := [D, V, V, D])
        (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) (ρ supportPieceJ wire))
        (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) (ρ supportPieceJ wireDual)
          (oid xl [V]))) := by
  refine (heq_passLetter_passTwo (laws := xl) ρ supportPieceI [supportPieceJ]).trans ?_
  unfold passTwo
  refine heq_ocomp rfl rfl rfl ?_ ((heq_ocast _ _ _).trans ?_)
  · exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_passWord_single ρ hρb _ supportPieceJ)
  · exact heq_otensor rfl rfl rfl rfl (heq_passWord_single ρ hρb _ supportPieceJ) HEq.rfl

/-- The passage of the support piece over `V` past its own letter algebra `[V, V^v]`. -/
theorem heq_passLetter_JJ (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c)) :
    HEq (passLetter xl ρ supportPieceJ [supportPieceJ])
      (ocomp xl (u := [V, D, V, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
        (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) (ρ supportPieceJ wireDual))
        (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) (ρ supportPieceJ wire)
          (oid xl [D]))) := by
  refine (heq_passLetter_passTwo (laws := xl) ρ supportPieceJ [supportPieceJ]).trans ?_
  unfold passTwo
  refine heq_ocomp rfl rfl rfl ?_ ((heq_ocast _ _ _).trans ?_)
  · exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_passWord_single ρ hρb _ supportPieceJ)
  · exact heq_otensor rfl rfl rfl rfl (heq_passWord_single ρ hρb _ supportPieceJ) HEq.rfl

/-- The neutral passage of the support piece over `V` passes its neutral range: `ρ (P ⊗ 1) = (1 ⊗ P) ρ`, both being
`ρ ρ^† ρ`. -/
theorem pass_P_J (hL : PassageLaws (adjoinWire_laws laws hW) ρ P) (x : Fin (R.letters + 2)) :
    ocomp xl (ρ supportPieceJ x) (otensor xl (P supportPieceJ) (oid xl [x])) =
      ocomp xl (otensor xl (oid xl [x]) (P supportPieceJ)) (ρ supportPieceJ x) := by
  rw [← hL.unitary_left supportPieceJ x, ← hL.unitary_right supportPieceJ x, ocomp_assoc]

/-- The closure of the neutral range of the support piece over `V` under the product of its letter algebra. -/
theorem closure_J (hPb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a))
    (hmul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
        (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
          (projWord (adjoinWire_laws laws hW) P [a, a])) =
      ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a])) :
    ocomp xl (P supportPieceJ) (ocomp xl (letterMul xl supportPieceJ) (otensor xl (P supportPieceJ) (P supportPieceJ))) =
      ocomp xl (letterMul xl supportPieceJ) (otensor xl (P supportPieceJ) (P supportPieceJ)) := by
  have h := hmul supportPieceJ
  rw [projWord_letter P supportPieceJ (hPb supportPieceJ), projWord_letterPair P supportPieceJ (hPb supportPieceJ)] at h
  exact h

/-- The compressed letter product of the support piece over `V` is the product of its neutral range. -/
theorem compress_J (hPb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a))
    (hmul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
        (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
          (projWord (adjoinWire_laws laws hW) P [a, a])) =
      ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a])) :
    compress xl P (letterMul xl supportPieceJ) =
      ocomp xl (letterMul xl supportPieceJ) (otensor xl (P supportPieceJ) (P supportPieceJ)) := by
  unfold compress
  rw [projWord_letter P supportPieceJ (hPb supportPieceJ), projWord_letterPair P supportPieceJ (hPb supportPieceJ)]
  exact closure_J (laws := laws) (hW := hW) hPb hmul

/-- The neutral passage of the support piece over `V` past `x` is natural for the product of the neutral range. -/
theorem natural_J (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (hPb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a))
    (hL : PassageLaws (adjoinWire_laws laws hW) ρ P)
    (hmul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
        (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
          (projWord (adjoinWire_laws laws hW) P [a, a])) =
      ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a]))
    (x : Fin (R.letters + 2)) :
    ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x]) (w := [x, V, D]) (ρ supportPieceJ x)
        (otensor xl (u := [V, D, V, D]) (v := [V, D]) (u' := [x]) (v' := [x])
          (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) (P supportPieceJ) (P supportPieceJ)))
          (oid xl [x])) =
      ocomp xl (u := [V, D, V, D, x]) (v := [x, V, D, V, D]) (w := [x, V, D])
        (otensor xl (u := [x]) (v := [x]) (u' := [V, D, V, D]) (v' := [V, D]) (oid xl [x])
          (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
            (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) (P supportPieceJ) (P supportPieceJ))))
        (ocomp xl (u := [V, D, V, D, x]) (v := [V, D, x, V, D]) (w := [x, V, D, V, D])
          (otensor xl (u := [V, D, x]) (v := [x, V, D]) (u' := [V, D]) (v' := [V, D]) (ρ supportPieceJ x)
            (oid xl [V, D]))
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D, x]) (v' := [x, V, D]) (oid xl [V, D])
            (ρ supportPieceJ x))) := by
  have h := hL.natural_mul supportPieceJ x
  have e3 : HEq (compress xl P (letterMul xl supportPieceJ))
      (ocomp xl (u := [V, D, V, D]) (v := [V, D, V, D]) (w := [V, D]) (supportMul (laws := laws) hW)
        (otensor xl (u := [V, D]) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) (P supportPieceJ) (P supportPieceJ))) :=
    heq_of_eq (compress_J (laws := laws) (hW := hW) hPb hmul)
  exact eq_of_heq ((heq_ocomp rfl rfl rfl (heq_passWord_single ρ hρb x supportPieceJ).symm
    (heq_otensor rfl rfl rfl rfl e3.symm HEq.rfl)).trans ((heq_of_eq h).trans
      (heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl e3) (heq_passWord_JJ (laws := laws) (hW := hW) hρb x))))

/-- The cup of `V^v` passes the neutral range of the support piece over `V`. -/
theorem cup_dual_J (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (hL : PassageLaws (adjoinWire_laws laws hW) ρ P) :
    ocomp xl (u := [V, D]) (v := [D, V, D, V]) (w := [D, V, V, D])
        (otensor xl (u := [D]) (v := [D]) (u' := [V, D, V]) (v' := [V, V, D]) (oid xl [D]) (ρ supportPieceJ wire))
        (ocomp xl (u := [V, D]) (v := [V, D, D, V]) (w := [D, V, D, V])
          (otensor xl (u := [V, D, D]) (v := [D, V, D]) (u' := [V]) (v' := [V]) (ρ supportPieceJ wireDual)
            (oid xl [V]))
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [D, V]) (P supportPieceJ) (ocup xl wireDual))) =
      otensor xl (u := []) (v := [D, V]) (u' := [V, D]) (v' := [V, D]) (ocup xl wireDual) (P supportPieceJ) := by
  have h := hL.cup supportPieceJ supportPieceI
  exact eq_of_heq ((heq_of_eq (ocomp_assoc xl _ _ _)).trans
    ((heq_ocomp rfl rfl rfl (heq_passLetter_IJ (laws := laws) (hW := hW) hρb).symm HEq.rfl).trans (heq_of_eq h)))

/-- The cup of `V` passes the neutral range of the support piece over `V`. -/
theorem cup_wire_J (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (hL : PassageLaws (adjoinWire_laws laws hW) ρ P) :
    ocomp xl (u := [V, D]) (v := [V, V, D, D]) (w := [V, D, V, D])
        (otensor xl (u := [V]) (v := [V]) (u' := [V, D, D]) (v' := [D, V, D]) (oid xl [V]) (ρ supportPieceJ wireDual))
        (ocomp xl (u := [V, D]) (v := [V, D, V, D]) (w := [V, V, D, D])
          (otensor xl (u := [V, D, V]) (v := [V, V, D]) (u' := [D]) (v' := [D]) (ρ supportPieceJ wire)
            (oid xl [D]))
          (otensor xl (u := [V, D]) (v := [V, D]) (u' := []) (v' := [V, D]) (P supportPieceJ) (ocup xl wire))) =
      otensor xl (u := []) (v := [V, D]) (u' := [V, D]) (v' := [V, D]) (ocup xl wire) (P supportPieceJ) := by
  have h := hL.cup supportPieceJ supportPieceJ
  exact eq_of_heq ((heq_of_eq (ocomp_assoc xl _ _ _)).trans
    ((heq_ocomp rfl rfl rfl (heq_passLetter_JJ (laws := laws) (hW := hW) hρb).symm HEq.rfl).trans (heq_of_eq h)))

/-- **The neutral passages of the wire from the passage laws of the pieces** (Section 15): the
passages of the support piece over `V` past `V` and `V^v` on its neutral range. -/
def NeutralWirePassages.ofPassageLaws (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (hPb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a))
    (hL : PassageLaws (adjoinWire_laws laws hW) ρ P)
    (hmul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
        (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
          (projWord (adjoinWire_laws laws hW) P [a, a])) =
      ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a]))
    (hPi : ∀ a, ocomp (adjoinWire_laws laws hW) (P a) (P a) = P a)
    (hPa : ∀ a, oadj (adjoinWire_laws laws hW) (P a) = P a) :
    NeutralWirePassages (laws := laws) hW where
  ρV := ρ supportPieceJ wire
  ρD := ρ supportPieceJ wireDual
  P := P supportPieceJ
  bimod_wire := hρb _ _
  bimod_dual := hρb _ _
  P_bimod := hPb _
  P_idem := hPi _
  P_adj := hPa _
  iso_wire := hL.unitary_left _ _
  coiso_wire := hL.unitary_right _ _
  iso_dual := hL.unitary_left _ _
  coiso_dual := hL.unitary_right _ _
  cup_dual := cup_dual_J (laws := laws) (hW := hW) hρb hL
  cup_wire := cup_wire_J (laws := laws) (hW := hW) hρb hL
  mul_dual := support_mul_of_natural (laws := laws) (hW := hW) wireDual (hρb _ _) (hPb _)
    (pass_P_J (laws := laws) (hW := hW) hL wireDual) (closure_J (laws := laws) (hW := hW) hPb hmul)
    (natural_J (laws := laws) (hW := hW) hρb hPb hL hmul wireDual)
  mul_wire := support_mul_of_natural (laws := laws) (hW := hW) wire (hρb _ _) (hPb _)
    (pass_P_J (laws := laws) (hW := hW) hL wire) (closure_J (laws := laws) (hW := hW) hPb hmul)
    (natural_J (laws := laws) (hW := hW) hρb hPb hL hmul wire)

end RecordDatum

namespace SupportGensInput

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}
  {b : Fin R.letters}

/-- **The inputs of the support generators from the passage laws of the neutral ranges**
(Section 15): passages `ρ` of the pieces with the passage laws on the neutral projections `P`
(self-adjoint idempotents),
the closure of the ranges under the products and the invariance of the copairings, the pivotal bends of the wire
letters, the multiplicities, the laws of the compressions `P_b ψ_j P_j` (through the passage of the piece over `V` past
`V^v`) and `P_b ψ_i P_i` (Lemma 15.17), and the fibre values. -/
def ofPassageLaws (F : FusedCoordsAt laws W hW b) (q : ℕ)
    {ρ : (R.adjoinWire W).Passages (supportBase b)} {P : (R.adjoinWire W).LetterProjections (supportBase b)}
    (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (hPb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a))
    (hL : PassageLaws (adjoinWire_laws laws hW) ρ P)
    (hPi : ∀ a, ocomp (adjoinWire_laws laws hW) (P a) (P a) = P a)
    (hPa : ∀ a, oadj (adjoinWire_laws laws hW) (P a) = P a)
    (hmul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
        (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
          (projWord (adjoinWire_laws laws hW) P [a, a])) =
      ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a]))
    (hcopair : ∀ a, ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (P a) (oid (adjoinWire_laws laws hW) [supportBase b a,
          (R.adjoinWire W).dual (supportBase b a)]))
        (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
          (letterMul (adjoinWire_laws laws hW) (base := supportBase b) a)) (ocup (adjoinWire_laws laws hW)
            (supportBase b a))) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [supportBase b a,
          (R.adjoinWire W).dual (supportBase b a)]) (P a))
        (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
          (letterMul (adjoinWire_laws laws hW) (base := supportBase b) a)) (ocup (adjoinWire_laws laws hW)
            (supportBase b a))))
    (hpivD : oadj (adjoinWire_laws laws hW) (wireCupD (laws := laws) hW) = wireCapV (laws := laws) hW)
    (hpivV : oadj (adjoinWire_laws laws hW) (wireCupV (laws := laws) hW) = wireCapD (laws := laws) hW)
    (mj mi : ℕ) (mj_pos : 0 < mj) (mi_pos : 0 < mi) (mj_le : mj ≤ q) (mi_le : mi ≤ q)
    (mulR : FusedCoords.MapMul laws hW (P supportPieceJ) (P supportPieceB)
      (F.psiRComp P (ρ supportPieceJ wireDual)))
    (mulL : FusedCoords.MapMul laws hW (P supportPieceI) (P supportPieceB) (F.psiLComp P))
    (unitR : FusedCoords.MapUnit laws hW (P supportPieceJ) (P supportPieceB)
      (F.psiRComp P (ρ supportPieceJ wireDual)))
    (unitL : FusedCoords.MapUnit laws hW (P supportPieceI) (P supportPieceB) (F.psiLComp P))
    (cross : FusedCoords.MapCross laws hW (P supportPieceJ) (P supportPieceI) (P supportPieceB)
      (F.psiRComp P (ρ supportPieceJ wireDual)) (F.psiLComp P)
      (wireCable (laws := laws) hW (ρ supportPieceJ wire) (ρ supportPieceJ wireDual)))
    (spin : Fin 3 → ℕ) (parity : Fin 3 → ℕ → ZMod 2)
    (wvalR : SymPlGH.Evaluation.Odd.Overlap.SiteMatrix ℂ (pieceSites spin parity) [supportPieceJ] [supportPieceB])
    (wvalL : SymPlGH.Evaluation.Odd.Overlap.SiteMatrix ℂ (pieceSites spin parity) [supportPieceI] [supportPieceB]) :
    SupportGensInput laws hW F q :=
  have hpD : ocomp (adjoinWire_laws laws hW) (ρ supportPieceJ wireDual)
      (otensor (adjoinWire_laws laws hW) (P supportPieceJ) (oid (adjoinWire_laws laws hW) [wireDual])) =
      ρ supportPieceJ wireDual := (hL.proj supportPieceJ wireDual).symm
  have hpV : ocomp (adjoinWire_laws laws hW) (ρ supportPieceJ wire)
      (otensor (adjoinWire_laws laws hW) (P supportPieceJ) (oid (adjoinWire_laws laws hW) [wire])) =
      ρ supportPieceJ wire := (hL.proj supportPieceJ wire).symm
  { P := P
    P_bimod := hPb
    P_idem := hPi
    P_adj := hPa
    P_mul := hmul
    P_copair := hcopair
    SP := (NeutralWirePassages.ofPassageLaws (laws := laws) (hW := hW) hρb hPb hL hmul hPi hPa).support hpivD hpivV
    pass := ρ
    pass_bimod := hρb
    pass_wire := heq_of_eq (hL.proj supportPieceJ wire)
    pass_wireDual := heq_of_eq (hL.proj supportPieceJ wireDual)
    mj := mj
    mi := mi
    mj_pos := mj_pos
    mi_pos := mi_pos
    mj_le := mj_le
    mi_le := mi_le
    mulR := (congrArg (fun X => FusedCoords.MapMul laws hW (P supportPieceJ) (P supportPieceB) (F.psiRComp P X))
      hpD).mpr mulR
    mulL := mulL
    unitR := (congrArg (fun X => FusedCoords.MapUnit laws hW (P supportPieceJ) (P supportPieceB) (F.psiRComp P X))
      hpD).mpr unitR
    unitL := unitL
    cross := (congrArg₂ (fun X Y => FusedCoords.MapCross laws hW (P supportPieceJ) (P supportPieceI) (P supportPieceB)
      (F.psiRComp P Y) (F.psiLComp P) (wireCable (laws := laws) hW X Y)) hpV hpD).mpr cross
    spin := spin
    parity := parity
    wvalR := wvalR
    wvalL := wvalL }

/-- **The inputs of the support generators from the lifts of the neutral ranges** (Section 15):
the opened maps `ρ`, `P` reading as the passages and the range projections of the lifts `D` (their passage laws
`LiftPassageData.passageLaws`), with the remaining inputs of `ofPassageLaws`. -/
def ofLifts (F : FusedCoordsAt laws W hW b) (q : ℕ)
    (D : LiftPassageData (adjoinWire_laws laws hW) (supportBase b)) (N : D.Natural)
    {ρ : (R.adjoinWire W).Passages (supportBase b)} {P : (R.adjoinWire W).LetterProjections (supportBase b)}
    (hρb : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (ρ a c))
    (hPb : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a))
    (hρ : ∀ a c, (R.adjoinWire W).openedHom (adjoinWire_laws laws hW) (ρ a c) (hρb a c) = D.ρhat a c)
    (hP : ∀ a, (R.adjoinWire W).openedHom (adjoinWire_laws laws hW) (P a) (hPb a) = D.Phat a)
    (hmul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
        (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
          (projWord (adjoinWire_laws laws hW) P [a, a])) =
      ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a]))
    (hcopair : ∀ a, ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (P a) (oid (adjoinWire_laws laws hW) [supportBase b a,
          (R.adjoinWire W).dual (supportBase b a)]))
        (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
          (letterMul (adjoinWire_laws laws hW) (base := supportBase b) a)) (ocup (adjoinWire_laws laws hW)
            (supportBase b a))) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [supportBase b a,
          (R.adjoinWire W).dual (supportBase b a)]) (P a))
        (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
          (letterMul (adjoinWire_laws laws hW) (base := supportBase b) a)) (ocup (adjoinWire_laws laws hW)
            (supportBase b a))))
    (hpivD : oadj (adjoinWire_laws laws hW) (wireCupD (laws := laws) hW) = wireCapV (laws := laws) hW)
    (hpivV : oadj (adjoinWire_laws laws hW) (wireCupV (laws := laws) hW) = wireCapD (laws := laws) hW)
    (mj mi : ℕ) (mj_pos : 0 < mj) (mi_pos : 0 < mi) (mj_le : mj ≤ q) (mi_le : mi ≤ q)
    (mulR : FusedCoords.MapMul laws hW (P supportPieceJ) (P supportPieceB)
      (F.psiRComp P (ρ supportPieceJ wireDual)))
    (mulL : FusedCoords.MapMul laws hW (P supportPieceI) (P supportPieceB) (F.psiLComp P))
    (unitR : FusedCoords.MapUnit laws hW (P supportPieceJ) (P supportPieceB)
      (F.psiRComp P (ρ supportPieceJ wireDual)))
    (unitL : FusedCoords.MapUnit laws hW (P supportPieceI) (P supportPieceB) (F.psiLComp P))
    (cross : FusedCoords.MapCross laws hW (P supportPieceJ) (P supportPieceI) (P supportPieceB)
      (F.psiRComp P (ρ supportPieceJ wireDual)) (F.psiLComp P)
      (wireCable (laws := laws) hW (ρ supportPieceJ wire) (ρ supportPieceJ wireDual)))
    (spin : Fin 3 → ℕ) (parity : Fin 3 → ℕ → ZMod 2)
    (wvalR : SymPlGH.Evaluation.Odd.Overlap.SiteMatrix ℂ (pieceSites spin parity) [supportPieceJ] [supportPieceB])
    (wvalL : SymPlGH.Evaluation.Odd.Overlap.SiteMatrix ℂ (pieceSites spin parity) [supportPieceI] [supportPieceB]) :
    SupportGensInput laws hW F q :=
  have hLP := D.passageLaws N hρb hPb hρ hP
  ofPassageLaws F q hρb hPb hLP.1 hLP.2.2 hLP.2.1 hmul hcopair hpivD hpivV mj mi mj_pos mi_pos mj_le mi_le
    mulR mulL unitR unitL cross spin parity wvalR wvalL

end SupportGensInput

end SymPlGH.Evaluation.Odd.Record
