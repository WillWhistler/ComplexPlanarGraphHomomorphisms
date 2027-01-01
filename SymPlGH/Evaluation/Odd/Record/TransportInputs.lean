module

public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.ProjCorners
public import SymPlGH.Evaluation.Odd.Record.SameTransportInput
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnitAct

/-!
# The transport of the components at a verification input

Lemma 15.17 and its proof (for an available k <= q, the right multiplication by k is an
endomorphism of Y whose vector in H_Y is actual and natural for the neutral family; the neutral maps; the
total-grade-zero projection on `Y Y^v`).

The vector `θ_k = (Θ_a k ⊗ 1) η` of the right multiplication by a central `k` lies in the corner `C_a` of the piece
(`letterCorner_bent_rcut`: the middle cut commutes with the corner, `middleCut_letterCorner`). So when the neutral
projection is `Q_a = P_a C_a` (`projCorner`), `Q_a C_a = Q_a` (`projCorner_pieceCorner`) and `Q_a θ_k = P_a θ_k`
(`projCorner_bent_rcut`): the vector is neutral as soon as `P_a` fixes it and it passes the physical letters
(`VerificationInput.bentRcut_mem_neutralSpace`). At every component with its verification data the components then act
on the right of the cut readers by zero or one (`VerificationInput.zeroOrSelf_reader_projCorner`), and on a class of
components with their data, carrying the dual pieces and closed under the components reached, the left cut of a reader
by a member is its right cut by a member or zero (`VerificationInput.exists_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

/-- **The middle cut commutes with the corner of the piece**: `M_k L_θ R_θ = L_θ R_θ M_k`. -/
theorem middleCut_letterCorner (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hΘ : R.OBimod laws Θ) :
    ocomp laws (middleCut laws b k) (letterCorner laws b (letterBend laws b Θ)) =
      ocomp laws (letterCorner laws b (letterBend laws b Θ)) (middleCut laws b k) := by
  unfold letterCorner
  rw [ocomp_assoc, middleCut_physLMul_bent snake hk hΘ, ← ocomp_assoc, middleCut_physRMul_bent hk hΘ, ocomp_assoc]

/-- **The vector of the right multiplication by `k` lies in the corner of the piece**: `θ θ_k θ = θ_k`, since
`θ_k = M_k θ` and `M_k` commutes with the corner. -/
theorem letterCorner_bent_rcut (snake : R.Snake) {Θ : R.OMap [b] [b]} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hΘ : R.OBimod laws Θ) (hΘi : ocomp laws Θ Θ = Θ) :
    ocomp laws (letterCorner laws b (letterBend laws b Θ)) (letterBend laws b (rcut laws k Θ)) =
      letterBend laws b (rcut laws k Θ) := by
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have hs : stateMul laws b (letterBend laws b Θ) (letterBend laws b Θ) = letterBend laws b Θ :=
    stateMul_bent_self snake hΘ hΘi
  rw [letterBend_rcut hk hΘ, ocomp_assoc, ← middleCut_letterCorner snake hk hΘ, ← ocomp_assoc,
    letterCorner_self hθ hs]

section Corners

variable {p : ℕ} {base : Fin p → Fin R.letters} {P : R.LetterProjections base} {rd : R.PieceReaders base}

/-- **The letter algebra of a piece cut by `P` absorbs the corner**: `P_a C_a C_a = P_a C_a`. -/
theorem projCorner_pieceCorner (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) :
    ocomp laws (projCorner laws P rd a) (pieceCorner laws rd a) = projCorner laws P rd a := by
  unfold projCorner
  rw [← ocomp_assoc, pieceCorner_idem snake hrb hri a]

/-- **On the vector of a right multiplication the letter algebra of a piece cut by `P` acts as `P`**:
`P_a C_a θ_k = P_a θ_k`. -/
theorem projCorner_bent_rcut (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) {k : R.Reg → L.K} (hk : R.IsCentral k) (a : Fin p) :
    ocomp laws (projCorner laws P rd a) (letterBend laws (base a) (rcut laws k (rd a))) =
      ocomp laws (P a) (letterBend laws (base a) (rcut laws k (rd a))) := by
  have h : ocomp laws (pieceCorner laws rd a) (letterBend laws (base a) (rcut laws k (rd a))) =
      letterBend laws (base a) (rcut laws k (rd a)) := letterCorner_bent_rcut snake hk (hrb a) (hri a)
  unfold projCorner
  rw [← ocomp_assoc, h]

end Corners

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- **The vector of the right multiplication by `k` on the piece `a`** (Lemma 15.17): `θ_k = (Θ_a k ⊗ 1) η`, a state of
the word `[a]`. -/
def bentRcut (a : Fin I.pieces) (k : R.Reg → L.K) : R.OMap (R.jflat I.base []) (R.jflat I.base [a]) :=
  letterBend laws (I.base a) (rcut laws k (I.reader a))

/-- **The vector of a right multiplication is neutral** when the neutral projection fixes it and it passes the
physical letters (Lemma 15.17: its vector in `H_Y` is actual and natural for the neutral family); it is a
bimodule map, the reader being one and `k` central. -/
theorem bentRcut_mem_neutralSpace {a : Fin I.pieces} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (hQ : ocomp laws (I.proj a) (letterBend laws (I.base a) (rcut laws k (I.reader a))) =
      letterBend laws (I.base a) (rcut laws k (I.reader a)))
    (hnat : R.PassNatural laws I.pass (I.bentRcut a k)) : I.bentRcut a k ∈ I.neutralSpace [] [a] := by
  refine ⟨obimod_bent (obimod_rcut hk (I.obimod_reader a)), ?_, hnat⟩
  unfold Compressed compress
  rw [projWord_letter I.proj a (I.proj_bimod a)]
  exact (congrArg (ocomp laws (I.proj a)) (ocomp_oid_right laws (I.bentRcut a k))).trans hQ

/-- **At a component with its verification data the components act on the right of the cut reader by zero or one**
(Lemma 15.17), for the neutral projections `Q_a = P_a C_a` of the pieces when `P_a` fixes the vectors `θ_k` of the
right multiplications by the components and these pass the physical letters. -/
theorem zeroOrSelf_reader_projCorner (Vc : VerComp I.shared) (snake : R.Snake) (S : R.VerComponents)
    {P : R.LetterProjections I.base} (hproj : ∀ a, I.proj a = projCorner laws P I.reader a) {a : Fin I.pieces}
    (hPθ : ∀ u, ocomp laws (P a) (letterBend laws (I.base a) (rcut laws (S.supp u) (I.reader a))) =
      letterBend laws (I.base a) (rcut laws (S.supp u) (I.reader a)))
    (hnat : ∀ u, R.PassNatural laws I.pass (I.bentRcut a (S.supp u))) :
    S.ZeroOrSelf laws Vc.comp (I.reader a) := by
  let V : VerificationData R laws := ⟨I.shared, Vc⟩
  have hrb : ∀ q, R.OBimod laws (I.reader q) := I.obimod_reader
  have hri : ∀ q, ocomp laws (I.reader q) (I.reader q) = I.reader q := V.reader_idem
  have hQC : ocomp laws (I.proj a) (pieceCorner laws I.reader a) = I.proj a := by
    rw [hproj a]
    exact projCorner_pieceCorner snake hrb hri a
  have hQθ : ∀ u, ocomp laws (I.proj a) (letterBend laws (I.base a) (rcut laws (S.supp u) (I.reader a))) =
      letterBend laws (I.base a) (rcut laws (S.supp u) (I.reader a)) := fun u => by
    rw [hproj a, projCorner_bent_rcut snake hrb hri (S.central u) a]
    exact hPθ u
  exact V.zeroOrSelf_reader snake S (hrb a) (hri a) hQC
    (fun u => I.bentRcut_mem_neutralSpace (S.central u) (hQθ u) (hnat u))

/-- **The transport of the members through the pieces at the verification input** (Lemma 15.17, `h Y = Y k`):
let every member of a class of components carry its verification data, the dual pieces at the members
(Section 15), and let the class be closed under the components reached by a nonzero right cut of a cut reader. For
the neutral projections `Q_a = P_a C_a`, with `P_a θ_k = θ_k` and `θ_k` passing the physical letters for every
component `k`, the left cut of every reader by a member is its right cut by a member, or zero. -/
theorem exists_transport (snake : R.Snake) (S : R.VerComponents) {P : R.LetterProjections I.base}
    (hproj : ∀ a, I.proj a = projCorner laws P I.reader a)
    (hPθ : ∀ a u, ocomp laws (P a) (letterBend laws (I.base a) (rcut laws (S.supp u) (I.reader a))) =
      letterBend laws (I.base a) (rcut laws (S.supp u) (I.reader a)))
    (hnat : ∀ a u, R.PassNatural laws I.pass (I.bentRcut a (S.supp u)))
    {C : (R.Reg → L.K) → Prop} (D : DualPieceData laws I.base I.spin I.parity I.reader C)
    (Mem : S.ι → Prop) (Vc : ∀ u, Mem u → VerComp I.shared) (hcomp : ∀ u hu, (Vc u hu).comp = S.supp u)
    (hC : ∀ u, Mem u → C (S.supp u))
    (hclosed : ∀ u, Mem u → ∀ a w, ocut R (S.supp u) (rcut laws (S.supp w) (I.reader a)) ≠ 0 → Mem w)
    {u : S.ι} (hu : Mem u) (a : Fin I.pieces) :
    ∃ m : Option S.ι, ocut R (S.supp u) (I.reader a) = rcut laws (S.optSupp m) (I.reader a) ∧
      ∀ w, m = some w → Mem w := by
  have hz : ∀ v, Mem v → ∀ a, S.ZeroOrSelf laws (S.supp v) (I.reader a) := fun v hv a => by
    have h := I.zeroOrSelf_reader_projCorner (Vc v hv) snake S hproj (hPθ a) (hnat a)
    rwa [hcomp v hv] at h
  exact S.exists_transport snake I.obimod_reader Mem hz (fun v hv => S.zeroOrSelf_mate D (hC v hv) (hz v hv))
    hclosed hu a

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
