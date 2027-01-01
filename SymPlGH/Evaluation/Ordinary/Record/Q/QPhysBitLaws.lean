module

public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Q.QRoleBitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGenLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The port laws of type Q of the fibre family of the physical record tables in a gauge

Section 17 (Clifford summands; the unit laws of the roles with the odd generators in place of the
matrix units), Lemma 17.27 (one orthonormal gauge).

Let the letter operators `Ggen` of the gauged fibre read through the letter columns be the generators `Hgen` of the
palette conjugated by the unitaries of the gauge (`hcolG`), the left one at `false` and the right one at `true`, and
likewise `Zpar` for the grading `Hpar` (`hcolZ`). A port law of a coupon map of a role with the generators in place of
the units (two generators commuting with the map, or acting alike on it or after it) is then a port law of the fibre
family of the physical record tables at every atom of the coupon in the gauge (`gsHolds_coupon_comm`,
`gsHolds_coupon_out`, `gsHolds_coupon_inn`). So the unit laws with the odd generators of the roles root, counit, copy,
split, cup and cap give all the port laws of these roles (`gsHolds_root`, …, `gsHolds_cap`); the exchange of lines has
none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section PhysBits

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

open scoped Notation.PCoup Notation.PSig SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PΦ_q

variable (Ggen : Bool → ∀ x : Fin (physTables T R).letters,
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (Zpar : ∀ x : Fin (physTables T R).letters,
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (Hgen : Bool → ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
    Matrix (Rg.Idx (.letter (someL (physLetterT T R) x)) a b) (Rg.Idx (.letter (someL (physLetterT T R) x)) a b) ℂ)
  (Hpar : ∀ x : Fin (physTables T R).letters, ∀ a b : J₀,
    Matrix (Rg.Idx (.letter (someL (physLetterT T R) x)) a b) (Rg.Idx (.letter (someL (physLetterT T R) x)) a b) ℂ)
  (hcolG : ∀ P x a b, colBlocks PΦ PL (Ggen P) x a b =
    gg.U (.letter (PL x)) a b * Hgen P x a b * (gg.U (.letter (PL x)) a b)ᴴ)
  (hcolZ : ∀ x a b, colBlocks PΦ PL Zpar x a b = gg.U (.letter (PL x)) a b * Hpar x a b * (gg.U (.letter (PL x)) a b)ᴴ)

include hcolG in
/-- The column blocks of the generator family are the generator blocks conjugated by the letter
    gauge unitaries. -/
theorem colBlocks_Ggen (P : Bool) :
    colBlocks PΦ PL (Ggen P) = fun x a b => gg.U (.letter (PL x)) a b * Hgen P x a b * (gg.U (.letter (PL x)) a b)ᴴ :=
  funext fun x => funext fun a => funext fun b => hcolG P x a b

include hzero hcolG in
/-- **Two generators commuting with the fibres of the coupon map of a role give a port law** of the fibre family at
every atom of the coupon in the gauge. -/
theorem gsHolds_coupon_comm (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P Q : Bool)
    (m m' : ℕ) (z : List (Fin D)) (r : TagRefs) (a c : J₀)
    (hrel : ∀ h : RoleParity (physRoleOf T R (PCoup k)),
      shapeAt Pp.fibre PL (Hgen P) ((PSig).output (PCoup k)) m a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c * shapeAt Pp.fibre PL (Hgen Q) ((PSig).input (PCoup k)) m' a c) :
    GSHolds PΦ PL Ggen Zpar (physFam T R F gR hgR PΦ rdF z (Fin.castAdd _ (PCoup k), r) a c)
      (.comm P Q 0 false m m') := by
  show shapeAt PΦ PL (colBlocks PΦ PL (Ggen P)) _ m a c * _ =
    iPow 0 • (_ * shapeAt PΦ PL (colBlocks PΦ PL (Ggen Q)) _ m' a c * zShapeG PΦ PL Zpar _ false m' a c)
  rw [colBlocks_Ggen T R F Pp gg Ggen Hgen hcolG P, colBlocks_Ggen T R F Pp gg Ggen Hgen hcolG Q]
  simp only [zShapeG, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, iPow_zero, one_smul]
  exact physFam_comm_gauge T R F Pp gg gR hgR hzero rdF (Hgen P) (Hgen Q) m m' k z r a c hrel

include hzero hcolG in
/-- **Two generators acting alike on the fibres of the coupon map of a role give a port law** at its output. -/
theorem gsHolds_coupon_out (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P Q : Bool)
    (m m' : ℕ) (z : List (Fin D)) (r : TagRefs) (a c : J₀)
    (hrel : ∀ h : RoleParity (physRoleOf T R (PCoup k)),
      shapeAt Pp.fibre PL (Hgen P) ((PSig).output (PCoup k)) m a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c =
        shapeAt Pp.fibre PL (Hgen Q) ((PSig).output (PCoup k)) m' a c * Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c) :
    GSHolds PΦ PL Ggen Zpar (physFam T R F gR hgR PΦ rdF z (Fin.castAdd _ (PCoup k), r) a c)
      (.out P Q 0 m m') := by
  show shapeAt PΦ PL (colBlocks PΦ PL (Ggen P)) _ m a c * _ =
    iPow 0 • (shapeAt PΦ PL (colBlocks PΦ PL (Ggen Q)) _ m' a c * _)
  rw [colBlocks_Ggen T R F Pp gg Ggen Hgen hcolG P, colBlocks_Ggen T R F Pp gg Ggen Hgen hcolG Q, iPow_zero, one_smul]
  exact physFam_out_gauge T R F Pp gg gR hgR hzero rdF (Hgen P) (Hgen Q) m m' k z r a c hrel

include hzero hcolG in
/-- **Two generators acting alike after the fibres of the coupon map of a role give a port law** at its input. -/
theorem gsHolds_coupon_inn (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P Q : Bool)
    (m m' : ℕ) (z : List (Fin D)) (r : TagRefs) (a c : J₀)
    (hrel : ∀ h : RoleParity (physRoleOf T R (PCoup k)),
      Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c * shapeAt Pp.fibre PL (Hgen P) ((PSig).input (PCoup k)) m a c =
        Pp.fibre.map ⟨gR _ h, (hgR _ h).mem⟩ a c * shapeAt Pp.fibre PL (Hgen Q) ((PSig).input (PCoup k)) m' a c) :
    GSHolds PΦ PL Ggen Zpar (physFam T R F gR hgR PΦ rdF z (Fin.castAdd _ (PCoup k), r) a c)
      (.inn P Q 0 m m') := by
  show _ * shapeAt PΦ PL (colBlocks PΦ PL (Ggen P)) _ m a c =
    iPow 0 • (_ * shapeAt PΦ PL (colBlocks PΦ PL (Ggen Q)) _ m' a c)
  rw [colBlocks_Ggen T R F Pp gg Ggen Hgen hcolG P, colBlocks_Ggen T R F Pp gg Ggen Hgen hcolG Q, iPow_zero, one_smul]
  exact physFam_in_gauge T R F Pp gg gR hgR hzero rdF (Hgen P) (Hgen Q) m m' k z r a c hrel

end PhysBits


section PlainRoles

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := cutPalB pd) (0 : Mat (cutPalB pd).dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  (qL qR : LetterOps (Rg := Rg))

open scoped Notation.PCoup SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PΦ_q

/-- The roles whose bit laws carry no twisted generator: the root, the counit, the copy, the split, the cup, the cap
and the exchange of lines. -/
def PlainBitRole : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) → Prop
  | .root | .counit | .copy | .split _ | .cup _ | .cap _ | .swap _ _ => True
  | _ => False

variable (Ggen : Bool → ∀ x : Fin (physTables T R).letters,
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (Zpar : ∀ x : Fin (physTables T R).letters,
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (hcolG : ∀ P x a b, colBlocks PΦ PL (Ggen P) x a b =
    gg.U (.letter (PL x)) a b * cond P qR qL (PL x) () 0 0 a b * (gg.U (.letter (PL x)) a b)ᴴ)

include hzero hcolG in
/-- **The port laws of the roles without twisted generators** (Section 17, Clifford summands): from the unit laws of
these roles with the odd generators `qL`, `qR` in place of the units, every port law of the role holds at the fibre
family of the physical record tables at every atom of its coupon in the gauge. -/
theorem gsHolds_plainRole (hroot : UnitLawRoot T Pp qL qR) (hcounit : UnitLawCounit T Pp qL qR)
    (hcopy : UnitLawCopy T Pp qL qR) (hsplit : UnitLawSplit T Pp qL qR) (hcup : UnitLawCup T Pp qL qR)
    (hcap : UnitLawCap T Pp qL qR) (u : Fin 2 × Fin 2)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : PlainBitRole k)
    (z : List (Fin D)) (r : TagRefs) (a c : J₀) :
    ∀ rl ∈ roleRels (physRoles T R) u k, GSHolds PΦ PL Ggen Zpar
      (physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ rdF z (Fin.castAdd _ (PCoup k), r) a c) rl := by
  have Hc := gsHolds_coupon_comm T R (cutPalB pd) Pp gg (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero rdF Ggen Zpar
    (fun P x a b => cond P qR qL (PL x) () 0 0 a b) hcolG
  have Ho := gsHolds_coupon_out T R (cutPalB pd) Pp gg (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero rdF Ggen Zpar
    (fun P x a b => cond P qR qL (PL x) () 0 0 a b) hcolG
  have Hi := gsHolds_coupon_inn T R (cutPalB pd) Pp gg (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero rdF Ggen Zpar
    (fun P x a b => cond P qR qL (PL x) () 0 0 a b) hcolG
  intro rl hrl
  cases k with
  | root =>
    simp only [roleRels, List.mem_singleton] at hrl
    subst hrl
    exact Ho .root false true 0 0 z r a c fun h => hroot R h () 0 0 a c
  | counit =>
    simp only [roleRels, List.mem_singleton] at hrl
    subst hrl
    exact Hi .counit false true 0 0 z r a c fun h => hcounit R h () 0 0 a c
  | copy =>
    simp only [roleRels, prodRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl
    · exact Hc .copy false false 0 0 z r a c fun h => (hcopy R h () 0 0 a c).1
    · exact Hc .copy true true 1 0 z r a c fun h => (hcopy R h () 0 0 a c).2.1
    · exact Ho .copy true false 0 1 z r a c fun h => (hcopy R h () 0 0 a c).2.2
  | split o =>
    simp only [roleRels, prodRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl
    · exact Hc (.split o) false false 0 0 z r a c fun h => (hsplit R o h () 0 0 a c).1
    · exact Hc (.split o) true true 1 0 z r a c fun h => (hsplit R o h () 0 0 a c).2.1
    · exact Ho (.split o) true false 0 1 z r a c fun h => (hsplit R o h () 0 0 a c).2.2
  | cup o =>
    simp only [roleRels, prodRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl
    · exact Hc (.cup o) false false 0 0 z r a c fun h => (hcup R o h () 0 0 a c).1
    · exact Hc (.cup o) true true 1 0 z r a c fun h => (hcup R o h () 0 0 a c).2.1
    · exact Ho (.cup o) true false 0 1 z r a c fun h => (hcup R o h () 0 0 a c).2.2
  | cap o =>
    simp only [roleRels, capRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    · exact Hi (.cap o) true false 0 1 z r a c fun h => (hcap R o h () 0 0 a c).1
    · exact Hi (.cap o) false true 0 1 z r a c fun h => (hcap R o h () 0 0 a c).2
  | swap ℓ ℓ' =>
    simp only [roleRels, List.not_mem_nil] at hrl
  | edge o => exact hk.elim
  | evenField r => exact hk.elim
  | oddField r o => exact hk.elim
  | oddLeaf r o => exact hk.elim
  | exch ℓ o => exact hk.elim
  | block w => exact hk.elim

end PlainRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
