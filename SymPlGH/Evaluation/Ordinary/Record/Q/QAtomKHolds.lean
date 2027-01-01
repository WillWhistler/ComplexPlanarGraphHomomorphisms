module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPlainKHolds
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The port laws of all atoms on the live coordinates

Section 17 (Clifford summands: the port laws of the roles and readers), Lemma 17.27.

The family of the configured data of the physical record tables at the points of the tags, restricted to the live
coordinates, satisfies the port laws of every atom (`atomRels`, `kHolds_atoms_live`): at a role without twisted
generator from its unit laws (`kHolds_plainRole_live`), at a reader from the reader commutation
(`kHolds_reader_live`), and at a role with a twisted generator by the port laws of the twisted roles (`htw`).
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

section AtomsLive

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
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (O : CodeOps (cutPalB pd)) (hO : OpsLiteral C O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB pd).dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := cutPalB pd) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB pd).dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := cutPalB pd) (RQ x)) {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)
  (qL qR : LetterOps (Rg := Rg))

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PΦ_q Notation.PRo Notation.PSig_2
  Notation.PKs

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) => codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v))

open scoped Notation.PKs_q Notation.PKron_q

variable (Ggen : Bool → ∀ x : Fin (physTables T R).letters,
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (Zpar : ∀ x : Fin (physTables T R).letters,
    Matrix (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x))
      (Fin (pdim (Pp.gauge gg).fibre (someL (physLetterT T R)) x)) ℂ)
  (hcolG : ∀ P x a b, colBlocks PΦ PL (Ggen P) x a b =
    gg.U (.letter (PL x)) a b * cond P qR qL (PL x) () 0 0 a b * (gg.U (.letter (PL x)) a b)ᴴ)
  {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
  {Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)} {sec : ∀ x, Fin (Cq.dim₀ x) → Fin 2}
  {rS : Fin (physTables T R).letters → Bool}

include hzero hcolG in
/-- **The port laws of every atom on the live coordinates** (Section 17, Clifford summands): at the roles without
twisted generator from their unit laws with the odd generators, at the readers from the reader commutation (`hrdG`),
and at the roles with a twisted generator by their port laws (`htw`), with the edge and line bits `uE`. -/
theorem kHolds_atoms_live (hroot : UnitLawRoot T Pp qL qR) (hcounit : UnitLawCounit T Pp qL qR)
    (hcopy : UnitLawCopy T Pp qL qR) (hsplit : UnitLawSplit T Pp qL qR) (hcup : UnitLawCup T Pp qL qR)
    (hcap : UnitLawCap T Pp qL qR)
    (hGl : ∀ P x s s', Ggen P x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hZl : ∀ x s s', Zpar x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) Ggen Zpar
      fun x => physPj T R (cutPalB pd) PΦ C RQℓ hRQℓ e z x t')
    (hLG : LiveGens (fullCoords PΦ PL) Ggen Zpar live Cq sec rS)
    (hrdG : ∀ (z : List (Fin D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : J₀) (P : Bool),
      GSHolds PΦ PL Ggen Zpar
        (physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF z (Fin.natAdd _ x, r) b d)
        (.comm P P 0 false 0 0))
    {kt : ℕ} (uE : RefAtom PSig → Fin 2 × Fin 2) (t : Fin kt → Fin D) (b d : J₀)
    (htw : ∀ (c : Fin (physTables T R).signature.coupons) (r : TagRefs),
      ¬ PlainBitRole (physRoleOf T R c) → ∀ rl ∈ roleRels PRo (uE (Fin.castAdd _ c, r)) (physRoleOf T R c),
        KHolds Cq sec rS (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
          (out := fun a => (PSig).output a.1) (PKron t) (Fin.castAdd _ c, r) b d) rl)
    (a : RefAtom PSig) :
    ∀ rl ∈ atomRels PRo (physRoleOf T R) uE a, KHolds Cq sec rS
      (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
        (out := fun a => (PSig).output a.1) (PKron t) a b d) rl := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    intro rl hrl
    simp only [atomRels, Fin.addCases_left] at hrl
    by_cases hp : PlainBitRole (physRoleOf T R c)
    · obtain ⟨k, rfl⟩ : ∃ k, (PRo).coupon k = c := ⟨_, physRoles_coupon_roleOf T R c⟩
      rw [physRoles_roleOf_coupon] at hp hrl
      exact kHolds_plainRole_live T R Pp gg hzero C O hO RQℓ hRQℓ RQ h_rq e qL qR Ggen Zpar hcolG hroot hcounit hcopy
        hsplit hcup hcap hGl hZl hcomm hLG _ k hp t r b d rl hrl
    · exact htw c r hp rl hrl
  | right x =>
    intro rl hrl
    simp only [atomRels, Fin.addCases_right] at hrl
    exact kHolds_reader_live T R Pp gg hzero C O hO RQℓ hRQℓ RQ h_rq e Ggen Zpar hGl hZl hcomm hLG hrdG t x r b d rl hrl

end AtomsLive

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
