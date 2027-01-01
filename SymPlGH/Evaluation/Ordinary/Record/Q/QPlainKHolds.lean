module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysBitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGenProj
public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLegs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The port laws of the roles without twisted generators on the live coordinates

See Lemma 17.27.

The reader projectors keep the labels (`physPj_labels`). The family of the configured data of the physical record
tables at the points of the tags, in Kronecker coordinates (`physKindG`, with the controlled projectors as readers and
as grade controlled projectors), satisfies at every atom of a role without twisted generator all the port laws of the
role on the live coordinates (`kHolds_plainRole_live`): from the unit laws of the role with the odd generators
(`gsHolds_plainRole`), passed to Kronecker form (`gHolds_of_gsHolds`), between the reader projectors when these commute
with the letter operators (`gHolds_cfgFamily`), and restricted to the live coordinates (`kHolds_live_of_gHolds`).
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

/-- The restriction of a family to the live coordinates is the submatrix at the embedded tuples. -/
theorem liveFam_eq_submatrix {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (K : KronCoords n J₀)
    (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)] {A : Type} {inp out : A → List (Fin n)}
    (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ) (k : A) (a c : J₀) :
    liveFam K live Ψk k a c =
      (Ψk k a c).submatrix (embW (liveEmb K live) (out k)) (embW (liveEmb K live) (inp k)) := rfl

section Labels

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
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x)) {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

/-- **The reader projectors keep the labels.** -/
theorem physPj_labels {k : ℕ} (z : Fin k → Fin D) (x : Fin (physTables T R).letters) (t : ℕ)
    (s s' : Fin (pdim Φ (someL (physLetterT T R)) x)) (h : physPj T R F Φ C RQℓ hRQℓ e z x t s s' ≠ 0) :
    coordLabels Φ (someL (physLetterT T R)) x s = coordLabels Φ (someL (physLetterT T R)) x s' := by
  classical
  by_cases hx : IsSortT (physRoles T R) x
  · rw [phys_h_pj T R F Φ C RQℓ hRQℓ e z x t hx] at h
    exact readerKron_labels Φ (someL (physLetterT T R)) x _ s s' h
  · simp only [physPj, hx, ↓reduceIte, Matrix.one_apply] at h
    split_ifs at h with hss
    · rw [hss]
    · exact absurd rfl h

end Labels

section PlainLive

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

/-- **A port law of the fibre family of an atom read through the letter columns is a port law on the live
coordinates** (Lemma 17.27 type Q) of the family of the configured data in Kronecker coordinates: passed to
Kronecker form when the letter operators keep the labels (`hGl`, `hZl`), between the reader projectors when they commute
with the letter operators (`hcomm`), and restricted to the live coordinates when the letter operators keep them and
restrict there to the odd generators and the parity of the bit coordinates (`hLG`). -/
theorem kHolds_physKron_live_of_gs
    (hGl : ∀ P x s s', Ggen P x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hZl : ∀ x s s', Zpar x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) Ggen Zpar
      fun x => physPj T R (cutPalB pd) PΦ C RQℓ hRQℓ e z x t')
    (hLG : LiveGens (fullCoords PΦ PL) Ggen Zpar live Cq sec rS)
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) (b d : J₀) (rl : QRel)
    (h : GSHolds PΦ PL Ggen Zpar
      (physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF (List.ofFn t) a b d) rl) :
    KHolds Cq sec rS (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
      (out := fun a => (PSig).output a.1) (PKron t) a b d) rl := by
  have h2 := gHolds_of_gsHolds hGl hZl _ rl h
  have h3 := gHolds_cfgFamily PRo (physRoleOf T R) PΦ PL Ggen Zpar
    (physPj T R (cutPalB pd) PΦ C RQℓ hRQℓ e t) (physPj T R (cutPalB pd) PΦ C RQℓ hRQℓ e t) (hcomm t) (hcomm t)
    (physPj_labels T R (cutPalB pd) PΦ C RQℓ hRQℓ e t) (physPj_labels T R (cutPalB pd) PΦ C RQℓ hRQℓ e t)
    (physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF (List.ofFn t)) _ b d rl h2
  have e1 := phys_h_leg_g T R (cutPalB pd) PΦ C O RQℓ hRQℓ RQℓ hRQℓ (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero RdF RQ h_rq
    hO e (fun _ _ _ _ => rfl) t a
  have h4 : GHolds (fullCoords PΦ PL) Ggen Zpar ((PKron t) a b d) rl := by
    show GHolds (fullCoords PΦ PL) Ggen Zpar (kronAt PΦ PL _ b d *
      (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx)) b d * (kronAt PΦ PL _ b d)ᴴ) rl
    rw [e1]
    exact h3
  rw [liveFam_eq_submatrix]
  exact kHolds_live_of_gHolds hLG _ rl h4

include hzero hcolG in
/-- **The port laws of a role without twisted generator on the live coordinates** (Lemma 17.27 type Q): from the
unit laws of the roles with the odd generators `qL`, `qR` (`gsHolds_plainRole`), when the letter operators read through
the letter columns are the generators in the gauge (`hcolG`). -/
theorem kHolds_plainRole_live (hroot : UnitLawRoot T Pp qL qR) (hcounit : UnitLawCounit T Pp qL qR)
    (hcopy : UnitLawCopy T Pp qL qR) (hsplit : UnitLawSplit T Pp qL qR) (hcup : UnitLawCup T Pp qL qR)
    (hcap : UnitLawCap T Pp qL qR)
    (hGl : ∀ P x s s', Ggen P x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hZl : ∀ x s s', Zpar x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) Ggen Zpar
      fun x => physPj T R (cutPalB pd) PΦ C RQℓ hRQℓ e z x t')
    (hLG : LiveGens (fullCoords PΦ PL) Ggen Zpar live Cq sec rS)
    (u : Fin 2 × Fin 2) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : PlainBitRole k)
    {kt : ℕ} (t : Fin kt → Fin D) (r : TagRefs) (b d : J₀) :
    ∀ rl ∈ roleRels PRo u k, KHolds Cq sec rS
      (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
        (out := fun a => (PSig).output a.1) (PKron t) (Fin.castAdd _ ((PRo).coupon k), r) b d) rl := fun rl hrl =>
  kHolds_physKron_live_of_gs T R Pp gg hzero C O hO RQℓ hRQℓ RQ h_rq e Ggen Zpar hGl hZl hcomm hLG t _ b d rl
    (gsHolds_plainRole T R Pp gg hzero RdF qL qR Ggen Zpar hcolG hroot hcounit hcopy hsplit hcup hcap u k hk
      (List.ofFn t) r b d rl hrl)

/-- **The port laws of a reader on the live coordinates** (Section 17, Clifford summands): both generators commute
with its fibre family read through the letter columns (`hrdG`). -/
theorem kHolds_reader_live
    (hGl : ∀ P x s s', Ggen P x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hZl : ∀ x s s', Zpar x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) Ggen Zpar
      fun x => physPj T R (cutPalB pd) PΦ C RQℓ hRQℓ e z x t')
    (hLG : LiveGens (fullCoords PΦ PL) Ggen Zpar live Cq sec rS)
    (hrdG : ∀ (z : List (Fin D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : J₀) (P : Bool),
      GSHolds PΦ PL Ggen Zpar
        (physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF z (Fin.natAdd _ x, r) b d)
        (.comm P P 0 false 0 0))
    {kt : ℕ} (t : Fin kt → Fin D) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : J₀) :
    ∀ rl ∈ pairRels false false true true 0 0 false 0 0, KHolds Cq sec rS
      (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
        (out := fun a => (PSig).output a.1) (PKron t) (Fin.natAdd _ x, r) b d) rl := by
  intro rl hrl
  simp only [pairRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl
  · exact kHolds_physKron_live_of_gs T R Pp gg hzero C O hO RQℓ hRQℓ RQ h_rq e Ggen Zpar hGl hZl hcomm hLG t _ b d _
      (hrdG _ x r b d false)
  · exact kHolds_physKron_live_of_gs T R Pp gg hzero C O hO RQℓ hRQℓ RQ h_rq e Ggen Zpar hGl hZl hcomm hLG t _ b d _
      (hrdG _ x r b d true)

end PlainLive

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
