module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPlainKHolds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLineParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitParLive
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The totals of the bit blocks of the fibre family of the physical record tables

Section 17 (Clifford summands: the matrix units are even), Lemma 17.16 (every generated map is even).

The steps of the lines of the physical record tables (`physLst`): the permutation of a line letter, none at a sort
letter. Every word of an atom splits into lines, other letters and lines (`physAtom_lineSplit`). So when the parity of
the coordinates is the parity of the carriers of the bits plus the parity of the lines at their left labels, the
reader projectors and the fibre family of the atoms commute with the parity, and the parity of the carriers is the
letter operator of the parity, every nonzero bit block of the family of the configured data on the live coordinates has
the total of the parities of the lines of the words of its atom between its outer labels (`physKron_bitSum`).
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
open SymPlGH.Algebra.Super (gradingOp sgn)
open Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Steps

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  {J₀ : Type} (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

open Classical in
/-- **The steps of the lines** of the physical record tables: the permutation of a line letter, none at a sort letter.
-/
def physLst (x : Fin (physTables T R).letters) : Option (Equiv.Perm J₀) :=
  if h : ∃ ℓ : LineLetter Lf.period, (physRoles T R).letter (CompiledLetter.ofLine ℓ) = x then some (lineR h.choose)
  else none

/-- A line letter is listed with its line. -/
theorem physLst_line (ℓ : LineLetter Lf.period) :
    physLst T R lineR ((physRoles T R).letter (CompiledLetter.ofLine ℓ)) = some (lineR ℓ) := by
  classical
  have h : ∃ ℓ' : LineLetter Lf.period, (physRoles T R).letter (CompiledLetter.ofLine ℓ') =
      (physRoles T R).letter (CompiledLetter.ofLine ℓ) := ⟨ℓ, rfl⟩
  unfold physLst
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have key : ∀ ℓ' : LineLetter Lf.period, CompiledLetter.ofLine ℓ' = CompiledLetter.ofLine ℓ → ℓ' = ℓ := by
    rintro ⟨r', d'⟩ e
    obtain ⟨r, d⟩ := ℓ
    simp only [CompiledLetter.ofLine, CompiledLetter.line.injEq] at e
    rw [e.1, e.2]
  rw [key _ ((physRoles T R).letter_injective h.choose_spec)]

/-- A sort letter is not listed. -/
theorem physLst_sort {x : Fin (physTables T R).letters} (hx : IsSortT (physRoles T R) x) :
    physLst T R lineR x = none := by
  classical
  unfold physLst
  split_ifs with h
  · exact absurd h fun ⟨ℓ, h⟩ => hx ℓ h
  · rfl

/-- The strand letter is not listed. -/
theorem physLst_even : physLst T R lineR ((physRoles T R).letter .even) = none :=
  physLst_sort T R lineR (isSortT_even _)

/-- **The words of every atom split into lines, other letters and lines.** -/
theorem physAtom_lineSplit (a : RefAtom (withReaders (physTables T R).signature)) :
    LineSplit (physLst T R lineR) ((withReaders (physTables T R).signature).output a.1) ∧
      LineSplit (physLst T R lineR) ((withReaders (physTables T R).signature).input a.1) := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    have ho : (withReaders (physTables T R).signature).output (Fin.castAdd _ c) =
        ((physRoleOf T R c).output (physRoles T R).words).map (physRoles T R).letter := by
      rw [withReaders_output_coupon, ← (physRoles T R).output_eq, physRoles_coupon_roleOf]
    have hi : (withReaders (physTables T R).signature).input (Fin.castAdd _ c) =
        (physRoleOf T R c).input.map (physRoles T R).letter := by
      rw [withReaders_input_coupon, ← (physRoles T R).input_eq, physRoles_coupon_roleOf]
    show LineSplit _ ((withReaders (physTables T R).signature).output (Fin.castAdd _ c)) ∧
      LineSplit _ ((withReaders (physTables T R).signature).input (Fin.castAdd _ c))
    rw [ho, hi]
    generalize physRoleOf T R c = k
    refine ⟨?_, lineSplit_of_length_le_two _ _ (by cases k <;> simp [CompiledRole.input])⟩
    cases k with
    | block w =>
      simp only [CompiledRole.output, List.map_append, List.map_map, List.map_cons, List.map_nil]
      refine lineSplit_lines_append _ _ (fun x hx => ?_) _ (physLst_even T R lineR)
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
      show (physLst T R lineR ((physRoles T R).letter (CompiledLetter.ofLine ℓ))).isSome = true
      rw [physLst_line]
      rfl
    | _ => exact lineSplit_of_length_le_two _ _ (by simp [CompiledRole.output])
  | right x =>
    show LineSplit _ ((withReaders (physTables T R).signature).output (Fin.natAdd _ x)) ∧
      LineSplit _ ((withReaders (physTables T R).signature).input (Fin.natAdd _ x))
    rw [withReaders_output_reader, withReaders_input_reader]
    exact ⟨lineSplit_one _ x, lineSplit_one _ x⟩

end Steps

section BitSum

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
  (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := F) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  (hO : OpsLiteral C O) {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp) (lineR : LineLetter Lf.period → Equiv.Perm J₀)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2 Notation.PRo Notation.PKs

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) => codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v))

open scoped Notation.PKron

include hzero in
/-- The family of the configured data at the points of the tags is the family configured by the reader projectors. -/
theorem physKindG_Ψ_physPj {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) :
    (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx)) =
      cfgFamily PRo (physRoleOf T R) Φ PL (physPj T R F Φ C RQℓ hRQℓ e t) (physPj T R F Φ C RQℓ hRQℓ e t)
        (physFam T R F gR hgR Φ RdF (List.ofFn t)) a :=
  phys_h_leg_g T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq hO e (fun _ _ _ _ => rfl) t a

/-- **The parity of the lines of an atom between two labels**: that of its output word plus that of its input word. -/
def physLineOff (gl : Fin (physTables T R).letters → J₀ → ZMod 2) (a : Fin (PSig).coupons) (b d : J₀) : ZMod 2 :=
  lineOffW (physLst T R lineR) gl ((PSig).output a) b d + lineOffW (physLst T R lineR) gl ((PSig).input a) b d

variable (Γ Γc γ : ∀ x : Fin (physTables T R).letters, Fin (pdim Φ PL x) → ZMod 2)
  (gl : Fin (physTables T R).letters → J₀ → ZMod 2)

/-- **The configured family in Kronecker coordinates is homogeneous for the parity of the carriers** of the degree
of the parities of the lines of its atom between its outer labels (Section 17), when the parity of the
coordinates is that of the carriers plus that of the lines at their left labels (`hs`, `hγ`, `hgl0`), the coordinates
of the lines step their labels (`hl`), and the reader projectors (`hΓP`) and the fibre family of the atoms (`hΨF`)
commute with the parity. -/
theorem physCfg_homog (hs : ∀ x t, Γ x t = Γc x t + γ x t)
    (hγ : ∀ x t, γ x t = gl x (coordLabels Φ PL x t).1)
    (hgl0 : ∀ x, physLst T R lineR x = none → gl x = fun _ => 0)
    (hl : ∀ x t (π : Equiv.Perm J₀), physLst T R lineR x = some π →
      (coordLabels Φ PL x t).2 = π (coordLabels Φ PL x t).1)
    (hΓP : ∀ {kt : ℕ} (z : Fin kt → Fin D) x t,
      gradingOp (Γ x) * physPj T R F Φ C RQℓ hRQℓ e z x t = physPj T R F Φ C RQℓ hRQℓ e z x t * gradingOp (Γ x))
    (hΨF : ∀ (z : List (Fin D)) (a : RefAtom PSig) (b d : J₀),
      (kronAt Φ PL ((PSig).output a.1) b d)ᴴ * posOp ((PSig).output a.1) (gradFam Γ) *
          kronAt Φ PL ((PSig).output a.1) b d * physFam T R F gR hgR Φ RdF z a b d =
        physFam T R F gR hgR Φ RdF z a b d *
          ((kronAt Φ PL ((PSig).input a.1) b d)ᴴ * posOp ((PSig).input a.1) (gradFam Γ) *
            kronAt Φ PL ((PSig).input a.1) b d))
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) (b d : J₀) :
    posOp ((PSig).output a.1) (gradFam Γc) * (kronAt Φ PL ((PSig).output a.1) b d *
        cfgFamily PRo (physRoleOf T R) Φ PL (physPj T R F Φ C RQℓ hRQℓ e t) (physPj T R F Φ C RQℓ hRQℓ e t)
          (physFam T R F gR hgR Φ RdF (List.ofFn t)) a b d * (kronAt Φ PL ((PSig).input a.1) b d)ᴴ) *
        posOp ((PSig).input a.1) (gradFam Γc) =
      sgn (physLineOff T R lineR gl a.1 b d) • (kronAt Φ PL ((PSig).output a.1) b d *
        cfgFamily PRo (physRoleOf T R) Φ PL (physPj T R F Φ C RQℓ hRQℓ e t) (physPj T R F Φ C RQℓ hRQℓ e t)
          (physFam T R F gR hgR Φ RdF (List.ofFn t)) a b d * (kronAt Φ PL ((PSig).input a.1) b d)ᴴ) := by
  obtain ⟨hwo, hwi⟩ := physAtom_lineSplit T R lineR a
  exact homog_of_comm_split Γ Γc γ hs _
    (kronCfg_comm_grading PRo (physRoleOf T R) (physPj T R F Φ C RQℓ hRQℓ e t) (physPj T R F Φ C RQℓ hRQℓ e t)
      (physFam T R F gR hgR Φ RdF (List.ofFn t)) (physPj_labels T R F Φ C RQℓ hRQℓ e t)
      (physPj_labels T R F Φ C RQℓ hRQℓ e t) Γ (hΓP t) (hΓP t) a b d (hΨF _ a b d)) _
    fun o i h => kron_wordPar_line Φ PL (physLst T R lineR) gl γ hγ hl hgl0 hwo hwi b d _ o i h

include hzero in
/-- **The family of the configured data is homogeneous for the parity of the carriers** (`physCfg_homog`), being the
configured family (`physKindG_Ψ_physPj`). -/
theorem physKron_homog (hs : ∀ x t, Γ x t = Γc x t + γ x t)
    (hγ : ∀ x t, γ x t = gl x (coordLabels Φ PL x t).1)
    (hgl0 : ∀ x, physLst T R lineR x = none → gl x = fun _ => 0)
    (hl : ∀ x t (π : Equiv.Perm J₀), physLst T R lineR x = some π →
      (coordLabels Φ PL x t).2 = π (coordLabels Φ PL x t).1)
    (hΓP : ∀ {kt : ℕ} (z : Fin kt → Fin D) x t,
      gradingOp (Γ x) * physPj T R F Φ C RQℓ hRQℓ e z x t = physPj T R F Φ C RQℓ hRQℓ e z x t * gradingOp (Γ x))
    (hΨF : ∀ (z : List (Fin D)) (a : RefAtom PSig) (b d : J₀),
      (kronAt Φ PL ((PSig).output a.1) b d)ᴴ * posOp ((PSig).output a.1) (gradFam Γ) *
          kronAt Φ PL ((PSig).output a.1) b d * physFam T R F gR hgR Φ RdF z a b d =
        physFam T R F gR hgR Φ RdF z a b d *
          ((kronAt Φ PL ((PSig).input a.1) b d)ᴴ * posOp ((PSig).input a.1) (gradFam Γ) *
            kronAt Φ PL ((PSig).input a.1) b d))
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) (b d : J₀) :
    posOp ((PSig).output a.1) (gradFam Γc) * (PKron t) a b d * posOp ((PSig).input a.1) (gradFam Γc) =
      sgn (physLineOff T R lineR gl a.1 b d) • (PKron t) a b d := by
  have h := physCfg_homog T R F Φ C RQℓ hRQℓ RQ h_rq gR hgR e lineR Γ Γc γ gl hs hγ hgl0 hl hΓP hΨF t a b d
  rw [← physKindG_Ψ_physPj T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e t a] at h
  exact h

variable (Ggen : Bool → ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim Φ PL x)) (Fin (pdim Φ PL x)) ℂ)
  {live : ∀ x, Fin (pdim Φ PL x) → Prop} [∀ x, DecidablePred (live x)]
  {Cq : QCoordsK (liveCoords (fullCoords Φ PL) live)} {sec : ∀ x, Fin (Cq.dim₀ x) → Fin 2}
  {rS : Fin (physTables T R).letters → Bool}

include hzero in
/-- **The nonzero bit blocks of the family of the configured data on the live coordinates have the total of the
parities of the lines of their atom** between its outer labels (the hypothesis `hpar` of the bit split of the atoms),
when moreover the letter operator of the parity is the parity of the carriers (`hZ`), keeps the live coordinates
(`hzc`) and restricts there to the parity of the bits (`hLG`). -/
theorem physKron_bitSum (hs : ∀ x t, Γ x t = Γc x t + γ x t)
    (hγ : ∀ x t, γ x t = gl x (coordLabels Φ PL x t).1)
    (hgl0 : ∀ x, physLst T R lineR x = none → gl x = fun _ => 0)
    (hl : ∀ x t (π : Equiv.Perm J₀), physLst T R lineR x = some π →
      (coordLabels Φ PL x t).2 = π (coordLabels Φ PL x t).1)
    (hΓP : ∀ {kt : ℕ} (z : Fin kt → Fin D) x t,
      gradingOp (Γ x) * physPj T R F Φ C RQℓ hRQℓ e z x t = physPj T R F Φ C RQℓ hRQℓ e z x t * gradingOp (Γ x))
    (hΨF : ∀ (z : List (Fin D)) (a : RefAtom PSig) (b d : J₀),
      (kronAt Φ PL ((PSig).output a.1) b d)ᴴ * posOp ((PSig).output a.1) (gradFam Γ) *
          kronAt Φ PL ((PSig).output a.1) b d * physFam T R F gR hgR Φ RdF z a b d =
        physFam T R F gR hgR Φ RdF z a b d *
          ((kronAt Φ PL ((PSig).input a.1) b d)ᴴ * posOp ((PSig).input a.1) (gradFam Γ) *
            kronAt Φ PL ((PSig).input a.1) b d))
    (hLG : LiveGens (fullCoords Φ PL) Ggen (fun x => gradingOp (Γc x)) live Cq sec rS)
    (hzc : ∀ x t s, gradingOp (Γc x) (liveEmb (fullCoords Φ PL) live x t) s ≠ 0 →
      ∃ t', liveEmb (fullCoords Φ PL) live x t' = s)
    {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom PSig) (b d : J₀) (j : WordIdx Cq.dim₀ ((PSig).output a.1))
    (i : WordIdx Cq.dim₀ ((PSig).input a.1)) (y : WordIdx Cq.μx ((PSig).output a.1) × WordIdx Cq.μx ((PSig).input a.1))
    (hne : bitBlk Cq.sp (liveFam (fullCoords Φ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
      (out := fun a => (PSig).output a.1) (PKron t) a b d) j i y.1 y.2 ≠ 0) :
    bitSum ((PSig).output a.1) ((PSig).input a.1) y = physLineOff T R lineR gl a.1 b d := by
  rw [liveFam_eq_submatrix] at hne
  exact bitSum_live_of_homog hLG hzc _ _
    (physKron_homog T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO e lineR Γ Γc γ gl hs hγ hgl0 hl hΓP hΨF t a b d)
    j i y hne

end BitSum

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
