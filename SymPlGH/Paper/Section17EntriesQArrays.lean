module

public import SymPlGH.Paper.Section17EntriesQLast

/-!
# Lemma 17.27 for Clifford summands: the arrays from the data of a face label

The data of a closed expression at an exterior label (`QLabelData`) give the arrays of its atoms in the form of the
proof of Lemma 17.27 for Clifford summands. Every array is a sum over the twist of a matrix part on the strands
times a bit part (`label_mat_split`); at all bits the bit part is a fixed number, zero or a power of `ι`, times the
weight of a code (`label_bt_phase`); the weighted matrix part of a code is the kernel of the strand program of the
coded atom (`labelProg`, `labelProg_kern`), whose moves have their kernels in the slot tables
(`labelProg_tab`), act on the slots of the words of the atom (`labelProg_range`,
`labelProg_width`) and are homogeneous (`labelProg_homog`). The arc program on the instantiated codes
of the Q template of the expression computes the value of the closed strand program at every list of codes
(`label_strandValueProgram_template`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary SymPlGH.Complexity.Structured
open SymPlGH.Core (fourthPhase fourthPhase_add evenLift)
open Matrix

section LabelData

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {nb : Fin n → ℕ}
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] {codeLetter : Fin m → Fin 4 → Fin m}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {sd : ℕ} [NeZero sd] {par : Fin sd → ZMod 2}
  {Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K}
  {tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits)}
  {sc : Fin n → ℕ} {atomQ : A → List (RefEntryL m R nA nC × Bool)} {Oc : Type} {ocOf : A → Oc}
  {tabQ : Oc → QLocal} {offF : Oc → List (Option (Fin 2))} {pinF : Oc → Option (Fin 2)} {χF : Oc → List (ZMod 2)}
  {ι : L.K} {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {e : PExpr A inp out [] []} {dim : Fin n → ℕ}
  {mat : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K}
  (Dt : QLabelData nb codeLetter L par Tab tabP sc atomQ ocOf tabQ offF pinF χF ι j z e mat)

open Classical in
/-- The matrix part of an atom at a twist, zero off the atoms of the expression. -/
def labelM0 (c : A) (τ : Fin 2) :
    Matrix (WordIdx (strandDim (d := sd) sc) (out c)) (WordIdx (strandDim (d := sd) sc) (inp c)) L.K :=
  if h : c ∈ PExpr.atoms e then Dt.M₀ ⟨c, h⟩ τ else 0

open Classical in
/-- The bit part of an atom at a twist, zero off the atoms of the expression. -/
def labelBt (c : A) (τ : Fin 2) : Matrix (WordIdx Dt.μ (out c)) (WordIdx Dt.μ (inp c)) L.K :=
  if h : c ∈ PExpr.atoms e then Dt.Bt ⟨c, h⟩ τ else 0

theorem labelM0_of_mem {c : A} (h : c ∈ PExpr.atoms e) (τ : Fin 2) : labelM0 Dt c τ = Dt.M₀ ⟨c, h⟩ τ := by
  unfold labelM0; rw [dif_pos h]

theorem labelBt_of_mem {c : A} (h : c ∈ PExpr.atoms e) (τ : Fin 2) : labelBt Dt c τ = Dt.Bt ⟨c, h⟩ τ := by
  unfold labelBt; rw [dif_pos h]

/-- **Every array is a sum over the twist of a matrix part times a bit part.** -/
theorem label_mat_split (c : A) (h : c ∈ PExpr.atoms e) : mat c = ∑ τ, krW Dt.sp (labelM0 Dt c τ) (labelBt Dt c τ) := by
  rw [Dt.hmat ⟨c, h⟩]
  simp only [labelM0_of_mem Dt h, labelBt_of_mem Dt h]

/-- **At all bits the bit part is a fixed number, zero or a power of `ι`, times the weight of a code.** -/
theorem label_bt_phase (hι : ι ^ 2 = -1) (c : A) (h : c ∈ PExpr.atoms e) (o : WordIdx Dt.μ (out c))
    (i : WordIdx Dt.μ (inp c)) :
    ∃ ex : Option (ZMod 4), ∃ k : ZMod 4, ∀ τ, labelBt Dt c τ o i = ex.elim 0 (fourthPhase ι) * qWeight ι k τ := by
  classical
  have hB := Dt.hB ⟨c, h⟩
  set y := bitWordList nb Dt.bx (out c) o ++ bitWordList nb Dt.bx (inp c) i
  by_cases hr : LocalRowsOK (tabQ (ocOf c)) y
  · refine ⟨some (localExp (tabQ (ocOf c)) y),
      evenLift (localAtt (tabQ (ocOf c)) y) + localKappa (tabQ (ocOf c)), fun τ => ?_⟩
    rw [labelBt_of_mem Dt h, hB τ o i, if_pos hr, fourthPhase_add ι hι]
    rfl
  · refine ⟨none, 0, fun τ => ?_⟩
    rw [labelBt_of_mem Dt h, hB τ o i, if_neg hr]
    simp

/-- **The strand program of an atom at a code**: the moves of its flagged local entries, instantiated at the table of
the label and the tuples, the flagged entry with the coded letter. -/
def labelProg (c : A) (k : ZMod 4) : List (Move L.K sd) :=
  (atomQ c).map fun tb =>
    (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter [(k : Fin 4)] (tb.1, (tb.2, 0)))).1

theorem labelProg_eq (c : A) (h : c ∈ PExpr.atoms e) (k : ZMod 4) :
    labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j) (z := z) (atomQ := atomQ)
        c k =
      qAtomProg (fun a : AtomsOf e => atomQ a.1) (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter Tab
        (⟨c, h⟩, k) := rfl

include Dt in
/-- **The weighted matrix part of an atom at a code is the kernel of its strand program.** -/
theorem labelProg_kern (c : A) (h : c ∈ PExpr.atoms e) (k : ZMod 4) (y : WordIdx (strandDim (d := sd) sc) (out c))
    (w : WordIdx (strandDim (d := sd) sc) (inp c)) :
    (∑ τ, qWeight ι k τ • labelM0 Dt c τ) y w =
      kern par (labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j) (z := z)
        (atomQ := atomQ) c k) (toListS sc (out c) y) (toListS sc (inp c) w) := by
  simp only [labelM0_of_mem Dt h]
  rw [labelProg_eq c h k]
  exact Dt.hR.mat_eq (⟨c, h⟩, k) y w

include Dt in
theorem labelProg_range (c : A) (h : c ∈ PExpr.atoms e) (k : ZMod 4) :
    InRange (labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j) (z := z)
      (atomQ := atomQ) c k) (strandLen sc (inp c)) := by
  rw [labelProg_eq c h k]
  exact Dt.hR.inRange (⟨c, h⟩, k)

include Dt in
theorem labelProg_width (c : A) (h : c ∈ PExpr.atoms e) (k : ZMod 4) :
    widthOut (labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j) (z := z)
      (atomQ := atomQ) c k) (strandLen sc (inp c)) = strandLen sc (out c) := by
  rw [labelProg_eq c h k]
  exact Dt.hR.widthOut (⟨c, h⟩, k)

include Dt in
theorem labelProg_homog (c : A) (h : c ∈ PExpr.atoms e) (k : ZMod 4) :
    ∀ μ ∈ labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j) (z := z)
      (atomQ := atomQ) c k, ∃ sh, MoveHomog par (μ, sh) := by
  intro μ hμ
  obtain ⟨tb, htb, rfl⟩ := List.mem_map.1 hμ
  exact ⟨_, Dt.hH ⟨c, h⟩ (k : Fin 4) tb htb⟩

/-- **The kernels of the strand programs of the coded atoms lie in the slot tables.** -/
theorem labelProg_tab (c : A) (k : ZMod 4) :
    ∀ μ ∈ labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j)
      (z := z) (atomQ := atomQ) c k, KernelIn (Set.range Tab) μ := by
  intro μ hμ
  obtain ⟨tb, -, rfl⟩ := List.mem_map.1 hμ
  exact kernelIn_toMove Tab _

theorem labelProg_length (c : A) (k : ZMod 4) :
    (labelProg (L := L) (sd := sd) (Tab := Tab) (codeLetter := codeLetter) (tabP := tabP) (j := j)
      (z := z) (atomQ := atomQ) c k).length = (atomQ c).length := List.length_map _

include Dt in
/-- **The arc program on the instantiated codes of the Q template of the expression computes the value of the closed
strand program**, at every list of codes. -/
theorem label_strandValueProgram_template (cs : List (Fin 4)) :
    (strandValueProgram L par Tab).run
        ((qTemplateOf nb sc atomQ ocOf e).1.map (qInstantiateL codeLetter (tabOfProgramAt tabP j) z cs)) =
      Strand.value par
        ((((qTemplateOf nb sc atomQ ocOf e).1.map (qInstantiateL codeLetter (tabOfProgramAt tabP j) z cs)).map
          MoveCode.decode).map fun μ => μ.1.toMove Tab) := by
  rw [← qTemplateOf_liftIn (D := D) nb sc atomQ ocOf e]
  exact strandValueProgram_qLayerEntries shiftRefL (fun a : AtomsOf e => atomQ a.1)
    (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter sc L par Tab (fun a b x => shiftRefL_shiftRefL a b x)
    (fun k x => instantiateRefL_shiftRefL _ z k x) cs _ Dt.hR Dt.hH (PExpr.liftAtoms e)

include Dt in
/-- **The closed strand program of the Q template of the expression is valid** at every list of codes. -/
theorem label_closed_valid (cs : List (Fin 4)) :
    InRange ((((qTemplateOf nb sc atomQ ocOf e).1.map (qInstantiateL codeLetter (tabOfProgramAt tabP j) z cs)).map
        MoveCode.decode).map fun μ => μ.1.toMove Tab) 0 ∧
      widthOut ((((qTemplateOf nb sc atomQ ocOf e).1.map (qInstantiateL codeLetter (tabOfProgramAt tabP j) z cs)).map
        MoveCode.decode).map fun μ => μ.1.toMove Tab) 0 = 0 ∧
      ∀ μ ∈ (qTemplateOf nb sc atomQ ocOf e).1.map (qInstantiateL codeLetter (tabOfProgramAt tabP j) z cs),
        MoveHomog par ((MoveCode.decode μ).1.toMove Tab, (MoveCode.decode μ).2) := by
  rw [← qTemplateOf_liftIn (D := D) nb sc atomQ ocOf e]
  exact qLayerEntries_valid shiftRefL (fun a : AtomsOf e => atomQ a.1)
    (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter sc L par Tab (fun a b x => shiftRefL_shiftRefL a b x)
    (fun k x => instantiateRefL_shiftRefL _ z k x) cs _ Dt.hR Dt.hH (PExpr.liftAtoms e)

end LabelData

end SymPlGH.Paper.Section17
