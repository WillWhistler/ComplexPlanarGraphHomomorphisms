module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagramsActual
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingMul
public import SymPlGH.Evaluation.Odd.Record.PathAdj

/-!
# The costate of a normalized projection state is actual

Theorem 15.20 (the normalized projection states at an atom, one on each stored ray),
Lemma 15.24 (the endomorphism algebra of a word is a `*`-algebra, its product the word product),
Lemma 17.24 (the actual diagrams and their adjoints), Lemma 15.17 (the faithful reading at an
atom).

A normalized projection state `x` at an atom is self-adjoint in the algebra of its word. In a lawful reading at the
atom its operator is an idempotent of unit trace and unit norm, so self-adjoint (`conjTranspose_eq_of_idem`); the
operator of the adjoint state `x♯ = L_x^† u` is the adjoint of the operator (`AtomReading.op_stateAdj`), so `x♯` and `x`
have the same operator and are equal, the reading being faithful on the states at the atom. Taking adjoints, the
costate is the trace pairing with the state, `x^† = u^† L_x`: the adjoint of the unit word after the left
multiplication by `x` (`oadj_eq_costate_of_normProj`). The unit word, the word product and the identity are structural
diagrams and `x` is an actual neutral diagram, so the costate is one (`oadj_mem_actDiag_of_normProj`). Hence the cut
states of a table of stored blocks and their adjoints are actual neutral diagrams at every atom: the state and its
costate at the member of the block, zero at the other atoms (`StoredTable.ocut_state_mem_actDiag`,
`StoredTable.oadj_ocut_state_mem_actDiag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

section Costate

variable {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

/-- **The costate of a normalized projection state is the trace pairing with it** (Section 15):
`x^† = u_U^† L_x`, the adjoint of the unit word after the left multiplication by the state. In a lawful reading at the
atom the operator of `x` is an idempotent of unit trace and unit norm, hence self-adjoint, so the adjoint state
`x♯ = L_x^† u_U` has the operator of `x` (`AtomReading.op_stateAdj`) and equals `x` by faithfulness; its adjoint is
`u_U^† L_x`. -/
theorem oadj_eq_costate_of_normProj (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e} (hρ : ρ.Laws)
    {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))} (hx : W.NormProj CL X Ch e M x) :
    oadj laws x = ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) (W.stateLeft (M.map Ch.ty) x) := by
  have hxN := hx.neutralAt
  have hPP : ρ.op M x * ρ.op M x = ρ.op M x := by
    rw [← ρ.op_stateMul hW hρ M hxN hxN]
    exact congrArg (ρ.op M) hx.2.1
  have hsa : (ρ.op M x)ᴴ = ρ.op M x :=
    conjTranspose_eq_of_idem hPP (trace_op hW hρ hxN hx.2.2.1) (trace_conjTranspose_op_mul hW hρ hxN hx.2.2.2)
  have hsharp : W.stateAdj (M.map Ch.ty) x = x :=
    AtomReading.op_injective hρ M (neutralAt_stateAdj hW M hxN) hxN
      ((AtomReading.op_stateAdj hW hρ M hxN).trans hsa)
  have hL := neutralAt_stateLeft hW M hxN
  calc oadj laws x = oadj laws (W.stateAdj (M.map Ch.ty) x) := by rw [hsharp]
    _ = ocomp laws (oadj laws (W.unitWord (M.map Ch.ty)))
          (oadj laws (oadj laws (W.stateLeft (M.map Ch.ty) x))) := oadj_ocomp laws _ _
    _ = ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) (W.stateLeft (M.map Ch.ty) x) := by
        rw [oadj_oadj laws _ hL.1.1.1]

/-- **The costate of a normalized projection state is an actual neutral diagram** (Lemma 13.28 and Theorem 15.20): it
is the trace pairing `u_U^† L_x` (`oadj_eq_costate_of_normProj`); at the atom the left multiplication is the word
product diagram after the state beside the identity diagram (`stateLeft_at`) and the cut unit word is the unit
diagram, so the costate is a composite of structural diagrams with the actual state, hence actual
(`Diag.phys_mem_actDiag`,
`otensor_mem_actDiag`, `ocomp_mem_actDiag`). -/
theorem oadj_mem_actDiag_of_normProj {p' : ℕ} {base' : Fin p' → Fin R.letters} {rd' : R.PieceReaders base'}
    {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch') (hW : W.Laws) {e : W.Atom}
    {ρ : W.AtomReading Ch.ty sp par e} (hρ : ρ.Laws) {M : List (Fin p)} {x : R.OMap [] (W.wword (M.map Ch.ty))}
    (hx : W.NormProj CL X Ch e M x) : oadj laws x ∈ W.actDiag CL X e.1 (M.map Ch.ty) [] := by
  have hxN := hx.neutralAt
  have hst : ∀ {U V : List (Fin p)} (d : Diag (readingGens Ch.ty sp par) U V),
      d.phys e.1 ∈ W.actDiag CL X e.1 (U.map Ch.ty) (V.map Ch.ty) ∧
        oadj laws (d.phys e.1) ∈ W.actDiag CL X e.1 (V.map Ch.ty) (U.map Ch.ty) :=
    fun d => Diag.phys_mem_actDiag hA hW readingGens_laws e (fun k => k.elim) d
  have hL : W.stateLeft (M.map Ch.ty) x ∈ W.actDiag CL X e.1 (M.map Ch.ty) (M.map Ch.ty) := by
    rw [stateLeft_at (sp := sp) (par := par) hW M hxN]
    exact ocomp_mem_actDiag hW (actDiag_of_heq (List.nil_append _) (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
      (otensor_mem_actDiag hW hx.1 (hst (Diag.id (G := readingGens Ch.ty sp par) M)).1))
      (hst (Diag.wordMul (G := readingGens Ch.ty sp par) M)).1
  have hub := W.obimod_unitWord hW (M.map Ch.ty)
  have hua : R.OBimod laws (oadj laws (W.unitWord (M.map Ch.ty))) := obimod_oadj laws hub
  have hu : (Diag.unitWord (G := readingGens Ch.ty sp par) M).phys e.1 = ocut R e.1 (W.unitWord (M.map Ch.ty)) := by
    rw [phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 (Diag.unitWord M)]
    exact congrArg (ocut R e.1) (eq_of_heq (heq_phys_unitWord (G := readingGens Ch.ty sp par) M))
  have hun : oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty))) ∈ W.actDiag CL X e.1 (M.map Ch.ty) [] :=
    (congrArg (fun t => oadj laws t ∈ W.actDiag CL X e.1 (M.map Ch.ty) []) hu).mp
      (hst (Diag.unitWord (G := readingGens Ch.ty sp par) M)).2
  have hcut : ocomp laws (oadj laws (W.unitWord (M.map Ch.ty))) (W.stateLeft (M.map Ch.ty) x) =
      ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map Ch.ty)))) (W.stateLeft (M.map Ch.ty) x) := by
    rw [oadj_ocut laws e.2.1.1 _ hub.2.1, e.2.2.1, ← ocut_ocomp,
      ← ocomp_ocut_right laws e.2.1.1 _ _ hua.1 hua.2.1, ocut_of_mem_actDiag hL]
  rw [oadj_eq_costate_of_normProj hW hρ hx, hcut]
  exact ocomp_mem_actDiag hW hL hun

end Costate

/-! ### The stored states and their costates -/

section Stored

variable {sp : Fin p → ℕ} {par : W.Atom → Fin p → ℕ → ZMod 2} {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty sp (par e) e}
  {bound : ℕ} {F : W.Atom → Prop}

/-- **The cut state of a stored block is an actual neutral diagram at every atom** (Section 15): the state itself at
the member of the block, zero at the other atoms (`StoredTable.ocut_state_of_ne`). -/
theorem StoredTable.ocut_state_mem_actDiag (T : W.StoredTable CL X Ch sp par ρ bound F) (e : W.Atom)
    (b : Fin T.count) :
    ocut R e.1 (T.state b) ∈ W.actDiag CL X e.1 [] ((T.sites b).map Ch.ty) := by
  by_cases h : T.member b = e
  · subst h
    rw [T.ocut_state_self b]
    exact (T.state_normProj b).1
  · rw [T.ocut_state_of_ne h]
    exact zero_mem_actDiag _ _ _

/-- **The adjoint of the cut state of a stored block is an actual neutral diagram at every atom** (Lemma 13.28 and
Theorem 15.20): the costate of a normalized projection state at the member of the block
(`oadj_mem_actDiag_of_normProj`), zero at the other atoms. -/
theorem StoredTable.oadj_ocut_state_mem_actDiag {p' : ℕ} {base' : Fin p' → Fin R.letters}
    {rd' : R.PieceReaders base'} {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch') (hW : W.Laws)
    (hρ : ∀ e, F e → (ρ e).Laws) (T : W.StoredTable CL X Ch sp par ρ bound F) (e : W.Atom) (b : Fin T.count) :
    oadj laws (ocut R e.1 (T.state b)) ∈ W.actDiag CL X e.1 ((T.sites b).map Ch.ty) [] := by
  by_cases h : T.member b = e
  · subst h
    rw [T.ocut_state_self b]
    exact oadj_mem_actDiag_of_normProj hA hW (hρ _ (T.member_mem b)) (T.state_normProj b)
  · rw [T.ocut_state_of_ne h, oadj_zero]
    exact zero_mem_actDiag _ _ _

end Stored

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
