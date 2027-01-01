module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitLabels

/-!
# Labelled nodes of the walk across walks and expansions

Lemma 12.9 (the supports are read in the independent readings of `v`), Lemma 15.23
(the labelling of a tuple), read in the labelled frame of Lemma 13.27.

Whether a node of the walk is labelled depends only on its expression, its offset, its right lift and its codes, not on
the selection algebras of the walk (`RowVisit.labelled_congr`). A node labelled over an expansion is labelled over every
smaller expansion in which it expands, when the coordinates of its word nodes and the turns of the oracle at it are kept
(`RowVisit.Labelled.of_expansion`): its expansion is the same in both.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

section Transfer

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {q d : ℕ} {CL : RecordCodeLegs R laws q}
  {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {op : Fin q → Fin q → Fin q → Fin q} {ws : WordProgram} {N : ℕ} {D : (Fin N → Fin q) → Prop}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}

/-- **A node is labelled at every walk with the same expression, offset, right lift and codes.** -/
theorem RowVisit.labelled_congr {X : CompressedExpansion S} {wp : CExpr S → List ℕ} {Asel : SelAlg R}
    {O : (Fin N → Fin q) → ℕ → Asel.Sel} {AL AL' : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv}
    (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)
    (v' : RowVisit S H (Fin N → Fin q) (fun z => (AL' z).Sel) d) (hρ : v.ρ = v'.ρ) (hn : v.node = v'.node)
    (hy : v.y = v'.y) (ho : v.off = v'.off)
    (h : v.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D) :
    v'.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL' D := by
  unfold RowVisit.Labelled at h ⊢
  rw [← hρ, ← hn, ← hy, ← ho]
  exact h

/-- **A node labelled over an expansion is labelled over a smaller expansion in which it expands**, when the
coordinates of its word nodes and the turns of the oracle at it are those of the larger expansion and oracle. -/
theorem RowVisit.Labelled.of_expansion {X X' : CompressedExpansion S} {wp wp' : CExpr S → List ℕ}
    {Asel Asel' : SelAlg R} {O : (Fin N → Fin q) → ℕ → Asel.Sel} {O' : (Fin N → Fin q) → ℕ → Asel'.Sel}
    {AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv}
    {v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d}
    (hX : ∀ r, CExpr.expandVars X ws v.node = some r → CExpr.expandVars X' ws v.node = some r)
    (hex : ∃ E ps, CExpr.expandVars X ws v.node = some (E, ps))
    (hwc : wordCoords ws X' wp' v.node = wordCoords ws X wp v.node)
    (hto : ∀ z, D z → oracleTurns hr Asel' (O' z) v.node v.off = oracleTurns hr Asel (O z) v.node v.off)
    (h : v.Labelled T mat A act CL code hr hrL op X' ws wp' Asel' O' AL D) :
    v.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D := by
  unfold RowVisit.Labelled NodeLabelled at h ⊢
  obtain ⟨E', ps', hE', ℓ, hl, hP⟩ := h
  obtain ⟨E, ps, hE⟩ := hex
  have e : some (E', ps') = some (E, ps) := hE'.symm.trans (hX _ hE)
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨E', ps', hE, ℓ, fun z hz => ⟨(hl z hz).1, (hl z hz).2.1, ?_⟩, hP⟩
  rw [← hwc, ← hto z hz]
  exact (hl z hz).2.2

end Transfer

end SymPlGH.Evaluation.Odd.Record
