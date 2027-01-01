module

public import SymPlGH.Evaluation.Odd.Record.WindowPrefixTransport
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRead

/-!
# The prefix reading at the reached atom

Theorem 15.20 and Lemmas 15.23 and 15.24 (the density after the caps of a prefix is the density of the partial overlap
on the remaining positions; the window witness at the atom reached at the gap of the cap), Lemma 15.17 (the transport
through the pieces preserves the structure maps).

A reading `op` at the atom `k` with the laws of a prefix reading, read after the inverse transport along a path from
`e` reaching `k`, is a prefix reading at `e` (`prefixReading_transportPathInv`): the prefix invariant at `e` read
through it is the reading at `k` of the inverse transport of the prefix state, the density of the partial overlap of
the transported blocks (`omega_transportPathInv_of_capPrefixInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd} {h : R.Reg → L.K}

/-- **A prefix reading at the end atom read after the inverse transport is a prefix reading at the start**
(Lemma 15.17): along a path from `e` reaching `k`, `y ↦ op(τ⁻¹ y)` reads the middle trace as the graded middle partial
trace and every neutral state as an even operator. -/
theorem prefixReading_transportPathInv (hL : WindowLawsFused W V Ch h) {Lw' : List (Fin V.pieces)} {e k : W.Atom}
    (hek : W.trm rd e Lw' = some k)
    {op : ∀ U : List (Fin V.pieces), R.OMap [] (W.wword (U.map Ch.ty)) →
      Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hop : PrefixReading Ch k op) :
    PrefixReading Ch e (fun U y => op U (W.transportPathInv Ch Lw' (U := []) y)) where
  op_midTrace Lw M Rw y x hy hx := by
    show op (Lw ++ Rw) (W.transportPathInv Ch Lw' (U := []) (W.midTraceP Ch.ty Lw M Rw y x)) = _
    rw [transportPathInv_midTraceP hL hek Lw M Rw hy hx]
    exact hop.op_midTrace Lw M Rw (neutralAt_transportPathInv_fused hL hek hy)
      (neutralAt_transportPathInv_fused hL hek hx)
  op_even U x hx r c hrc := hop.op_even U (neutralAt_transportPathInv_fused hL hek hx) r c hrc

/-- **The prefix invariant read through the inverse transport is the reading at the end atom** (Lemma 15.23): when
the invariant holds at `e` for the reading `y ↦ (ρ_k).op(τ⁻¹ y)`, the prefix density is a positive multiple of the
action at `e` of a neutral state `x` whose inverse transport reads at `k` as the density of the partial overlap on the
remaining positions. -/
theorem omega_transportPathInv_of_capPrefixInv {Lw' : List (Fin V.pieces)} {e k : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin V.parity k) {U₀ : List (Fin V.pieces)}
    {ψ : Overlap.Assignment (S := V.pieceAlphabet) U₀ → ℂ} {U : List (Fin V.pieces)}
    {D : R.OMap (U.map V.base) (U.map V.base)} {bl : List (Fin V.blockCount × List ℕ)} {orig : List ℕ}
    (hinv : CapPrefixInv Ch e (fun U y => ρ.op U (W.transportPathInv Ch Lw' (U := []) y)) U₀ ψ U D bl orig) :
    CapNest U₀.length (bl.map Prod.snd) orig ∧ orig.map (fun q => U₀[q]?) = U.map some ∧
      ∃ (x : R.OMap [] (W.wword (U.map Ch.ty))) (c : L.K), W.NeutralAt e (U := []) x ∧
        (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c = r) ∧ ocut R e.1 D = c • ocut R e.1 (W.act Ch U x) ∧
        ρ.omega [] U (cplx (W.transportPathInv Ch Lw' (U := []) x)) =
          VerShared.opCoords U
            (Matrix.vecMulVec (V.blockVec U₀ ψ bl orig U) (Star.star (V.blockVec U₀ ψ bl orig U))) := by
  obtain ⟨hnest, horig, x, c, hx, hc, hD, hread⟩ := hinv
  exact ⟨hnest, horig, x, c, hx, hc, hD, omega_transportPathInv_of_op ρ hread⟩

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
