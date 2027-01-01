module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapUAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreeFold

/-!
# The capped fold of the tree of the fold of a tree state at the members of a family

Lemma 15.24 and Theorem 15.20.

The fold over the reversed preorder entries of the tree of the fold at the members of a family is run with the cap
`Cf (s + 1)^ef` computed from the encoded size `s` of its input (`EvenProg.boundedFold`). The entries are as many as
the nodes of the tree (`JVTreeX.length_preEntries`), so the size of the input is at least the number of nodes, and the
states of the fold, bounded through the cap of `PhaseWire.exists_cap_jvU`, fit the cap `(2K + 2) (s + 1)^(K + 1)`
(`foldCap_le`): the capped fold returns the value of the root (`PhaseWire.exists_boundedFold_jvU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open RecordDatum JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ}
  (eι : F.ι ≃ Fin M) (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- **The capped fold of the tree of the fold of a tree state returns the value of its root**
(Section 15): there is `K`, fixed by the class type and the bound of the class codes and not by the class map, such
that every cap `Cf (s + 1)^ef` of the size `s` of the input with `2K + 2 ≤ Cf` and `K + 1 ≤ ef` holds the fold of
every tree whose word of pieces is read at its member and along which the transport from its member is defined. -/
theorem exists_boundedFold_jvU (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hAL : ∀ i, (F.F i).ActionLaws) (hlive : F.LivePropagates) {dspin : ℕ} (hd : ∀ a, V.spin a ≤ dspin)
    (Cl : Type) [Fintype Cl] [DecidableEq Cl] {dmax cg : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ Cf ef : ℕ, 2 * K + 2 ≤ Cf → K + 1 ≤ ef →
      ∀ (gc : ℕ → ℕ) (G : ℕ → Cl) (code : Cl → ℕ), Function.Injective code →
      ∀ (letterOf : Cl → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : F.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      ts.length = T.leaves → ps.length = countSome ts →
      (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (F.trm i ps).isSome → (F.F i).LiveWord ps →
      d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
      (EvenProg.boundedFold (stackXBits (recPres L) A.keyExtAt) (entryXBits (recPres L) A.keyExtAt)
          (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt) [] Cf ef).run
        ([], ((Wa.jvU F eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ A.keyExtAt)).reverse) =
        [(Wa.jvU F eι Γ₀ gc i 0 d T ts ps).eval (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt] := by
  obtain ⟨K, hK⟩ := exists_cap_jvU Wa F eι Γ₀ hA hF hW hC hAL hlive hd Cl (cg := cg) hdmax
  refine ⟨K, fun Cf ef hCf hef gc G code hcode letterOf hgcd hgcb i d T ts ps hl hps hlet hsome hlw hdk => ?_⟩
  rw [EvenProg.boundedFold_run]
  · have h := stateAfterXr_pre (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt
      (Wa.jvU F eι Γ₀ gc i 0 d T ts ps) []
    simp only [stateAfter] at h
    exact h
  · intro consumed remaining h
    have hB := hK gc G code hcode letterOf hgcd hgcb i d T ts ps hl hps hlet hsome hlw hdk
    have hst := stateAfterXr_size_le (P := recPres L) R.conj (Fintype.card R.Reg) A.keyExtAt
      (Wa.jvU F eι Γ₀ gc i 0 d T ts ps) _ hB consumed ⟨remaining, h.symm⟩
    have hS : (Wa.jvU F eι Γ₀ gc i 0 d T ts ps).size ≤
        (prodBitEncoding (stackXBits (recPres L) A.keyExtAt)
          (listBitEncoding (entryXBits (recPres L) A.keyExtAt))).size
            ([], ((Wa.jvU F eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ A.keyExtAt)).reverse) := by
      have h2 := length_le_listBitEncodingSize (entryXBits (recPres L) A.keyExtAt)
        ((Wa.jvU F eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ A.keyExtAt)).reverse
      have h3 : ((Wa.jvU F eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ A.keyExtAt)).reverse.length =
          (Wa.jvU F eι Γ₀ gc i 0 d T ts ps).size := by
        rw [List.length_reverse]
        exact JVTreeX.length_preEntries _ _
      rw [prodBitEncoding_size]
      dsimp only
      omega
    exact hst.trans ((foldCap_le K _ _ hS).trans (Nat.mul_le_mul hCf (Nat.pow_le_pow_right (Nat.succ_pos _) hef)))

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
