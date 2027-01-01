module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapU
public import SymPlGH.Evaluation.Odd.Record.RevFoldX
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-!
# The capped fold of the tree of the fold of a tree state

Lemma 15.24 and Theorem 15.20.

The fold over the reversed preorder entries of a tree of the fold is run with the cap `C (s + 1)^e` computed from the
encoded size `s` of its input (`EvenProg.boundedFold`). The entries are as many as the nodes of the tree
(`JVTreeX.length_preEntries`), so the size of the input is at least the number of nodes, and the states of the fold,
bounded through the cap of `exists_cap_jvU` (`stateAfterXr_size_le`), fit the cap `(2K + 2) (s + 1)^(K + 1)`
(`foldCap_le`): the capped fold returns the value of the root (`exists_boundedFold_jvU`).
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

namespace JoinProg

/-- **The preorder entries of a tree are as many as its nodes.** -/
theorem JVTreeX.length_preEntries {K E : Type} (x₀ : NodeVal K × E) :
    ∀ t : JVTreeX K E, (t.preEntries x₀).length = t.size
  | .leaf _ _ => rfl
  | .node _ _ _ _ l r => by
    simp only [JVTreeX.preEntries, JVTreeX.size, List.length_cons, List.length_append,
      JVTreeX.length_preEntries x₀ l, JVTreeX.length_preEntries x₀ r]

end JoinProg

/-- **The cap of the fold dominates the bound of its states**: `2 (N (K (N + 1)^K + 1) + 1) ≤ (2K + 2)(S + 1)^(K + 1)`
for `N ≤ S`. -/
theorem foldCap_le (K N S : ℕ) (h : N ≤ S) :
    2 * (N * (K * (N + 1) ^ K + 1) + 1) ≤ (2 * K + 2) * (S + 1) ^ (K + 1) := by
  have hQ : 1 ≤ (S + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos S)
  have h1 : (N + 1) ^ K ≤ (S + 1) ^ K := Nat.pow_le_pow_left (by omega) K
  have h2 : N * (K * (N + 1) ^ K) ≤ S * (K * (S + 1) ^ K) := Nat.mul_le_mul h (Nat.mul_le_mul_left _ h1)
  have h3 : S ≤ S * (S + 1) ^ K := Nat.le_mul_of_pos_right _ hQ
  rw [pow_succ]
  nlinarith

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Fold

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ₀ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- **The capped fold of the tree of the fold of a tree state returns the value of its root**
(Section 15): there is `K`, fixed by the class type and the bound of the class codes and not by the class map,
such that every cap `Cf (s + 1)^ef` of the size `s` of the input with `2K + 2 ≤ Cf` and `K + 1 ≤ ef` holds the fold
of every tree whose word of pieces is live at its member. -/
theorem exists_boundedFold_jvU (hcp : Fam.ClassParity) (snake : R.Snake) (hlt : Fam.LiveTransports) (hb :
    R.StandardBends) {dspin : ℕ}
    (hd : ∀ a, V.spin a ≤ dspin)
    (hstep : Fam.Stepwise) (hM : ∀ i, (V.memberOf Fam i).ActMul) (hA : ∀ i, (V.memberOf Fam i).ActAdj)
    (hJ : ∀ (i : Fam.ι) (A : List (Fin V.pieces)) (C : Type) [DecidableEq C] (cls : Fin A.length → C)
      (D : (V.memberOf Fam i).NMor [] A),
      D.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).classAverageOp A cls) →
        ocomp laws (pieceProj laws V.reader (Fam.F i).comp A) (act laws V.pass A D.1) = act laws V.pass A D.1)
    (hM0 : 0 < M) (C : Type) [Fintype C] [DecidableEq C] {dmax cg : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax) :
    ∃ K : ℕ, ∀ Cf ef : ℕ, 2 * K + 2 ≤ Cf → K + 1 ≤ ef →
      ∀ (gc : ℕ → ℕ) (G : ℕ → C) (code : C → ℕ), Function.Injective code →
      ∀ (letterOf : C → Option (Fin V.pieces)), gc = code ∘ G → (∀ k, gc k ≤ cg) →
      ∀ (i : Fam.ι) (d : ℕ) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) (ps : List (Fin V.pieces)),
      ts.length = T.leaves → ps.length = countSome ts →
      (∀ q (hq : q < ps.length), letterOf (G q) = some ps[q]) → (Fam.F i).LiveWord ps →
      d ≤ (R.dimMax dmax + 1) ^ R.lenMax →
      (EvenProg.boundedFold (stackXBits (recPres L) (V.keyExt M)) (entryXBits (recPres L) (V.keyExt M))
          (joinStepXr (recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)) [] Cf ef).run
        ([], ((V.jvU Fam eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ (V.keyExt M))).reverse) =
        [(V.jvU Fam eι Γ₀ gc i 0 d T ts ps).eval (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)] := by
  obtain ⟨K, hK⟩ := exists_cap_jvU (hcp := hcp) Fam eι Γ₀ snake hlt hb hd hstep hM hA hJ hM0 C (cg := cg) hdmax
  refine ⟨K, fun Cf ef hCf hef gc G code hcode letterOf hgcd hgcb i d T ts ps hl hps hlet hlive hdk => ?_⟩
  rw [EvenProg.boundedFold_run]
  · have h := stateAfterXr_pre (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)
      (V.jvU Fam eι Γ₀ gc i 0 d T ts ps) []
    simp only [stateAfter] at h
    exact h
  · intro consumed remaining h
    have hB := hK gc G code hcode letterOf hgcd hgcb i d T ts ps hl hps hlet hlive hdk
    have hst := stateAfterXr_size_le (P := recPres L) R.conj (Fintype.card R.Reg) (V.keyExt M)
      (V.jvU Fam eι Γ₀ gc i 0 d T ts ps) _ hB consumed ⟨remaining, h.symm⟩
    have hS : (V.jvU Fam eι Γ₀ gc i 0 d T ts ps).size ≤
        (prodBitEncoding (stackXBits (recPres L) (V.keyExt M))
          (listBitEncoding (entryXBits (recPres L) (V.keyExt M)))).size
            ([], ((V.jvU Fam eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ (V.keyExt M))).reverse) := by
      have h2 := length_le_listBitEncodingSize (entryXBits (recPres L) (V.keyExt M))
        ((V.jvU Fam eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ (V.keyExt M))).reverse
      have h3 : ((V.jvU Fam eι Γ₀ gc i 0 d T ts ps).preEntries (valX₀ (V.keyExt M))).reverse.length =
          (V.jvU Fam eι Γ₀ gc i 0 d T ts ps).size := by
        rw [List.length_reverse]
        exact JVTreeX.length_preEntries _ _
      rw [prodBitEncoding_size]
      dsimp only
      omega
    exact hst.trans ((foldCap_le K _ _ hS).trans (Nat.mul_le_mul hCf (Nat.pow_le_pow_right (Nat.succ_pos _) hef)))

end Fold

end VerificationData

end SymPlGH.Evaluation.Odd.Record
