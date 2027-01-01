module

public import SymPlGH.Even.Direct.Route.RouteOracleFitTD

/-!
# The output words of the strips of the island cores past their oracle runs

See Lemma 14.37.

The output word of a strip entry is the far word of its strip word, the leg port fixed by the gates, and the reversed
dual word. The oracle value of the strip is a pair of runs carrying the far word and the reversed dual word, so the
output port word exceeds the two runs only by the leg port, at most the bound of the ports (`stripPort_le_runs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **The output port word of a strip entry exceeds the runs of its oracle value by at most the bound of the ports**
(Lemma 14.37): when the oracle value is a pair of runs `x`, `z` whose selected word has the letters of a word
`wd W` of the length of the strip word `W`, mapped by two letter maps, the second reversed (`hs`, the form of the
strip oracle values), the output port word is at most the two runs and the bound `K`: the output word is the far word
of `W`, the leg port fixed by the gates and the reversed dual word of `W`. -/
theorem stripPort_le_runs {l : ℕ} {us vs : Word} {e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (hl : D.stripL l = true) (he : table l us vs = some e') (PT : DecoProgram) (DT : DecoReading (TD.datum f conj))
    (σo : DecoSel (TD.datum f conj) (TD.datum f conj).Perms)
    (wd : List (Fin (C.datum f conj).letters) → List (Fin (TD.datum f conj).letters))
    (hwd : ∀ W, (wd W).length = W.length) (fa du : Fin (TD.datum f conj).letters → Fin (TD.datum f conj).letters)
    (hs : ∀ W, D.stripOf l us vs = some W → ∃ x z, σo = .cat x z ∧
      SelWord.letters (DecoSel.den PT DT (.cat x z)) = (wd W).map fa ++ ((wd W).map du).reverse ∧
      DecoSel.len PT x = W.length) :
    ∃ x z, σo = .cat x z ∧ vs.length ≤ DecoSel.len PT x + DecoSel.len PT z + D.K := by
  obtain ⟨W, -, hW, hleg, hv, -⟩ := D.strip l us vs e' hl he
  obtain ⟨x, z, hσ, hlet, hx⟩ := hs W hW
  refine ⟨x, z, hσ, ?_⟩
  have h1 : W.length + (us.length + W.length) = vs.length := by
    have h := congrArg List.length hv
    rw [D.innerPort_leg hleg W] at h
    simp only [List.length_append, List.length_reverse] at h
    erw [_root_.List.length_map, _root_.List.length_map, _root_.List.length_map, _root_.List.length_map] at h
    exact h
  have h2 := congrArg List.length hlet
  simp only [SelWord.letters, List.length_map, List.length_append, List.length_reverse, hwd] at h2
  have h3 : DecoSel.len PT (.cat x z) = (DecoSel.den PT DT (.cat x z)).length := DecoSel.len_eq PT DT _
  have h4 : DecoSel.len PT (.cat x z) = DecoSel.len PT x + DecoSel.len PT z := rfl
  have h5 : us.length ≤ D.K := by
    have h := D.K_leg _ hleg
    erw [_root_.List.length_map] at h
    exact h
  omega

end RouteIslandC

end Island

end SymPlGH.Record.Direct
