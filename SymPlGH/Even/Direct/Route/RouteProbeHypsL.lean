module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripSelL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemoL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHypsL
public import SymPlGH.Even.Direct.LiftSelTyped

/-!
# The hypotheses of the probe evaluator at the lifts with the keyed and decorated handles

Lemma 14.37, read in the labelled frame of Sections 13 and 14.

The walk reads the island cores with the keyed handles of the local maps and of the leaves at the lifts (`localHKL`,
`leafHKL`) and the decorated strip handle at the lifts (`stripSHDL`), which reads a strip from the node of the decorated
program of its oracle value. The hypotheses of the probe evaluator at the lifts for the handles of the tables
(`probeHypsL_islands_of_represents`) give those for these handles (`ProbeHypsL.toRouteDeco`): the leaves have bounded
word coordinates (`ProbeHypsL.toKeyedHandles`), and the oracle values at the strips are nodes of the decorated program
followed by their genuine duals (`ProbeHypsL.toDeco`). The output selected word of a strip carries at its ends the far
and dual selections of that node (`stripSel_of_oracleL`), the untyped letters read off the typed letters and the start
lift of a node read off its address (`refLift`), since a typed reference moves at a lift by its member
(`den_moveTyped`, `moveSel_untype_node`). With `exists_islandTablesL_probeHypsL` the tables of the island evaluation
at the lifts satisfy these hypotheses at every instance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr portWordAt castTarget WordProgram Word DecoProgram
  DecoLetter Letter untypeSel refLift moveTyped den_moveTyped)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Route

variable {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters R R₀.letters H)
  (readers : Fin R₀.letters → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (un : Fin R.letters → Fin R₀.letters) (hun : ∀ x, R.readerCount x = readers (un x))
  (act : H → R.Perms → R.Perms) (PD : DecoProgram) (D : DecoReading R)

/-- **The untyped selected letter of a typed selected letter**: its untyped letter, at the same slot. -/
def untypeLetter (x : Σ a : Fin R.letters, Fin (R.readerCount a)) : Σ b : Fin R₀.letters, Fin (readers b) :=
  ⟨un x.1, finCongr (hun x.1) x.2⟩

/-- **A label moves the untyped far selections of a node at a lift by its member** (Section 13): the member is
multiplied by the label carried to the start lift of the node. -/
theorem moveSel_untype_node (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : R.Perms) (b : Bool), SelWord.letters (DecoSel.den PD D (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PD D (.ref a m b))).map un) (refLift T un PD D a b))
    (h : R.Perms) (l : H) (j : ℕ) (b : Bool) (g : R.Perms) :
    T.moveSel readers hreaders h l ((decoWordAt PD j b).map fun t => untypeLetter readers un hun (D.selOf g t)) =
      (decoWordAt PD j b).map fun t =>
        untypeLetter readers un hun (D.selOf (act ((refLift T un PD D j b)⁻¹ * l) h * g) t) := by
  have e := den_moveTyped T readers hreaders un hun act PD D hS hcons h (.ref j g b) l trivial
  have e1 : untypeSel readers un hun (DecoSel.den PD D (.ref j g b)) =
      (decoWordAt PD j b).map fun t => untypeLetter readers un hun (D.selOf g t) := by
    rw [DecoSel.den_ref]
    simp only [untypeSel, List.map_map]
    rfl
  have e2 : untypeSel readers un hun (DecoSel.den PD D (moveTyped T readers hreaders un hun act PD D h l
      (.ref j g b))) = (decoWordAt PD j b).map fun t =>
        untypeLetter readers un hun (D.selOf (act ((refLift T un PD D j b)⁻¹ * l) h * g) t) := by
    change untypeSel readers un hun (DecoSel.den PD D (.ref j (act ((refLift T un PD D j b)⁻¹ * l) h * g) b)) = _
    rw [DecoSel.den_ref]
    simp only [untypeSel, List.map_map]
    rfl
  rw [← e1, ← e2, e]


variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {ML : MultLines M hsize}

end Route

end SymPlGH.Evaluation.Odd.Record
