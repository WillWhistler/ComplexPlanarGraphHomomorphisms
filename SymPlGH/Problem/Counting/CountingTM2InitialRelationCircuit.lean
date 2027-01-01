module

public import SymPlGH.Problem.Counting.CountingTM2InitialRowFormula

/-!
# One circuit for the complete initial TM2 row equation

The circuit's public inputs are the witness bits followed by the
initial row code. For each row coordinate it compares the witness
dependent expected bit with the supplied row bit. The conjunction of
all comparisons is a real sequential Boolean circuit, linear in row
width and exact on legal supported configurations.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2InitialRelationCircuit

open scoped Classical
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2FiniteControlCircuit
open SymPlGH.Problem.TM2TransitionRelationCircuit
open SymPlGH.Problem.TM2InitialRowFormula

/-- One expected-initial-bit comparison. -/
noncomputable def initialRelationBit
    (tm : Turing.FinTM2)
    (alphabet : SymPlGH.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (bit : BitIndex tm width) :
    BooleanExpression (witnessLength + rowBits tm width) :=
  equal
    ((initialBitFormula tm alphabet source witnessLength
      width bit).reindex
        (Fin.castAdd (rowBits tm width)))
    (.input (Fin.natAdd witnessLength (wire tm width bit)))

/-- The initial relation bit tests the initial row against the witness. -/
theorem initialRelationBit_eval
    (tm : Turing.FinTM2)
    (alphabet : SymPlGH.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (bit : BitIndex tm width)
    (witness : Fin witnessLength → Bool)
    (row : Fin (rowBits tm width) → Bool) :
    (initialRelationBit tm alphabet source witnessLength
      width bit).eval (Fin.append witness row) =
      decide
        ((initialBitFormula tm alphabet source witnessLength
          width bit).eval witness =
          row (wire tm width bit)) := by
  rw [initialRelationBit, equal_eval, reindex_eval]
  have hleft :
      Fin.append witness row ∘
        Fin.castAdd (rowBits tm width) = witness := by
    funext index
    exact Fin.append_left witness row index
  rw [hleft]
  change decide
    ((initialBitFormula tm alphabet source witnessLength
      width bit).eval witness =
      Fin.append witness row
        (Fin.natAdd witnessLength (wire tm width bit))) = _
  rw [Fin.append_right]

/-- All initial row coordinates are tested together. -/
noncomputable def initialRelationFormula
    (tm : Turing.FinTM2)
    (alphabet : SymPlGH.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ) :
    BooleanExpression (witnessLength + rowBits tm width) :=
  bigAnd ((bitList tm width).map
    (initialRelationBit tm alphabet source
      witnessLength width))

/-- The initial relation formula holds exactly at the initial configuration. -/
theorem initialRelationFormula_eval_true_iff
    (tm : Turing.FinTM2)
    (alphabet : SymPlGH.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (row : Fin (rowBits tm width) → Bool) :
    (initialRelationFormula tm alphabet source
      witnessLength width).eval
        (Fin.append witness row) = true ↔
      ∀ bit : BitIndex tm width,
        (initialBitFormula tm alphabet source witnessLength
          width bit).eval witness =
          row (wire tm width bit) := by
  rw [initialRelationFormula, bigAnd_eval_true_iff]
  constructor
  · intro hall bit
    have hterm := hall
      (initialRelationBit tm alphabet source
        witnessLength width bit)
      (List.mem_map.mpr
        ⟨bit, mem_bitList tm width bit, rfl⟩)
    rw [initialRelationBit_eval] at hterm
    exact of_decide_eq_true hterm
  · intro hall term hterm
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hterm
    rw [initialRelationBit_eval]
    exact decide_eq_true (hall bit)

/-- On the initial configuration of the paired source and witness, the initial relation formula
    evaluates to true. -/
theorem initialRelationFormula_correct
    (tm : Turing.FinTM2)
    (alphabet : SymPlGH.Statement.Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength width : ℕ)
    (witness : Fin witnessLength → Bool)
    (cfg : BoundedCfg tm width)
    (hcfg : cfg.val = Turing.initList tm
      ((SymPlGH.Statement.encodeBitPair
        (source, List.ofFn witness)).map alphabet)) :
    (initialRelationFormula tm alphabet source
      witnessLength width).eval
        (Fin.append witness (bitVector tm width cfg)) = true := by
  apply (initialRelationFormula_eval_true_iff tm alphabet
    source witnessLength width witness
    (bitVector tm width cfg)).2
  intro bit
  rw [bitVector_wire]
  exact initialBitFormula_eval tm alphabet source
    witnessLength width witness cfg hcfg bit

end SymPlGH.Problem.TM2InitialRelationCircuit
