module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualArityReduction
public import SymPlGH.Algorithm.Pfaffian.FinFour

/-!
# The four-port matchgate determinant test

A normalized even four-port table is a matchgate table exactly when
its top entry is the Pfaffian of its six pair entries. In the
clockwise matrix convention of Cai–Fu this compares the two block
determinants.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.GHStatement (binaryWordOfSupport)

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem pfaffianSet_finFour_univ (M : Matrix (Fin 4) (Fin 4) K) :
    pfaffianSet M Finset.univ = pfaffian M := by
  have size : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  let ports := (Finset.univ : Finset (Fin 4)).orderEmbOfFin size
  have order₁ : (ports 0).val < (ports 1).val := ports.strictMono (by decide)
  have order₂ : (ports 1).val < (ports 2).val := ports.strictMono (by decide)
  have order₃ : (ports 2).val < (ports 3).val := ports.strictMono (by decide)
  have bound := (ports 3).isLt
  have exactPort (i : Fin 4) : ports i = i := by
    apply Fin.ext
    fin_cases i
    · change (ports 0).val = 0
      omega
    · change (ports 1).val = 1
      omega
    · change (ports 2).val = 2
      omega
    · change (ports 3).val = 3
      omega
  rw [pfaffianSet_eq_orderEmbOfFin M Finset.univ size (by decide)]
  change pfaffian (fun i j => M (ports i) (ports j)) = pfaffian M
  simp only [exactPort]

/-- The normalized even four-port matchgate criterion on the finite
sets of original physical ports. -/
theorem caiFuMatchgateIdentities_four_iff
    (table : Finset (Fin 4) → K)
    (even : CaiFuCoefficientEvenParity table)
    (vacuum : table ∅ = 1) :
    CaiFuMatchgateIdentities table ↔
      table Finset.univ =
        table {0,1} * table {2,3} - table {0,2} * table {1,3} + table {0,3} * table {1,2} := by
  let M := caiFuMatchgateVacuumSkew table
  have skew := caiFuMatchgateVacuumSkew_skew table
  have entry (i j : Fin 4) (order : i < j) : M i j = table {i,j} := by
    simp [M, caiFuMatchgateVacuumSkew, order, vacuum]
  have top : pfaffianSet M Finset.univ =
      table {0,1} * table {2,3} - table {0,2} * table {1,3} + table {0,3} * table {1,2} := by
    rw [pfaffianSet_finFour_univ, pfaffian_fin_four M skew]
    rw [entry 0 1 (by decide), entry 2 3 (by decide), entry 0 2 (by decide),
      entry 1 3 (by decide), entry 0 3 (by decide), entry 1 2 (by decide)]
  constructor
  · intro identities
    have normalized := caiFuMatchgateIdentities_eq_vacuumPfaffian table identities (vacuum ▸ one_ne_zero)
    have highest := congrFun normalized Finset.univ
    rw [vacuum, one_mul] at highest
    exact highest.trans top
  · intro highest
    have shape : ∀ support : Finset (Fin 4),
        support = ∅ ∨ Odd support.card ∨
          (∃ i j : Fin 4, i < j ∧ support = {i,j}) ∨ support = Finset.univ := by
      decide
    have exactTable : table = pfaffianSet M := by
      funext support
      rcases shape support with rfl | odd | ⟨i, j, order, rfl⟩ | rfl
      · rw [vacuum, pfaffianSet_empty]
      · rw [even support odd, pfaffianSet_zero_of_odd M _ odd]
      · rw [pfaffianSet_pair M skew i j order, entry i j order]
      · exact highest.trans top.symm
    rw [exactTable]
    exact caiFuMatchgateIdentities_pfaffianSet M skew

/-- At unit vacuum, the actual four-port obstruction is exactly
inequality of the outer and inner determinants in the cyclic order. -/
theorem caiFuActualEvenFour_matchgate_iff_determinants
    {palette : Palette K 2}
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1) :
    CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source) ↔
      source.sourceValue ![1,1,1,1] -
          source.sourceValue ![0,0,1,1] * source.sourceValue ![1,1,0,0] =
        source.sourceValue ![0,1,1,0] * source.sourceValue ![1,0,0,1] -
          source.sourceValue ![0,1,0,1] * source.sourceValue ![1,0,1,0] := by
  let t := caiFuActualMatchgateCoefficients source
  have readZ : binaryWordOfSupport (∅ : Finset (Fin 4)) = ![0,0,0,0] := by decide
  have readT : binaryWordOfSupport (Finset.univ : Finset (Fin 4)) = ![1,1,1,1] := by decide
  have read01 : binaryWordOfSupport ({0,1} : Finset (Fin 4)) = ![1,1,0,0] := by decide
  have read02 : binaryWordOfSupport ({0,2} : Finset (Fin 4)) = ![1,0,1,0] := by decide
  have read03 : binaryWordOfSupport ({0,3} : Finset (Fin 4)) = ![1,0,0,1] := by decide
  have read12 : binaryWordOfSupport ({1,2} : Finset (Fin 4)) = ![0,1,1,0] := by decide
  have read13 : binaryWordOfSupport ({1,3} : Finset (Fin 4)) = ![0,1,0,1] := by decide
  have read23 : binaryWordOfSupport ({2,3} : Finset (Fin 4)) = ![0,0,1,1] := by decide
  have tZ : t ∅ = 1 := by
    change source.sourceValue (binaryWordOfSupport ∅) = 1
    rw [readZ, vacuum]
  change CaiFuMatchgateIdentities t ↔ _
  rw [caiFuMatchgateIdentities_four_iff t even tZ]
  dsimp only [t, caiFuActualMatchgateCoefficients]
  rw [readT, read01, read02, read03, read12, read13, read23]
  constructor <;> intro equation <;> linear_combination equation

end SymPlGH.Bridge
