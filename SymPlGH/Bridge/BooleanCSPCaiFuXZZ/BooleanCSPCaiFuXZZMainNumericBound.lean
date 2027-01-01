module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZMainNumericIncidence
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-! A source-paid size envelope for every intermediate XZZ main graph. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private abbrev N := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N N
private abbrev Row := SymPlGH.listBitEncoding NN

private theorem natSize_le_succ (value : ℕ) :
    N.size value ≤ value + 1 := by
  rw [SymPlGH.natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  calc
    value < 2 ^ value := Nat.lt_two_pow_self
    _ < 2 ^ (value + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)

/-- The exact semantic graph after `n` copies has quadratic encoded
size. The bound is deliberately coarse and physically unary. -/
theorem xzzFig3MainNumericCode_size_le (n : ℕ) :
    xzzCapNumericGraphEncoding.size (xzzFig3MainNumericCode n) ≤
      2048 * (n + 1) * (n + 1) := by
  let graph := xzzFig3MainNumericCode n
  have hvalid : graph.Valid := xzzFig3MainNumericCode_valid n
  have hpair : ∀ pair ∈ graph.edges,
      NN.size pair ≤ 3 * graph.vertices + 4 := by
    intro pair hmem
    obtain ⟨ha, hb⟩ := hvalid pair hmem
    have hsizea := natSize_le_succ pair.1
    have hsizeb := natSize_le_succ pair.2
    simp only [NN, SymPlGH.prodBitEncoding_size]
    omega
  have hlist := SymPlGH.listBitEncoding_size_le NN
    graph.edges (3 * graph.vertices + 4) hpair
  have hvertices : graph.vertices = 14 + 12 * n := rfl
  have hedges : graph.edges.length = 19 + 18 * n := by
    simp [graph, xzzFig3MainNumericCode]
  have hvertexSize :=
    SymPlGH.unaryNatBitEncoding_size graph.vertices
  have hlist' : Row.size graph.edges ≤
      2 * ((19 + 18 * n) * (3 * (14 + 12 * n) + 5) + 1) := by
    simpa only [hvertices, hedges, Row] using hlist
  change (SymPlGH.prodBitEncoding
    SymPlGH.unaryNatBitEncoding Row).size
      (graph.vertices, graph.edges) ≤ _
  rw [SymPlGH.prodBitEncoding_size]
  rw [hvertexSize]
  rw [hvertices]
  nlinarith

end SymPlGH.Bridge
