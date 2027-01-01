module

public import SymPlGH.Problem.ReplayTraceFinal

/-!
# Source-only size bound for public GH replay queries

Every live adaptive round corresponds to one request in the charged
source transcript. That request's raw bit length is at most the charged
time. After the transcript ends, the next-round program returns `none`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.OracleTM2
open SymPlGH

private theorem singletonQuery_bit_size
    (query : PlaneGraphInput) :
    (optionBitEncoding
      (listBitEncoding publicInputBits.toFinEncoding)).size
        (some [query]) =
      2 * (publicInputBits.encode query).length + 5 := by
  rw [optionBitEncoding_size_some,
    listBitEncoding_size]
  simp only [listEncodingTokenCount]
  rw [SymPlGH.BitEncoding.size]
  change 2 * ((publicInputBits.encode query).length +
    1 + 1) + 1 = _
  omega

end SymPlGH.GHStatement
