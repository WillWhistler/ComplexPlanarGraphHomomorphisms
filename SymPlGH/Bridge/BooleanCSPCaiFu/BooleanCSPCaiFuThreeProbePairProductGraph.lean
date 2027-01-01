module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbePortBranches

/-!
# Pair-product graph in Cai–Fu Lemma 7.7

The eight ordered ternary entries form four antipodal products
`A,B,C,D`. Each first/middle/last D or E condition equates one
edge of the three perfect matchings of `K₄`. This file checks all
six physical edge identities and the finite graph fact that one
complete matching plus one edge of either other matching connects
all four products.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

def pairA (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : P.K :=
  table ![0, 0, 0] * table ![1, 1, 1]

def pairB (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : P.K :=
  table ![0, 0, 1] * table ![1, 1, 0]

def pairC (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : P.K :=
  table ![0, 1, 0] * table ![1, 0, 1]

def BooleanCSPCaiFuThreeProbePairProductGraph.pairD (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : P.K :=
  table ![0, 1, 1] * table ![1, 0, 0]
open BooleanCSPCaiFuThreeProbePairProductGraph

/-- The first `D` probe condition makes the antipodal products `A` and `D` equal. -/
theorem caiFuThreeProbe_firstD_pairAD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hD : CaiFuTernaryFirstD P table weight) :
    pairA P table = pairD P table := by
  have h0 := hD.1
  have h1 := hD.2
  change table ![0, 0, 0] +
    weight * table ![1, 0, 0] = 0 at h0
  change table ![0, 1, 1] +
    weight * table ![1, 1, 1] = 0 at h1
  dsimp [pairA, pairD]
  linear_combination h0 * table ![1, 1, 1] -
    h1 * table ![1, 0, 0]

/-- The first `E` probe condition makes the antipodal products `B` and `C` equal. -/
theorem caiFuThreeProbe_firstE_pairBC
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hE : CaiFuTernaryFirstE P table weight) :
    pairB P table = pairC P table := by
  have h0 := hE.1
  have h1 := hE.2
  change table ![0, 0, 1] +
    weight * table ![1, 0, 1] = 0 at h0
  change table ![0, 1, 0] +
    weight * table ![1, 1, 0] = 0 at h1
  dsimp [pairB, pairC]
  linear_combination h0 * table ![1, 1, 0] -
    h1 * table ![1, 0, 1]

/-- The middle-port D condition equates the antipodal products `A` and `C`. -/
theorem caiFuThreeProbe_middleD_pairAC
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hD : CaiFuTernaryMiddleD P table weight) :
    pairA P table = pairC P table := by
  have h0 := hD.1
  have h1 := hD.2
  change table ![0, 0, 0] +
    weight * table ![0, 1, 0] = 0 at h0
  change table ![1, 0, 1] +
    weight * table ![1, 1, 1] = 0 at h1
  dsimp [pairA, pairC]
  linear_combination h0 * table ![1, 1, 1] -
    h1 * table ![0, 1, 0]

/-- The middle-port E condition equates the antipodal products `B` and `D`. -/
theorem caiFuThreeProbe_middleE_pairBD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hE : CaiFuTernaryMiddleE P table weight) :
    pairB P table = pairD P table := by
  have h0 := hE.1
  have h1 := hE.2
  change table ![0, 0, 1] +
    weight * table ![0, 1, 1] = 0 at h0
  change table ![1, 0, 0] +
    weight * table ![1, 1, 0] = 0 at h1
  dsimp [pairB, pairD]
  linear_combination h0 * table ![1, 1, 0] -
    h1 * table ![0, 1, 1]

/-- The last `D` probe condition makes the antipodal products `A` and `B` equal. -/
theorem caiFuThreeProbe_lastD_pairAB
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hD : CaiFuTernaryLastD P table weight) :
    pairA P table = pairB P table := by
  have h0 := hD.1
  have h1 := hD.2
  change table ![0, 0, 0] +
    weight * table ![0, 0, 1] = 0 at h0
  change table ![1, 1, 0] +
    weight * table ![1, 1, 1] = 0 at h1
  dsimp [pairA, pairB]
  linear_combination h0 * table ![1, 1, 1] -
    h1 * table ![0, 0, 1]

/-- The last `E` probe condition makes the antipodal products `C` and `D` equal. -/
theorem caiFuThreeProbe_lastE_pairCD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hE : CaiFuTernaryLastE P table weight) :
    pairC P table = pairD P table := by
  have h0 := hE.1
  have h1 := hE.2
  change table ![0, 1, 0] +
    weight * table ![0, 1, 1] = 0 at h0
  change table ![1, 0, 0] +
    weight * table ![1, 0, 1] = 0 at h1
  dsimp [pairC, pairD]
  linear_combination h0 * table ![1, 0, 1] -
    h1 * table ![0, 1, 1]

/-- If each port contributes an edge and one port contributes both
edges, the product graph spans all four antipodal pairs. -/
theorem caiFuThreeProbe_pairGraph_fourEdges
    {K : Type} (A B C D : K)
    (hfirst : A = D ∨ B = C)
    (hmiddle : A = C ∨ B = D)
    (hlast : A = B ∨ C = D)
    (hboth :
      (A = D ∧ B = C) ∨
        (A = C ∧ B = D) ∨
        (A = B ∧ C = D)) :
    A = B ∧ A = C ∧ A = D := by
  rcases hfirst with hf | hf <;>
    rcases hmiddle with hm | hm <;>
    rcases hlast with hl | hl <;>
    rcases hboth with ⟨hd, he⟩ |
      ⟨hd, he⟩ | ⟨hd, he⟩ <;>
    aesop

/-- The abstract four-edge graph fact applied to actual D/E
contractions at the three ordered physical ports. -/
theorem caiFuThreeProbe_allPairProducts_of_DE
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hfirst :
      (∃ w : P.K, CaiFuTernaryFirstD P table w) ∨
        (∃ w : P.K, CaiFuTernaryFirstE P table w))
    (hmiddle :
      (∃ w : P.K, CaiFuTernaryMiddleD P table w) ∨
        (∃ w : P.K, CaiFuTernaryMiddleE P table w))
    (hlast :
      (∃ w : P.K, CaiFuTernaryLastD P table w) ∨
        (∃ w : P.K, CaiFuTernaryLastE P table w))
    (hboth :
      ((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
        (∃ w : P.K, CaiFuTernaryFirstE P table w)) ∨
      ((∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
        (∃ w : P.K, CaiFuTernaryMiddleE P table w)) ∨
      ((∃ w : P.K, CaiFuTernaryLastD P table w) ∧
        (∃ w : P.K, CaiFuTernaryLastE P table w))) :
    pairA P table = pairB P table ∧
      pairA P table = pairC P table ∧
      pairA P table = pairD P table := by
  have hf : pairA P table = pairD P table ∨
      pairB P table = pairC P table := by
    rcases hfirst with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl (caiFuThreeProbe_firstD_pairAD P table w hw)
    · exact Or.inr (caiFuThreeProbe_firstE_pairBC P table w hw)
  have hm : pairA P table = pairC P table ∨
      pairB P table = pairD P table := by
    rcases hmiddle with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl (caiFuThreeProbe_middleD_pairAC P table w hw)
    · exact Or.inr (caiFuThreeProbe_middleE_pairBD P table w hw)
  have hl : pairA P table = pairB P table ∨
      pairC P table = pairD P table := by
    rcases hlast with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl (caiFuThreeProbe_lastD_pairAB P table w hw)
    · exact Or.inr (caiFuThreeProbe_lastE_pairCD P table w hw)
  have hb :
      (pairA P table = pairD P table ∧
        pairB P table = pairC P table) ∨
      (pairA P table = pairC P table ∧
        pairB P table = pairD P table) ∨
      (pairA P table = pairB P table ∧
        pairC P table = pairD P table) := by
    rcases hboth with ⟨⟨wd, hd⟩, ⟨we, he⟩⟩ |
      ⟨⟨wd, hd⟩, ⟨we, he⟩⟩ |
      ⟨⟨wd, hd⟩, ⟨we, he⟩⟩
    · exact Or.inl ⟨
        caiFuThreeProbe_firstD_pairAD P table wd hd,
        caiFuThreeProbe_firstE_pairBC P table we he⟩
    · exact Or.inr (Or.inl ⟨
        caiFuThreeProbe_middleD_pairAC P table wd hd,
        caiFuThreeProbe_middleE_pairBD P table we he⟩)
    · exact Or.inr (Or.inr ⟨
        caiFuThreeProbe_lastD_pairAB P table wd hd,
        caiFuThreeProbe_lastE_pairCD P table we he⟩)
  exact caiFuThreeProbe_pairGraph_fourEdges
    (pairA P table) (pairB P table)
    (pairC P table) (pairD P table)
    hf hm hl hb

/-- Connectedness of the antipodal product graph kills the linear
coefficient of the first-port determinant pencil. -/
theorem caiFuThreeProbe_firstDetLinear_zero_of_pairs
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hall : pairA P table = pairB P table ∧
      pairA P table = pairC P table ∧
      pairA P table = pairD P table) :
    caiFuTernaryFirstDetCoeff1 table = 0 := by
  have hraw : pairA P table + pairD P table -
      pairB P table - pairC P table = 0 := by
    linear_combination hall.1 + hall.2.1 - hall.2.2
  calc
    caiFuTernaryFirstDetCoeff1 table =
        pairA P table + pairD P table -
          pairB P table - pairC P table := by
      simp [pairA, pairB, pairC, pairD,
        caiFuTernaryFirstDetCoeff1]
      ring
    _ = 0 := hraw

/-- Equal antipodal pair products survive swapping the first and
middle ordered ports. -/
theorem caiFuThreeProbe_allPairs_swap01
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hall : pairA P table = pairB P table ∧
      pairA P table = pairC P table ∧
      pairA P table = pairD P table) :
    pairA P (caiFuTernaryPermute caiFuTernarySwap01 table) =
        pairB P (caiFuTernaryPermute caiFuTernarySwap01 table) ∧
      pairA P (caiFuTernaryPermute caiFuTernarySwap01 table) =
        pairC P (caiFuTernaryPermute caiFuTernarySwap01 table) ∧
      pairA P (caiFuTernaryPermute caiFuTernarySwap01 table) =
        pairD P (caiFuTernaryPermute caiFuTernarySwap01 table) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pairA, pairB,
      caiFuTernarySwap01_table] using hall.1
  · simpa [pairA, pairC, pairD,
      caiFuTernarySwap01_table, mul_comm] using hall.2.2
  · simpa [pairA, pairC, pairD,
      caiFuTernarySwap01_table, mul_comm] using hall.2.1

/-- Equal antipodal pair products survive the cyclic permutation
that puts the last physical port first. -/
theorem caiFuThreeProbe_allPairs_lastFirst
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hall : pairA P table = pairB P table ∧
      pairA P table = pairC P table ∧
      pairA P table = pairD P table) :
    pairA P (caiFuTernaryPermute caiFuTernaryLastFirst table) =
        pairB P (caiFuTernaryPermute caiFuTernaryLastFirst table) ∧
      pairA P (caiFuTernaryPermute caiFuTernaryLastFirst table) =
        pairC P (caiFuTernaryPermute caiFuTernaryLastFirst table) ∧
      pairA P (caiFuTernaryPermute caiFuTernaryLastFirst table) =
        pairD P (caiFuTernaryPermute caiFuTernaryLastFirst table) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pairA, pairB, pairC,
      caiFuTernaryLastFirst_table] using hall.2.1
  · simpa [pairA, pairC, pairD,
      caiFuTernaryLastFirst_table, mul_comm] using hall.2.2
  · simpa [pairA, pairB, pairD,
      caiFuTernaryLastFirst_table, mul_comm] using hall.1

end SymPlGH.Bridge
