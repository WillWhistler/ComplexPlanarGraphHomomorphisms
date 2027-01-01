module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbeUntwist

/-!
# Cai–Fu Lemma 7.7: connected cube-root D/E normal form

In the connected branch of Lemma 7.7, each physical port has one D
and one E contraction. If their E/D weight ratio is the common
number rho, the eight table entries are forced to a symmetric
exceptional tensor form. The paper's displayed entries give
one-port factors [x,1], [y,1], [z,1] for the stated symmetric
coordinates [-rho,rho,-1,1].
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical

variable {K : Type} [Field K]

/-- The symmetric ternary [-rho,rho,-1,1] indexed by Hamming
weight. -/
def caiFuThreeProbeConnectedExceptional
    (rho : K) (bits : Fin 3 → Fin 2) : K :=
  if booleanHammingWeight bits = 0 then -rho
  else if booleanHammingWeight bits = 1 then rho
  else if booleanHammingWeight bits = 2 then -1
  else 1

/-- Tensor multiples of the connected-branch exceptional table. -/
def caiFuThreeProbeConnectedNormalForm
    (scalar rho x y z : K)
    (bits : Fin 3 → Fin 2) : K :=
  scalar *
    (if bits 0 = 0 then x else 1) *
    (if bits 1 = 0 then y else 1) *
    (if bits 2 = 0 then z else 1) *
    caiFuThreeProbeConnectedExceptional rho bits

/-- Seven source equations determine the exact connected-branch
ordered table, including all signs and the f111 scalar. -/
theorem caiFuThreeProbeConnectedNormalForm_of_entries
    (table : (Fin 3 → Fin 2) → K)
    (rho x y z : K)
    (h000 : table ![0, 0, 0] =
      -x * table ![1, 0, 0])
    (h011 : table ![0, 1, 1] =
      -x * table ![1, 1, 1])
    (h101 : table ![1, 0, 1] =
      -y * table ![1, 1, 1])
    (h110 : table ![1, 1, 0] =
      -z * table ![1, 1, 1])
    (h001 : table ![0, 0, 1] =
      -(rho * x) * table ![1, 0, 1])
    (h010 : table ![0, 1, 0] =
      -(rho * x) * table ![1, 1, 0])
    (h100 : table ![1, 0, 0] =
      -(rho * y) * table ![1, 1, 0]) :
    table = caiFuThreeProbeConnectedNormalForm
      (table ![1, 1, 1]) rho x y z := by
  funext bits
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  generalize hb2 : bits 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [caiFuThreeProbeConnectedNormalForm,
      caiFuThreeProbeConnectedExceptional,
      booleanHammingWeight, Fin.sum_univ_three] <;>
    simp only [h000, h001, h010, h011,
      h100, h101, h110] <;>
    ring

/-- All six physical D/E conditions with one common E/D ratio. -/
def CaiFuTernaryCubeDEPattern
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (rho x y z : P.K) : Prop :=
  CaiFuTernaryFirstD P table x ∧
    CaiFuTernaryFirstE P table (rho * x) ∧
    CaiFuTernaryMiddleD P table y ∧
    CaiFuTernaryMiddleE P table (rho * y) ∧
    CaiFuTernaryLastD P table z ∧
    CaiFuTernaryLastE P table (rho * z)

/-- The connected D/E pattern forces the exact eight-entry normal
form without a nonzero-table assumption. -/
theorem caiFuThreeProbeConnectedNormalForm_of_DEPattern
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (rho x y z : P.K)
    (hpattern : CaiFuTernaryCubeDEPattern P table rho x y z) :
    table = caiFuThreeProbeConnectedNormalForm
      (table ![1, 1, 1]) rho x y z := by
  rcases hpattern with
    ⟨hfirstD, hfirstE, hmiddleD, hmiddleE,
      hlastD, _hlastE⟩
  apply caiFuThreeProbeConnectedNormalForm_of_entries
  · have h := hfirstD.1
    change table ![0, 0, 0] +
      x * table ![1, 0, 0] = 0 at h
    linear_combination h
  · have h := hfirstD.2
    change table ![0, 1, 1] +
      x * table ![1, 1, 1] = 0 at h
    linear_combination h
  · have h := hmiddleD.2
    change table ![1, 0, 1] +
      y * table ![1, 1, 1] = 0 at h
    linear_combination h
  · have h := hlastD.2
    change table ![1, 1, 0] +
      z * table ![1, 1, 1] = 0 at h
    linear_combination h
  · have h := hfirstE.1
    change table ![0, 0, 1] +
      rho * x * table ![1, 0, 1] = 0 at h
    linear_combination h
  · have h := hfirstE.2
    change table ![0, 1, 0] +
      rho * x * table ![1, 1, 0] = 0 at h
    linear_combination h
  · have h := hmiddleE.2
    change table ![1, 0, 0] +
      rho * y * table ![1, 1, 0] = 0 at h
    linear_combination h

end SymPlGH.Bridge
