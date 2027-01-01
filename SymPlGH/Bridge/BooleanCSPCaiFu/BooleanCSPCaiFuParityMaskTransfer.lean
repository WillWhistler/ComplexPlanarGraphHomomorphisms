module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryPairFlip

/-!
# Parity-row equation for source-paid bit flips

When selected right-incidence bits are complemented, the attached
left `EQᶜ` row changes parity by the number of selected incidences.
Appending that many forced-one ports restores its original even
parity test. This is the local numerical equation needed by a
whole-instance source printer; no planar placement is asserted here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core.CaiFu

/-- Complement exactly the selected ordered incidence bits. -/
def caiFuMaskedFlip {n : ℕ}
    (selected : Fin n → Bool) (bits : Fin n → Fin 2) :
    Fin n → Fin 2 :=
  fun i => if selected i then caiFuPairFlipBit (bits i) else bits i

/-- Number of forced-one parity ports required by the mask. -/
def caiFuMaskWeight {n : ℕ} (selected : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if selected i then 1 else 0

/-- Every selected Boolean complement contributes one to the
Hamming parity, with arbitrary repeated values in the input word. -/
theorem caiFuMaskedFlip_weight_mod_two {n : ℕ}
    (selected : Fin n → Bool) (bits : Fin n → Fin 2) :
    booleanHammingWeight (caiFuMaskedFlip selected bits) % 2 =
      (booleanHammingWeight bits + caiFuMaskWeight selected) % 2 := by
  have hpoint (i : Fin n) :
      ((caiFuMaskedFlip selected bits i).val) % 2 =
        ((bits i).val + if selected i then 1 else 0) % 2 := by
    generalize hb : bits i = b
    fin_cases b <;> cases hs : selected i <;>
      simp [caiFuMaskedFlip, caiFuPairFlipBit, hs, hb]
  unfold booleanHammingWeight caiFuMaskWeight
  calc
    (∑ i : Fin n, (caiFuMaskedFlip selected bits i).val) % 2 =
        (∑ i : Fin n, (caiFuMaskedFlip selected bits i).val % 2) % 2 := by
          rw [Finset.sum_nat_mod]
    _ = (∑ i : Fin n,
          ((bits i).val + if selected i then 1 else 0) % 2) % 2 := by
          simp_rw [hpoint]
    _ = (∑ i : Fin n,
          ((bits i).val + if selected i then 1 else 0)) % 2 := by
          conv_rhs => rw [Finset.sum_nat_mod]
    _ = ((∑ i : Fin n, (bits i).val) +
          ∑ i : Fin n, if selected i then 1 else 0) % 2 := by
          rw [Finset.sum_add_distrib]

end SymPlGH.Bridge
