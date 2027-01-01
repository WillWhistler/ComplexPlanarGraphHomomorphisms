module

public import SymPlGH.Evaluation.Odd.Record.OkSegIdxBound

/-!
# The ok fibres of the further definitions lie in the definitions

Lemma 12.9 (the fibres of the directions passing the test of the read table at the transports).

When the part at the index `3` of the further definitions is the segment of the ok fibres (`okSegProgram`), the fibre of a
value at a column and a slot of a token of tag `2` after the start of that part lies inside the definitions
(`okSeg_fold_lt`): the segment follows its start inside the definitions (`restBaseProgram_add_length_le`) and has its
number of fibres (`length_okSegP`), so `okSegIdx_lt_of_tag` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {I H A' : Type} {eI : BitEncoding I} (eH : BitEncoding H) {r nP : ℕ} (enc : Fin (nP + 1) → Fin r)
  {eA' : BitEncoding A'} (toksP : Program I (List A') eI (listBitEncoding eA'))
  (tagP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB) (nb dS : ℕ)
  (jBP ℓP : Program (I × (ℕ × (ℕ × ℕ))) ℕ (keyInBits eI) NB)
  (frP : Program (I × ℕ) (ℕ × ℕ × H × H) (prodBitEncoding eI NB) (tokFrameBits eH))
  (okvProgram : Program (I × ((ℕ × ℕ × H × H) × (ℕ × ℕ × ℕ))) Bool (okvInBits eH eI) BB)

/-- **The ok fibre of a value at a token of tag `2` lies in the definitions** when the part at the index `3` of the
further definitions is the segment of the ok fibres, read after the start of that part. -/
theorem okSeg_fold_lt (b : Program I ℕ eI NB) (ps : List (Program I (FoldDefs r) eI (foldDefsBits r)))
    (h3 : 3 < ps.length) (pre : I → FoldDefs r) (hb : ∀ i, b.run i = (pre i).length)
    (hp3 : ps[3] = okSegProgram eH enc toksP tagP nb dS jBP ℓP frP okvProgram) (i : I) {t : ℕ}
    (ht : t < (toksP.run i).length) (htag : tagP.run (i, t) = 2) {col a c : ℕ} (hc : col < nb) (ha : a < dS)
    (hcP : c < nP) :
    (restBaseProgram b ps 3).run i + (trIdxProgram toksP tagP).run (i, t) * (nb * dS * nP) + ((col * dS + a) * nP + c) <
      (pre i ++ (restListProgram ps).run i).length := by
  have hL := restBaseProgram_add_length_le b ps h3 pre hb i
  rw [hp3, length_okSegP] at hL
  exact okSegIdx_lt_of_tag toksP tagP nb dS nP i _ _ hL ht htag hc ha hcP

end SymPlGH.Evaluation.Odd.Record
