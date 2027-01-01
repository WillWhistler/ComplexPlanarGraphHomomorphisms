module

public import SymPlGH.Even.Direct.Route.RouteOkSegP
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs

/-!
# The ok fibres of a table token lie in the definitions

Lemma 12.9 (the fibres of the directions passing the test of the read table at the transports).

At a token of tag `2` among the tokens, the fibre of a value at a column and a slot comes after the base `b₀` at the
position of the token among the tokens of tag `2` (`okSegIdxTok`), and it lies in the definitions when the segment
follows the base inside them (`okSegIdx_lt_of_tag`). The index is stated with the block of the token first, as the
fold reads it. A part of the further definitions lies after its start inside the definitions
(`restBaseProgram_add_length_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

section Bound

variable {E : Type} {eE : BitEncoding E} {A' : Type} {eA' : BitEncoding A'}
  (toksP : Program E (List A') eE (listBitEncoding eA')) (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

/-- **The ok fibre of a value at a token of tag `2` lies in the definitions** when the segment of the ok fibres follows
the base `b₀` inside them: the token is a transport token, so its fibre is the fibre of `okSegIdxTok`. -/
theorem okSegIdx_lt_of_tag (nb dS nP : ℕ) (e : E) (b₀ L : ℕ)
    (hL : b₀ + ((trToksProgram toksP tagP).run e).length * (nb * dS) * nP ≤ L) {t : ℕ} (ht : t < (toksP.run e).length)
    (htag : tagP.run (e, t) = 2) {col a b : ℕ} (hc : col < nb) (ha : a < dS) (hb : b < nP) :
    b₀ + (trIdxProgram toksP tagP).run (e, t) * (nb * dS * nP) + ((col * dS + a) * nP + b) < L := by
  have hm : t ∈ (trToksProgram toksP tagP).run e := by
    rw [trToksProgram_run]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ht, by simp [htag]⟩
  have hpos : 0 < L := by
    have : 0 < ((trToksProgram toksP tagP).run e).length := List.length_pos_of_mem hm
    have : 0 < nb * dS * nP := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have := Nat.mul_le_mul_right (nb * dS * nP) (Nat.one_le_iff_ne_zero.mpr (by omega) :
      1 ≤ ((trToksProgram toksP tagP).run e).length)
    rw [Nat.mul_assoc] at hL
    omega
  have h := okSegIdxTok_lt (nP := nP) toksP tagP nb dS e b₀ L hL hpos t hc ha hb
  unfold okSegIdxTok at h
  simp only [hm, ↓reduceIte] at h
  have e₁ : ((trIdxProgram toksP tagP).run (e, t) * (nb * dS) + (col * dS + a)) * nP + b =
      (trIdxProgram toksP tagP).run (e, t) * (nb * dS * nP) + ((col * dS + a) * nP + b) := by ring
  omega

end Bound

section Rest

variable {I : Type} {eI : BitEncoding I} {r : ℕ}

/-- **A part of the further definitions lies inside the definitions after its start** (`restBaseProgram`), when the
further definitions follow definitions whose number is the base. -/
theorem restBaseProgram_add_length_le (b : Program I ℕ eI NB)
    (ps : List (Program I (SymPlGH.Evaluation.Summation.FoldDefs r) eI (SymPlGH.Evaluation.Summation.foldDefsBits r)))
    {k : ℕ} (hk : k < ps.length) (pre : I → SymPlGH.Evaluation.Summation.FoldDefs r)
    (hb : ∀ i, b.run i = (pre i).length) (i : I) :
    (restBaseProgram b ps k).run i + (ps[k].run i).length ≤ (pre i ++ (restListProgram ps).run i).length := by
  rw [restBaseProgram_run, restListProgram_run, hb, List.length_append]
  have split : ps = ps.take k ++ ps[k] :: ps.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k ps]
    rw [List.drop_eq_getElem_cons hk]
  have e : ((ps.map fun p => p.run i).flatten).length = ((ps.take k).map fun p => p.run i).flatten.length +
      (ps[k].run i).length + ((ps.drop (k + 1)).map fun p => p.run i).flatten.length := by
    conv_lhs => rw [split]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.length_append]
    omega
  omega

end Rest

end SymPlGH.Evaluation.Odd.Record
