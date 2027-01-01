module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripReads
public import SymPlGH.Evaluation.Odd.Record.DescLabelsComap

/-!
# The labels of the readings of the word subdivisions at the turns

Lemma 14.36 (the readings of the far and the dual letters of a word
subdivision), with the quotient lemma of Lemma 12.4.

The letters of the word of a word subdivision are read at its turn slots, so a reading of a far or a dual letter reads
a turn of the oracle: the place `p` of a reading in a list of turns computed from the codes (`tupP`). Its label is the
code `enc` of the turn at that place, or of its absence (`stripTurnLab`), read by a query program (`stripTurnQ`). With
these labels the descriptors of the cores followed by the readings of the word subdivisions (`withStrips`), read at the
codes of the tuples (`DescLabels.comap`), give every reading of a word subdivision the code of the turn at its place in
the list computed from the codes of the tuple (`withStrips_comap_labR_strip`). Every reading of the word subdivisions
of the visited cores has a place (`coreStripDescs_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section StripTurns

variable {Context : Type} {bits : BitEncoding Context} {d r : ℕ}
  (tupP : Program (Context × List (Fin d)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (finBitEncoding d))) (enc : Option (Fin d) → Fin r)

variable {arity₀ : Context → ℕ} {Ξ Θ : Type} {eΞ : BitEncoding Ξ} {eΘ : BitEncoding Θ}
  (Lb : DescLabels bits d r arity₀ (readDescBits eΞ) eΘ)
  (sP : Program Context (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) {q : ℕ} (arity : Context → ℕ)
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

end StripTurns

section Places

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : SymPlGH.Record.Direct.CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : SymPlGH.Record.Direct.CExpr S → Bool) {Ξ : Type} (kindAt : ℕ → ℕ)
  (ξS : Ξ) (ks : ℕ → List ℕ) (yoff : ℕ → ℕ) (farAt dualAt : ℕ → ℕ → ℕ)

/-- **Every reading of the word subdivisions of the visited cores has a place**: it reads one variable. -/
theorem coreStripDescs_some (cores : List (ℕ × SymPlGH.Record.Direct.CExpr S × ℕ × H))
    {dsc : ℕ × ℕ × (Ξ × Option ℕ)}
    (h : dsc ∈ cores.flatMap (coreStripDescs inProgram outP carries islC kindAt ξS ks yoff farAt dualAt)) :
    ∃ p, dsc.2.2.2 = some p := by
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp h
  unfold coreStripDescs at hy
  obtain ⟨ts, -, hts⟩ := List.mem_flatMap.mp hy
  split_ifs at hts
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hts
    simp only [stripPair, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
  · simp at hts

end Places

end SymPlGH.Evaluation.Odd.Record
