module

public import SymPlGH.Evaluation.Odd.Record.ElemExpState

/-!
# The coordinates of the projected exponent product

See Section 15.

On the comb over the word `b_1^{k_1} ⋯ b_t^{k_t}` of an exponent list, read as the prefix of a letter function, the
corner projection of the exponent product has the coordinates `copiesCoords` over the flagged members of the word:
they are computed from the record of the comb and the expansions of the generator states in the letter elements
(`expState_coords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : VerificationData R laws}

variable {C : Type} {letterOf : C → Fin W.pieces}

/-- **The coordinates of the projected exponent product** (Section 15): on the comb over the word of an
exponent list, read as the prefix of length `N` of a letter function `a`, whose record satisfies the relations of its
levels, when the copies of the exponent list are the generators on the words `bs i :: ws i` with states `GN i`
expanded with the coefficients `β i` in the letter elements, the chain starts at the cut unit of the empty word, and
the projected tensor absorbs the corners, the corner projection of the exponent product has the coordinates
`copiesCoords` over the flagged members of the word. -/
theorem expState_coords (a : ℕ → Fin W.pieces) (Dc : ∀ k, W.St laws (pfx a k))
    (xs : (b : Fin W.pieces) → ℕ → W.St laws [b]) (Λ : W.AbsorbLaw a Dc xs) (d : ℕ) (hd : 0 < d)
    (hist : List (CChain.Entry L.K)) (gs : List (W.ColouredGen C letterOf)) (ks : List ℕ)
    (bs : ℕ → Fin W.pieces) (ws : ℕ → List (Fin W.pieces)) (GN : (i : ℕ) → W.NMor [] (bs i :: ws i))
    (β : ℕ → List L.K)
    (hbw : ∀ i (hi : i < (copyList gs ks).length), ((copyList gs ks)[i]).word = bs i :: ws i)
    (hG : ∀ i (hi : i < (copyList gs ks).length), HEq (GN i).1 ((copyList gs ks)[i]).state.1)
    (hexp : ∀ i, (GN i).1 = ((CChain.idxs d ((ws i).length + 1)).map fun h =>
      (β i).getD (CChain.codeOf d h) 0 • W.rten1 xs (bs i) (ws i) h).sum)
    (hβ : ∀ i, (β i).length = d ^ ((ws i).length + 1))
    (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) 0 i + t) = (bs i :: ws i)[t])
    (hW : expWord gs ks = pfx a (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList gs ks).length))
    (hD0 : Dc 0 = (NMor.id W []).1)
    (hlev : ∀ k < CChain.lvl (fun i => (ws i).length + 1) 0 (copyList gs ks).length,
      CChain.LevelOK d (W.elemT a Dc xs) (W.elemOne a Dc) hist k)
    (hn : 0 < (copyList gs ks).length) :
    (CChain.copiesCoords d hist (fun i => (ws i).length + 1) β 0 [1] (copyList gs ks).length).length =
        CChain.nAt hist (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList gs ks).length) ∧
      W.cornerL (Dc (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList gs ks).length))
          (W.castW hW (W.expState gs ks).1) =
        ∑ c ∈ Finset.range (CChain.nAt hist (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList gs ks).length)),
          (CChain.copiesCoords d hist (fun i => (ws i).length + 1) β 0 [1] (copyList gs ks).length).getD c 0 •
            CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist
              (CChain.lvl (fun i => (ws i).length + 1) 0 (copyList gs ks).length) c := by
  have hE₀ : Dc 0 = ∑ c ∈ Finset.range (CChain.nAt hist 0), ([1] : List L.K).getD c 0 •
      CChain.zN d (W.elemT a Dc xs) (W.elemOne a Dc) hist 0 c := by
    simp [CChain.nAt, CChain.zN, elemOne]
  obtain ⟨hlen, hel⟩ := CChain.copiesCoords_spec d (W.elemT a Dc xs) (W.elemOne a Dc) hist
    (fun i => (ws i).length + 1) β 0 (copyList gs ks).length (fun k _ hk => hlev k hk) hd (fun i _ => hβ i) [1] rfl
    (Dc 0) hE₀ (copyList gs ks).length le_rfl
  refine ⟨hlen, ?_⟩
  rw [← hel]
  obtain ⟨m, hm⟩ : ∃ m, (copyList gs ks).length = m + 1 := ⟨(copyList gs ks).length - 1, by omega⟩
  have hP := copiesElem_eq_proj (W := W) (a := a) (Dc := Dc) (xs := xs) bs ws (fun i => (GN i).1) 0 (Dc 0) Λ d β
    hexp hab (by rw [hD0]; exact W.isOE_nmor (NMor.id W [])) (fun i => W.isOE_nmor (GN i)) m
  rw [← hm] at hP
  rw [hP]
  congr 1
  have h1 : W.copiesTen bs ws (fun i => (GN i).1) 0 (Dc 0) hab (copyList gs ks).length =
      W.copiesTen bs ws (fun i => (GN i).1) 0 (NMor.id W []).1 hab (copyList gs ks).length := by rw [hD0]
  rw [h1, ← copiesTenN_val]
  refine eq_of_heq (HEq.symm ?_)
  refine (copiesTenN_heq_rfoldN (W := W) a bs ws GN hab (copyList gs ks) hbw hG).trans ?_
  exact ((expState_heq_rfoldN gs ks).symm.trans (castW_heq W hW _).symm)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
