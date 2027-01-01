module

public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.Elim.ElimCoupon

/-!
# The coupon nodes in order for the typing at the twists of the frames

Lemmas 13.25 and 14.37, on the nodes of the elimination of Lemmas 14.34 and 14.37.

An occurrence of a coupon whose output and input words have one permutation has twist one at every lift
(`varTwist_occ_one`); an expression all of whose occurrences are so (`OccUntw`) reads its leaves at twist one at the
twists of their occurrences (`leafOne_of_occUntw`), and the reads of a node keep this (`occUntw_withReads`). So a
coupon node with an empty input and an output of permutation one, in order for the typing (`stOK_coupon`) and fitting
the lifts of the ports, is in order for the typing at the twists of the frames (`elimInv_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Untwisted

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

variable {T}

end Untwisted

section CouponInv

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (e0 : ℕ)
  (addr : ℕ → ℕ) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A coupon node is in order for the typing at the twists of the frames** Lemmas 13.25 and 14.37: in order for the
typing (`stOK_coupon`), its members units and frames. -/
theorem elimInv_coupon (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hP : P.Plain) (empty : ws.word e0 = []) (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = [])
    (row : List (ℕ × Bool)) (hnd : row.Nodup) (hout : R₀.signature.output k = rowWordLetters X ws addr row)
    (hseg : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (ent rd : ℕ × Bool → List Bool) (hent : ∀ q, ent q = (portSegsAt segsAt addr q).map fun s => !s.2.2.1)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hrr : ReadRunsRead P segsAt addr ws endOf ent rd pieces row)
    (hpieces : ∀ s ∈ pieces, readPort endOf s ∈ row → ReadCut X ws addr letter endOf s)
    (qL : ℕ × ℕ → Bool) (rdF : ℕ × Bool → List Bool)
    (hrdF : ∀ k' i (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      (rdF row[k']).getD i false = true → (rd row[k']).getD i false = true ∧
        ∀ t, decoWordAt P ((portSegsAt segsAt addr row[k'])[i]).1 ((portSegsAt segsAt addr row[k'])[i]).2.1 = [t] →
          qL t.2.1 = true)
    (mss : List (List AccTerm)) (fr : ℕ → ℕ → ℕ)
    (hlen : List.Forall₂ (fun q m => m.length = (portSegsAt segsAt addr q).length) row mss)
    (hmem : ∀ k' i (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      (mss.getD k' []).getD i .one = if ((portSegsAt segsAt addr row[k'])[i]).2.2.1 then .one
        else if (rdF row[k']).getD i false then .one else .frame (fr k' i))
    (hslots : ∀ q ∈ row, SlotsAt T X ws wp (portAt addr q))
    (rr : ℕ × Bool → ℕ → ℕ) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    ElimInv T X ws wp st tw P (fun e => segPairs (segsAt (addr e))) addr ent rr
      (row, ((withReads letter endOf e0 addr row pieces (occExpr k), mss, [], carried),
        (couponMarks P 1 (row.flatMap (portSegsAt segsAt addr)) ++
          (readsMarks P endOf row (nVars (occExpr (S := R₀.signature) k)) pieces).filter (fun m => qL m.1), []))) := by
  have hV : MemVarsIn (row, ((withReads letter endOf e0 addr row pieces (occExpr k), mss, [], carried) :
      NodeW R₀)) := by
    intro ms hms m hm
    change ms ∈ mss at hms
    obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hms
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hkr : k' < row.length := by rw [hlen.length_eq]; exact hk'
    have hil : i < (portSegsAt segsAt addr row[k']).length := by
      have h2 : mss[k'].length = (portSegsAt segsAt addr row[k']).length := hlen.get hkr hk'
      omega
    have h := hmem k' i hkr hil
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hi] at h
    rw [h]
    split_ifs <;> trivial
  exact ⟨stOK_coupon T X ws wp st tw P e0 addr segsAt hmate hdual hP empty k hin row hnd hout hseg ent rd hent letter
    endOf pieces hrr hpieces qL rdF hrdF mss fr hlen hmem hslots rr carried, hV⟩

end CouponInv

end SymPlGH.Record.Direct
