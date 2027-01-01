module

public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Even.Direct.Cut.CutRunTyping

/-!
# The values of the cut graph put the letters of the source words at their lifts

Lemma 14.23 (the position of a strand at a piece is its start variable carried along the strand:
unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with the list
`h`; one start of a strand is chosen and its slot transported), read on sorts at the typed datum of Lemma 14.37,
at the inputs of the transports (Lemmas 14.22 and 14.36).

A lift is given at every end of the state. An end is typed by a solution of the cut graph in `H` when the start reader
of the label of its value, moved by the inverse of its member, has the sort of the letter of the program at the end at
the lift of the end (`EndPuts`). The typing passes along the partners of the ends (`endPuts_step`): across an uncut
letter the value is unchanged, and the lifts of the two ends give the letters one sort; across a join the member is
multiplied on the left by the evaluated weight, and the lift of the partner gives its letter the sort the lift of the
end moved by the inverse of the weight gives the letter of the end. So every end linked to a starting end typed at its
start reader is typed (`endPuts_of_linked`, `endPuts_ends`). A read item of the source word of a transport, read under
a group term at the lift of its place, puts its letter at that lift when its end is typed and the lift of the end
moved by the inverse of the term gives the letter there the sort of the read letter (`inputPuts_of_ends`; with the
typing along the partners, `inputPuts_of_endLifts`): the hypothesis `hputs` of `mergedInputsTyped`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Strands

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)
  {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H) (st : ℕ × ℕ → H × Fin R.letters)

/-- **An end typed by a value of the cut graph at a lift** (Lemma 14.37): the start reader of the label of the
value, moved by the inverse of its member, has the sort of the letter of the program at the end at the lift of the
end. -/
def EndPuts (lam : CEnd → H) (v : CEnd → CutValG H) (e : CEnd) : Prop :=
  RT.letterSort (TL.lo ((st (v e).2.1).1 * ((v e).2.2)⁻¹) (st (v e).2.1).2) =
    RT.letterSort (TL.lo (lam e) (X.letterOf (endLetter Dd p e).1))

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TL st}

/-- **The typing of the ends passes along their partners** (Lemmas 14.23 and 14.37): across an uncut letter
when the lifts of its two ends give their letters one sort, across a join when the lift of the partner gives its letter
the sort the lift of the end moved by the inverse of the evaluated weight gives the letter of the end. -/
theorem endPuts_step
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    {leaf : ℕ → H} {v : CEnd → CutValG H}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) (lam : CEnd → H)
    (hletter : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
      RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)) =
        RT.letterSort (TL.lo (lam e) (X.letterOf (endLetter Dd p e).1)))
    (hjoin : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', bPartner NT Dd listOne tsrc p e = some e' →
      RT.letterSort (TL.lo (lam e * ((joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e).eval
          leaf (fun _ => 1))⁻¹) (X.letterOf (endLetter Dd p e).1)) =
        RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)))
    {e e' : CEnd} (he : e ∈ endsOf (fun _ => false) p)
    (hp : aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e') :
    EndPuts X Dd p TL st lam v e ↔ EndPuts X Dd p TL st lam v e' := by
  rcases hp with hp | hp
  · unfold EndPuts
    rw [hv.letter e he e' hp, hletter e he e' hp]
  · unfold EndPuts
    rw [hv.join e he e' hp]
    dsimp only
    have hj := hjoin e he e' hp
    generalize (joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e).eval leaf (fun _ => 1) = w
      at hj ⊢
    have e1 : ∀ x m : H, x * (w * m)⁻¹ = x * m⁻¹ * w⁻¹ := fun x m => by rw [mul_inv_rev, mul_assoc]
    rw [e1]
    constructor
    · intro h
      rw [← hj]
      exact hsortR _ _ _ _ w⁻¹ h
    · intro h
      have h1 := hsortR _ _ _ _ w h
      rw [inv_mul_cancel_right] at h1
      have h2 := hsortR _ _ _ _ w hj
      rw [inv_mul_cancel_right] at h2
      rw [h1, ← h2]

/-- **Every end linked to a typed starting end is typed** (Lemma 14.23: the slot of a strand is transported from one
start). -/
theorem endPuts_of_linked
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    {leaf : ℕ → H} {v : CEnd → CutValG H}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) (lam : CEnd → H)
    (hletter : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
      RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)) =
        RT.letterSort (TL.lo (lam e) (X.letterOf (endLetter Dd p e).1)))
    (hjoin : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', bPartner NT Dd listOne tsrc p e = some e' →
      RT.letterSort (TL.lo (lam e * ((joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e).eval
          leaf (fun _ => 1))⁻¹) (X.letterOf (endLetter Dd p e).1)) =
        RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1))) :
    ∀ {e s : CEnd}, Linked NT Dd rail listOne tsrc p e s →
      (EndPuts X Dd p TL st lam v e ↔ EndPuts X Dd p TL st lam v s) := by
  intro e s h
  unfold Linked at h
  induction h with
  | rel x y hxy => exact endPuts_step hsortR hv lam hletter hjoin hxy.1 hxy.2
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Every end of the state is typed** by every solution of a correct cut graph when the starting ends are typed at
their start readers and the lifts pass along the partners. -/
theorem endPuts_ends (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    {leaf : ℕ → H} {v : CEnd → CutValG H}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) (lam : CEnd → H)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p e →
      RT.letterSort (TL.lo (st (endLetter Dd p e).2.1).1 (st (endLetter Dd p e).2.1).2) =
        RT.letterSort (TL.lo (lam e) (X.letterOf (endLetter Dd p e).1)))
    (hletter : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
      RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1)) =
        RT.letterSort (TL.lo (lam e) (X.letterOf (endLetter Dd p e).1)))
    (hjoin : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', bPartner NT Dd listOne tsrc p e = some e' →
      RT.letterSort (TL.lo (lam e * ((joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e).eval
          leaf (fun _ => 1))⁻¹) (X.letterOf (endLetter Dd p e).1)) =
        RT.letterSort (TL.lo (lam e') (X.letterOf (endLetter Dd p e').1))) :
    ∀ e ∈ endsOf (fun _ => false) p, EndPuts X Dd p TL st lam v e := by
  intro e he
  obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
  refine (endPuts_of_linked hsortR hv lam hletter hjoin hl).mpr ?_
  unfold EndPuts
  rw [hv.start s hs hst]
  simp only [startValue, inv_one, mul_one]
  exact hstart s hs hst

/-- **The values of the cut graph put the letters of the source words of the transports at their lifts when the ends
of the read items are typed** (Lemmas 14.22, 14.23 and 14.36); Lemma 14.37: every solution in `H` typing the end of
every read item of the source word of every input at its lift puts the letter of the item, read under its group term at
the lift of its place, at that lift, wherever the lift of the end moved by the inverse of the evaluated term gives the
letter of the program there the sort of the read letter at the lift of its place. -/
theorem inputPuts_of_ends (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (q : Fin RT.letters → Bool) (leaf : ℕ → H) (lift : ℕ → ℕ → H) (lam : CEnd → H)
    (hlet : ∀ v : CEnd → CutValG H, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
      ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hends : ∀ v : CEnd → CutValG H, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
      ∀ off σ, (inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T Dd hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g) →
        EndPuts X Dd p TL st lam v e)
    (hread : ∀ off σ, (inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
        (inputRead X NT T Dd hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g) →
        q (TL.lo (lift off k)
          (X.letterOf (if d then dualLetter (endLetter Dd p e).1 else (endLetter Dd p e).1))) = false →
        RT.letterSort (TL.lo (lam e * (g.eval leaf (fun _ => 1))⁻¹) (X.letterOf (endLetter Dd p e).1)) =
          RT.letterSort (TL.lo (lift off k)
            (X.letterOf (if d then dualLetter (endLetter Dd p e).1 else (endLetter Dd p e).1)))) :
    ∀ off σ, (inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ v : CEnd → CutValG H, PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
        ∀ (k : ℕ) (e : CEnd) (d : Bool) (g : AccTerm),
          (inputRead X NT T Dd hpos transportLabel coreOf rail p off)[k]? = some (.letter e d g) →
          q (TL.lo (lift off k) (X.letterOf (if d then dualLetter (v e).1 else (v e).1))) = false →
          PutsAtLift TL X.letterOf st (if d then dualLetter (v e).1 else (v e).1) (v e).2.1
            (g.eval leaf (fun _ => 1) * (v e).2.2) (lift off k) := by
  intro off σ hσ v hv k e d g hk hq
  have he : e ∈ endsOf (fun _ => false) p :=
    hC.reads.1 off e d g (List.mem_append_right _ (List.mem_of_getElem? hk))
  have hle := hlet v hv e he
  rw [hle] at hq ⊢
  have hP := hends v hv off σ hσ k e d g hk
  unfold EndPuts at hP
  have h1 := hsortR _ _ _ _ (g.eval leaf (fun _ => 1))⁻¹ hP
  unfold PutsAtLift
  rw [mul_inv_rev, ← mul_assoc, h1]
  exact hread off σ hσ k e d g hk hq

end Strands

end CutGraph

end SymPlGH.Record.Direct
