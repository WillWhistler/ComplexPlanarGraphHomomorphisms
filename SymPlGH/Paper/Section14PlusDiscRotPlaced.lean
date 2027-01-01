module

public import SymPlGH.Paper.Section14PlusDiscLetterPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPlaced
public import SymPlGH.Paper.Section14PlusDiscRotExt

/-!
# Entries read through wraps and pairings (Section 14.10, Lemma 14.47)

An entry that reads its part in a disc reads it in the wrap of that disc (at the steps into the wrapped disc) and in a
pairing of it (at the first arm), and in a disc with a local tensor in front (C1): `locD_wrap`, `locD_pairing`,
`entPlaced_wrapIn`, `entPlaced_pairingIn`, `entPlaced_localIn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool} {ok : ℕ → π → Term W A → Prop}

theorem locD_wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {u : Term W A} {q : π}
    (h : LocD K isDisc d P u q) :
    LocD K isDisc (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) u q := by
  unfold LocD at h ⊢
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .wrap h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .wrap h2⟩
  · exact Or.inr (.wrap h)

theorem locD_pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} {u : Term W A} {q : π}
    (h : LocD K isDisc d P u q) : LocD K isDisc (.pairing d L Y R pp) (Step.compL :: P) u q := by
  unfold LocD at h ⊢
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .pairing h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .pairing h2⟩
  · exact Or.inr (.pairing h)

/-- **An entry of a wrapped disc reads its part in the wrap.** -/
theorem entPlaced_wrapIn {p Y : List W} {chi : Term W A} {d : Disc W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok d e) :
    EntPlaced K isDisc ok (.wrap p Y chi d) ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Term.sub] using hu
  · simpa [LocD] using locD_wrap (p := p) (Y := Y) (chi := chi) hl

/-- **An entry of a paired disc reads its part in the pairing.** -/
theorem entPlaced_pairingIn {d : Disc W A} {L Y R : List W} {pp : A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok d e) :
    EntPlaced K isDisc ok (.pairing d L Y R pp) ([Step.compL] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Term.sub] using hu
  · simpa [LocD] using locD_pairing (L := L) (Y := Y) (R := R) (pp := pp) hl

/-- **An entry of a disc reads its part in the disc with a local tensor in front.** -/
theorem entPlaced_localIn {q : List W} {l : Term W A} {d : Disc W A} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok d e) :
    EntPlaced K isDisc ok (.local q (some l) (.disc d .nil)) ([Step.compR, Step.tens_l] ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · simpa [Disc.term, Body.term, Term.sub] using hu
  · simpa [LocD] using locD_bodyL (q := q) (l := l) (locB_disc (r := .nil) hl)

theorem locD_bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {u : Term W A} {q : π}
    (h : LocD K isDisc d P u q) : LocD K isDisc (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) u q := by
  unfold LocD at h ⊢
  rcases h with h | h
  · refine Or.inl ?_
    split_ifs at h ⊢
    · obtain ⟨d', h1, h2⟩ := h; exact ⟨d', h1, .bendFront h2⟩
    · rcases h with h | ⟨w, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, h1, .bendFront h2⟩
  · exact Or.inr (.bendFront h)

mutual
/-- **A part read in a disc of the family is read in the whole disc**, at the path of the disc followed by its own. -/
theorem locD_famDisc : ∀ {Δ : Disc W A} {P : List Step} {d : Disc W A}, FamDiscAt Δ P d →
    ∀ {Q : List Step} {u : Term W A} {q : π}, LocD K isDisc d Q u q → LocD K isDisc Δ (P ++ Q) u q
  | _, _, _, .self, _, _, _, h => by simpa using h
  | _, _, _, .body hb, _, _, _, h => locD_body (locB_famDisc hb h)
  | _, _, _, .bodyL hb, _, _, _, h => by simpa using locD_bodyL (locB_famDisc hb h)
  | _, _, _, .wrap hd, _, _, _, h => by simpa using locD_wrap (locD_famDisc hd h)
  | _, _, _, .pairing hd, _, _, _, h => by simpa using locD_pairing (locD_famDisc hd h)
  | _, _, _, .bendFront hd, _, _, _, h => by simpa using locD_bendFront (locD_famDisc hd h)

/-- A part read in a disc of the family of a construction (C1) is read in the construction. -/
theorem locB_famDisc : ∀ {b : Body W A} {P : List Step} {d : Disc W A}, FamDiscAtB b P d →
    ∀ {Q : List Step} {u : Term W A} {q : π}, LocD K isDisc d Q u q → LocB K isDisc b (P ++ Q) u q
  | _, _, _, .disc hd, _, _, _, h => by simpa using locB_disc (locD_famDisc hd h)
  | _, _, _, .discR hb, _, _, _, h => by simpa using locB_discR (locB_famDisc hb h)
  | _, _, _, .legR hb, _, _, _, h => by simpa using locB_legR (locB_famDisc hb h)
end

/-- **An entry of a disc of the family reads its part in the whole disc**, moved under the path of the disc. -/
theorem entPlaced_famDisc {Δ d : Disc W A} {P : List Step} (hf : FamDiscAt Δ P d)
    {e : List Step × List W × (List Step × ℕ × π)} (he : EntPlaced K isDisc ok d e) :
    EntPlaced K isDisc ok Δ (P ++ e.1, e.2) := by
  obtain ⟨u, hu, hok, hl⟩ := he
  refine ⟨u, ?_, hok, ?_⟩
  · rw [List.append_assoc]
    exact Term.sub_append _ P _ _ (FamDiscAt.sub hf) ▸ (by simpa using hu)
  · have h2 := locD_famDisc hf hl
    rw [List.append_assoc]
    exact h2

mutual
/-- **A disc of the family of a disc of the family** is a disc of the family, at the joined paths. -/
theorem famDisc_trans' : ∀ {Δ : Disc W A} {P : List Step} {d : Disc W A}, FamDiscAt Δ P d →
    ∀ {Q : List Step} {d' : Disc W A}, FamDiscAt d Q d' → FamDiscAt Δ (P ++ Q) d'
  | _, _, _, .self, _, _, h => by simpa using h
  | _, _, _, .body hb, _, _, h => .body (famDiscB_trans' hb h)
  | _, _, _, .bodyL hb, _, _, h => by simpa using FamDiscAt.bodyL (famDiscB_trans' hb h)
  | _, _, _, .wrap hd, _, _, h => by simpa using FamDiscAt.wrap (famDisc_trans' hd h)
  | _, _, _, .pairing hd, _, _, h => by simpa using FamDiscAt.pairing (famDisc_trans' hd h)
  | _, _, _, .bendFront hd, _, _, h => by simpa using FamDiscAt.bendFront (famDisc_trans' hd h)

/-- A disc of the family of a disc of the family of a construction (C1). -/
theorem famDiscB_trans' : ∀ {b : Body W A} {P : List Step} {d : Disc W A}, FamDiscAtB b P d →
    ∀ {Q : List Step} {d' : Disc W A}, FamDiscAt d Q d' → FamDiscAtB b (P ++ Q) d'
  | _, _, _, .disc hd, _, _, h => by simpa using FamDiscAtB.disc (famDisc_trans' hd h)
  | _, _, _, .discR hb, _, _, h => by simpa using FamDiscAtB.discR (famDiscB_trans' hb h)
  | _, _, _, .legR hb, _, _, h => by simpa using FamDiscAtB.legR (famDiscB_trans' hb h)
end

section Inner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (oR oL : Option (RotSide P))

/-- **The disc inside the wraps with the seams** is a disc of the family at the steps to it. -/
theorem rotWraps_famDisc (Δ : Disc Letter (Piece P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)),
      FamDiscAt (rotWraps' Cat ws oR oL ss D Δ) (seamInnerSteps ss D.length) Δ
  | _, [] => .self
  | _, [_] => .wrap .self
  | ss, q :: q' :: rest => by
      rw [rotWraps']
      have ih := rotWraps_famDisc Δ ss.tail (q' :: rest)
      have h := rotPlaced_seam Cat oR oL (ss.headD (none, none)) ih
      simpa [seamInnerSteps, List.length_cons, rotWrap] using (FamDiscAt.wrap h :
        FamDiscAt (rotWrap Cat ws oR oL q (seamDisc Cat oR oL (ss.headD (none, none))
          (rotWraps' Cat ws oR oL ss.tail (q' :: rest) Δ)))
          (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l ::
            (seamPre (ss.headD (none, none)) ++ seamInnerSteps ss.tail (rest.length + 1))) Δ)

/-- The disc of the map of the form inside the adjoints of the inclusions. -/
theorem rotAdj_famDisc (dJ : Disc Letter (Piece P)) :
    FamDiscAt (adjL Cat oR oL (adjR Cat oR oL dJ)) (inclPre oL ++ inclPre oR) dJ := by
  cases oR <;> cases oL
  · exact .self
  · exact .bodyL (.disc .self)
  · exact .bodyL (.disc .self)
  · exact .bodyL (.disc (.bodyL (.disc .self)))

/-- **The disc of the map of the form is a disc of the family of the disc of the map of a rotated form**, at the
path `rotInnerPath`. -/
theorem rotInner_famDisc (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
    (dJ : Disc Letter (Piece P)) :
    FamDiscAt (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) (rotInnerPath oR oL ss (rotPorts Cat ws c₁).length) dJ := by
  have hw := famDisc_trans' (rotWraps_famDisc Cat ws oR oL (adjL Cat oR oL (adjR Cat oR oL dJ)) ss (rotPorts Cat ws c₁))
    (rotAdj_famDisc Cat oR oL dJ)
  have hi := rotPlaced_incl Cat oR oL hw
  simpa [rotInnerPath, rotDisc', List.append_assoc] using (FamDiscAt.pairing hi :
    FamDiscAt (rotDisc' Cat ws oR oL ss c₁ c₂ dJ) (Step.compL :: (inclPre oR ++ inclPre oL ++
      (seamInnerSteps ss (rotPorts Cat ws c₁).length ++ (inclPre oL ++ inclPre oR)))) dJ)

end Inner

end SymPlGH.Paper.Section14Composite
