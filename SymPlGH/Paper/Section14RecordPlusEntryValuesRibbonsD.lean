module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesRibbons
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStepSound
public import SymPlGH.Paper.Section14RecordPlusRunsChainPaths
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The value of a ribbon of `D⁺` joins its ends (Section 14.10, Lemma 14.47; Lemma 14.37)

When the chain of a flattened node of `D⁺` is its ribbon (`Record.ChainSpec`: a path of adjacent occurrences through
the pieces), every letter of its first end is joined to the letter of its last end at its place by a chain of letters
whose transport follows the list of the value of the ribbon (`blockChainOK_ribbon`), and likewise from the first end to
both ends of every piece with the values along the pieces (`blockChainOK_pieceVals`): a piece of one occurrence by
`1`, a piece through a slot by the value of the ribbon of the parent seen through the slot (by induction from the later
nodes), and every joint by the value of its step (`blockChainOK_stepVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A child slot lies inside its parent.** -/
theorem slotOf_len {i c : ℕ} {s : ℕ × ℕ × Bool} (h : Record.slotOf Cat K r i c = some s) (hs : s.1 < i) :
    s.2.1 + Record.flen Cat K r s.1 ≤ Record.flen Cat K r i := by
  unfold Record.slotOf at h
  unfold Record.flen
  cases hn : (Record.tws Cat K r).getD i .empty with
  | cat a b =>
      rw [hn] at h
      rcases c with _ | _ | c
      · simp only [Option.some.injEq] at h
        subst h
        simp only at hs ⊢
        rw [cat_facts hn, if_pos hs]
        simp
      · simp only [Option.some.injEq] at h
        subst h
        simp only at hs ⊢
        rw [cat_facts hn, if_pos hs]
        unfold Record.flen
        split <;> simp
      · simp at h
  | dual a =>
      rw [hn] at h
      rcases c with _ | c
      · simp only [Option.some.injEq] at h
        subst h
        simp only at hs ⊢
        rw [dual_facts hn, if_pos hs, length_dualWord]
        simp
      · simp at h
  | empty => rw [hn] at h; simp at h
  | letter _ _ => rw [hn] at h; simp at h

/-- The ends of a piece through a slot are the ends of the ribbon of the parent seen through the slot. -/
theorem pieceEnds_slot {X i c : ℕ} {fl : Bool} {e : OccBlock × OccBlock}
    (h : Record.pieceEnds Cat K r X ⟨.slot i c, fl⟩ = some e) :
    ∃ Ci s, Record.chainOfF Cat K r i = some Ci ∧ Record.slotOf Cat K r i c = some s ∧
      e = (if fl then
        (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2,
          subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1)
      else (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
          subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2)) := by
  unfold Record.pieceEnds at h
  simp only at h
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Ci, hCi, hs⟩ := Option.bind_eq_some_iff.mp he₀
  obtain ⟨s, hs', rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨Ci, s, hCi, hs', by cases fl <;> rfl⟩

/-! ## List facts -/

theorem head?_flatMap_cons {α β : Type} (f : α → List β) (p : α) (ps : List α) {a : β} (h : (f p).head? = some a) :
    ((p :: ps).flatMap f).head? = some a := by
  rw [List.flatMap_cons]
  cases hf : f p with
  | nil => rw [hf] at h; cases h
  | cons b bs => rw [hf] at h; simpa using h

theorem getLast?_flatMap_of {α β : Type} (f : α → List β) :
    ∀ (l : List α) (hl : l ≠ []) {a : β}, (f (l.getLast hl)).getLast? = some a → (l.flatMap f).getLast? = some a
  | [], hl, _, _ => absurd rfl hl
  | [p], _, a, h => by simpa using h
  | p :: q :: ps, _, a, h => by
      rw [List.flatMap_cons, List.getLast?_append]
      rw [getLast?_flatMap_of f (q :: ps) (List.cons_ne_nil _ _) (by simpa using h)]
      rfl

theorem piecesTotal_eq {M : Type} [Group M] (step : ℕ → OccBlock → OccBlock → M) (X : ℕ) (pv : Piece → M)
    (ends : Piece → OccBlock × OccBlock) (ps : List Piece) (hps : ps ≠ []) :
    piecesTotal step X pv ends ps = ((piecesVals step X pv ends 1 none ps).getD (ps.length - 1) (1, 1)).2 := by
  unfold piecesTotal
  have hl := length_piecesVals step X pv ends 1 none ps
  have hne : piecesVals step X pv ends 1 none ps ≠ [] := by
    intro h; rw [h] at hl; simp at hl; exact hps (List.length_eq_zero_iff.mp hl.symm)
  rw [List.getLast?_eq_getLast hne, List.getD_eq_getElem _ _ (by rw [hl]; have := List.length_pos_iff.mpr hps; omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2
  rw [List.getLast_eq_getElem]
  simp only [hl]

/-! ## The ribbons -/

section Ribbon

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- The default piece. -/
def dfltPiece : Piece := ⟨.root ⟨0, 0, 0, false⟩, false⟩

/-- **The value of a ribbon of `D⁺` joins its ends, and the values along its pieces join its first end to the ends of
every piece** (Lemma 14.47), when the chains of the flattened nodes of positive length are their ribbons
(`hspec`). -/
theorem blockChainOK_ribbon [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C) (y : List (Fin d)) :
    ∀ (k X : ℕ), Cat.n0 r.program - X ≤ k → X < Cat.n0 r.program → ∀ C, Record.chainOfF Cat K r X = some C →
      BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1 C.2.2
          (listHom hτ.act hτ.mul (Record.ribbonValD Cat K TL hτ code r y X)) ∧
        ∀ j < C.1.length,
          BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1
            (Record.pieceEndsD Cat K r X (C.1.getD j dfltPiece)).1
            (listHom hτ.act hτ.mul ((Record.pieceVals Cat K (Record.stepVal Cat K TL hτ code r y) r X).getD j
              (1, 1)).1) ∧
          BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y X C.2.1
            (Record.pieceEndsD Cat K r X (C.1.getD j dfltPiece)).2
            (listHom hτ.act hτ.mul ((Record.pieceVals Cat K (Record.stepVal Cat K TL hτ code r y) r X).getD j
              (1, 1)).2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hk hX C hC
  set ws := Record.tws Cat K r with hws
  set cT := (Record.plusTagged Cat K r).2 with hcT
  set c := Record.plusD Cat K r with hc
  set J : OccBlock → OccBlock → (RT.Perms ⋊[actHom hτ.act hτ.mul] G) → Prop := fun a b v =>
    BlockChainOK TL code act (inPC TL P.X ws) (outPC TL P.X ws) P.X ws passes 1 c y X a b (listHom hτ.act hτ.mul v)
    with hJ
  -- nodes of length zero join nothing
  by_cases hL : Record.flen Cat K r X = 0
  · have hL' : (ws.word X).length = 0 := hL
    have hv : ∀ (a b : OccBlock) (v : RT.Perms ⋊[actHom hτ.act hτ.mul] G), J a b v := by
      intro a b v p hp
      exact absurd hp (by omega)
    exact ⟨hv _ _ _, fun j _ => ⟨hv _ _ _, hv _ _ _⟩⟩
  have spec := hspec X C hX (by omega) hC
  have hin : ∀ s, inPC TL P.X ws s = wordPerm TL.σ (inLettersC P.X ws s) := fun _ => rfl
  have hout : ∀ s, outPC TL P.X ws s = wordPerm TL.σ (outLettersC P.X ws s) := fun _ => rfl
  have htrans : ∀ a b e v w, J a b v → J b e w → J a e (w * v) := by
    intro a b e v w h h'
    have := BlockChainOK.trans code act passes hin hout hσ hdualL hds h h'
    simp only [hJ, map_mul]
    exact this
  have hpieces : ((Record.chainOfF Cat K r X).map Prod.fst).getD [] = C.1 := by rw [hC]; rfl
  -- every block of the path is an occurrence
  have hocc : ∀ p ∈ C.1, ∀ B ∈ piecePath (Record.pieceBase Cat K r X) p,
      OccAt ws cT X B := by
    intro p hp B hB
    exact (spec.cover B).mpr (List.mem_flatMap.mpr ⟨p, hp, hB⟩)
  have hends : ∀ p ∈ C.1, Record.pieceEnds Cat K r X p = some (Record.pieceEndsD Cat K r X p) ∧
      OccAt ws cT X (Record.pieceEndsD Cat K r X p).1 ∧ OccAt ws cT X (Record.pieceEndsD Cat K r X p).2 := by
    intro p hp
    obtain ⟨e, he, hh, hl⟩ := spec.ends p hp
    have hd : Record.pieceEndsD Cat K r X p = e := by unfold Record.pieceEndsD; rw [he]; rfl
    rw [hd]
    exact ⟨he, hocc p hp _ (List.mem_of_mem_head? hh), hocc p hp _ (List.mem_of_getLast? hl)⟩
  -- each piece joins its ends with its value
  have hpv : ∀ p ∈ C.1, J (Record.pieceEndsD Cat K r X p).1 (Record.pieceEndsD Cat K r X p).2
      (Record.pieceVal Cat K (Record.stepVal Cat K TL hτ code r y) r p) := by
    intro p hp
    obtain ⟨he, ho1, ho2⟩ := hends p hp
    obtain ⟨src, fl⟩ := p
    cases src with
    | root B =>
        have hd : Record.pieceEndsD Cat K r X ⟨.root B, fl⟩ = (B, B) := by
          unfold Record.pieceEndsD Record.pieceEnds; cases fl <;> rfl
        rw [hd] at ho1 ⊢
        simp only [Record.pieceVal, hJ, map_one]
        exact BlockChainOK.refl code act passes 1 y ((occAt_plusD_iff Cat K r htr hcov hX _).mp ho1)
    | slot i cc =>
        obtain ⟨Ci, s, hCi, hs, hes⟩ := pieceEnds_slot Cat K r he
        obtain ⟨h1, h2, -, h4⟩ := slot_of_mem_pieces Cat K r (by rw [hpieces]; exact hp) (rfl : (⟨.slot i cc, fl⟩ :
          Piece).src = .slot i cc)
        rw [hs] at h4
        simp only [Option.map_some, Option.some.injEq] at h4
        have hlen := slotOf_len Cat K r hs (by rw [h4]; exact h1)
        rw [h4] at hlen
        obtain ⟨hrib, -⟩ := ih (Cat.n0 r.program - i) (by omega) i le_rfl h2 Ci hCi
        have hsub := BlockChainOK.subBlock code act passes (Q := X) (dd := s.2.1) (b := s.2.2) hlen hrib
        rw [hes]
        simp only [Record.pieceVal, hJ]
        cases fl
        · simp only [Bool.false_eq_true, ite_false]
          exact hsub
        · simp only [ite_true, map_inv]
          exact hsub.symm
  -- each joint joins with the value of its step
  have hch : List.IsChain (fun p p' => J (Record.pieceEndsD Cat K r X p).2 (Record.pieceEndsD Cat K r X p').1
      (Record.stepVal Cat K TL hτ code r y X (Record.pieceEndsD Cat K r X p).2 (Record.pieceEndsD Cat K r X p').1))
      C.1 := by
    rw [List.isChain_iff_getElem]
    intro j hj
    obtain ⟨e, e', he, he', ho, ho', hsome⟩ := spec.joints j hj
    have hd : Record.pieceEndsD Cat K r X C.1[j] = e := by unfold Record.pieceEndsD; rw [he]; rfl
    have hd' : Record.pieceEndsD Cat K r X C.1[j + 1] = e' := by unfold Record.pieceEndsD; rw [he']; rfl
    rw [hd, hd']
    obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.mp hsome
    exact blockChainOK_stepVal Cat K TL hτ code passes htr r hcov htyp hpass hX ho ho' y hsd
  have hne : C.1 ≠ [] := by
    intro h
    have := spec.path.1
    simp [chainPath, h] at this
  have href : ∀ p, C.1.head? = some p → J (Record.pieceEndsD Cat K r X p).1 (Record.pieceEndsD Cat K r X p).1 1 := by
    intro p hp
    have := (hends p (List.mem_of_head? hp)).2.1
    simp only [hJ, map_one]
    exact BlockChainOK.refl code act passes 1 y ((occAt_plusD_iff Cat K r htr hcov hX _).mp this)
  have hall := piecesVals_spec (Record.stepVal Cat K TL hτ code r y) X
    (Record.pieceVal Cat K (Record.stepVal Cat K TL hτ code r y) r) (Record.pieceEndsD Cat K r X) J htrans C.1 hpv
    hch href
  -- the ends of the chain are the ends of its first and last pieces
  obtain ⟨p0, ps, hps⟩ := List.exists_cons_of_ne_nil hne
  have hfirst : (Record.pieceEndsD Cat K r X (C.1.getD 0 ⟨.root ⟨0, 0, 0, false⟩, false⟩)).1 = C.2.1 := by
    obtain ⟨e, he, hh, -⟩ := spec.ends p0 (by rw [hps]; exact List.mem_cons_self)
    have h1 := spec.path.1
    unfold chainPath at h1
    rw [hps, head?_flatMap_cons _ _ _ hh] at h1
    rw [hps]
    simp only [List.getD_cons_zero]
    unfold Record.pieceEndsD
    rw [he]
    exact Option.some.inj h1
  have hlast : (Record.pieceEndsD Cat K r X (C.1.getD (C.1.length - 1) ⟨.root ⟨0, 0, 0, false⟩, false⟩)).2 =
      C.2.2 := by
    have hlm : C.1.getLast hne ∈ C.1 := List.getLast_mem hne
    obtain ⟨e, he, -, hl⟩ := spec.ends _ hlm
    have h1 := spec.path.2.1
    unfold chainPath at h1
    rw [getLast?_flatMap_of _ C.1 hne hl] at h1
    have hgl : C.1.getD (C.1.length - 1) ⟨.root ⟨0, 0, 0, false⟩, false⟩ = C.1.getLast hne := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem]
    rw [hgl]
    unfold Record.pieceEndsD
    rw [he]
    exact Option.some.inj h1
  have hlen0 : 0 < C.1.length := List.length_pos_iff.mpr hne
  simp only [dfltPiece]
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨-, h2⟩ := hall (C.1.length - 1) (by omega)
    rw [hfirst, hlast] at h2
    have hv : Record.ribbonValD Cat K TL hτ code r y X =
        ((piecesVals (Record.stepVal Cat K TL hτ code r y) X
          (Record.pieceVal Cat K (Record.stepVal Cat K TL hτ code r y) r) (Record.pieceEndsD Cat K r X) 1 none
          C.1).getD (C.1.length - 1) (1, 1)).2 := by
      unfold Record.ribbonValD
      rw [ribbonVal_eq, hpieces]
      exact piecesTotal_eq _ _ _ _ _ hne
    rw [hv]
    exact h2
  · obtain ⟨h1, h2⟩ := hall j hj
    rw [hfirst] at h1 h2
    unfold Record.pieceVals
    rw [hpieces]
    exact ⟨h1, h2⟩

end Ribbon

end SymPlGH.Paper.Section14Record
