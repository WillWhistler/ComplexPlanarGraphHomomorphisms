module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSegPrep

/-!
# Every letter of the cleared tree lies on the run of its old letter (Theorem 14.10, Lemma 14.23)

Every letter of an item of the chains of the clearing lies, on the cleared diagram, on one run with the image
(`Record.cvFwdOld`) of the old letter it goes back to (`cvSeg`). For a letter of an old atom the two are the same
letter. A letter of a second half of a cup is joined through the placed cup to the letter of the first half at the
end of the item before the gap; a letter of a first half is joined, through the sides of its crossing or the bends
of its readout leaf, to a letter of the near side or of the near part of the readout leaf going back to the same old
letter; and so on towards the front of the contour (induction on the place of the token).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The image of an old letter on the cleared diagram.** -/
def Record.cvFwdOld {Pd : PlusData} (Cat : PlusCatalogue Pd) (r : Record) (x : ℕ) (ws : WordProgram)
    (a : RItem × Bool × ℕ) : WPos :=
  r.cvFwdSide Cat x ws (a.1.unren r.freshKey).key (a.1.unren r.freshKey).sideCode a.2.2

theorem last_split {α : Type} {A₁ A₂ A : List α} {c c' : α} (h : A₁ ++ c :: A₂ = A ++ [c']) (hc : c ∉ A) :
    A₁ = A ∧ c = c' ∧ A₂ = [] := by
  rcases List.eq_nil_or_concat A₂ with rfl | ⟨A₂', y, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact ⟨this.1, this.2, rfl⟩
  · exfalso
    have e : A₁ ++ c :: A₂' ++ [y] = A ++ [c'] := by simpa using h
    have := (List.append_inj' e rfl).1
    exact hc (by rw [← this]; simp)

theorem head_split {α : Type} {A₁ A₂ B : List α} {c c' : α} (h : A₁ ++ c :: A₂ = c' :: B) (hc : c ∉ B) :
    A₁ = [] ∧ c = c' ∧ A₂ = B := by
  cases A₁ with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1, h.2⟩
  | cons d A₁ =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [← h.2]; simp) hc

theorem oldRel_near {Pd : PlusData} {Cat : PlusCatalogue Pd} {W : WordProgram} {a₁ a : RItem × Bool × ℕ}
    (h : OldRel Cat W a₁ a) (ha : a.1.side = some false) : a₁ = a := by
  rcases h with h | ⟨-, hb, -, -⟩
  · exact h
  · rw [hb] at ha; cases ha

theorem RTree.readoutsKND_collapse : ∀ L : List RTree, (RTree.collapse L).readoutsKND = L.flatMap RTree.readoutsKND
  | [] => by simp [RTree.collapse, RTree.readoutsKND, RForest.readoutsKND]
  | [t] => by simp [RTree.collapse]
  | t :: u :: ts => by
    simp only [RTree.collapse, RTree.readoutsKND]
    have : ∀ L : List RTree, (RForest.ofTrees L).readoutsKND = L.flatMap RTree.readoutsKND := by
      intro L; induction L with
      | nil => rfl
      | cons a L ih => simp [RForest.ofTrees, RForest.readoutsKND, ih]
    exact this _

/-- **A readout leaf of the chains is a readout leaf of the cleared record.** -/
theorem clearVertex_readout_mem {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) (hi : r.hubIndex x < r.vertexTrees.length)
    {e : ℕ × ℕ × ℕ} (he : e ∈ ch.flatMap RTree.readoutsKND) : e ∈ Record.readoutItems (r.clearVertex x) := by
  unfold Record.readoutItems
  change _ ∈ List.flatMap _ (r.clearVertex x).rtrees
  rw [Record.clearVertex_rtrees hd]
  have hp := (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).flatMap_right RTree.readoutsKND
  rw [hp.mem_iff]
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  simp only [List.flatMap_append, List.flatMap_cons, List.mem_append]
  rcases (takeWhile_dropWhile_mem (fun t => t.cornerNames.isEmpty) ch c).mp hc with hc | hc
  · exact .inr (.inl (by rw [RTree.readoutsKND_collapse]; exact List.mem_flatMap.mpr ⟨c, hc, he⟩))
  · exact .inr (.inr (List.mem_flatMap.mpr ⟨c, hc, he⟩))

section Hub

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

theorem hubTok_item_iff {it : RItem} : it ∈ ch.flatMap RTree.ritems ↔ ∃ Ch, (CTok.item it, Ch) ∈ r.hubTok x := by
  rw [← secItems_chainToks ch gp, ← hubTok_fst hs hS hd]
  unfold secItems
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp h
    obtain ⟨tk, htk, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t, Ch⟩ := tk
    cases t <;> simp at he
    subst he
    exact ⟨Ch, htk⟩
  · rintro ⟨Ch, h⟩
    exact List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem (f := Prod.fst) h, rfl⟩

theorem chain_far_near {κ P : ℕ} (h : (⟨κ, some true, P⟩ : RItem) ∈ ch.flatMap RTree.ritems) :
    (⟨κ, some false, P⟩ : RItem) ∈ ch.flatMap RTree.ritems := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨c, hc, (RTree.near_mem_ritems_iff c κ P).mpr ((RTree.far_mem_ritems_iff c κ P).mp h)⟩

theorem cvChunk_inj {it : RItem} {Ch Ch' : List PAtom} (h : (CTok.item it, Ch) ∈ r.hubTok x)
    (h' : (CTok.item it, Ch') ∈ r.hubTok x) : Ch = Ch' := by
  have := (cvChunk_eq hs hS hd h).symm.trans (cvChunk_eq hs hS hd h')
  simpa using this

/-- **Every letter of an item of the chains lies on one run with the image of its old letter.** -/
theorem cvSeg (hCR : ClearCupRead Cat K r x ws) : ∀ (n : ℕ) (pre : List (CTok × List PAtom)) (itN : RItem)
    (Ch : List PAtom) (post : List (CTok × List PAtom)), r.hubTok x = pre ++ (CTok.item itN, Ch) :: post →
    pre.length = n → ∀ p < patomsFlen Cat ws Ch, ∀ a, backL Cat ws Ch p = some a →
      Record.WLinked Cat K (r.clearVertex x) (.side itN.key itN.sideCode p) (r.cvFwdOld Cat x ws a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pre itN Ch post e hn p hp a ha
  have htok : (CTok.item itN, Ch) ∈ r.hubTok x := by rw [e]; simp
  -- a letter of a second half of a cup at the start of the item
  have caseB : ∀ B P S, Ch = .cupB P S :: B → ∀ o < (Cat.flatW (ws.word P)).length, ∀ a,
      locateA Cat ws S o = some a →
      Record.WLinked Cat K (r.clearVertex x) (.side itN.key itN.sideCode o) (r.cvFwdOld Cat x ws a) := by
    intro B P S hCh o ho a ha
    obtain ⟨-, -, pre', post', itA, A, e'⟩ := hubTok_cupB (P := P) (S := S) htok (by rw [hCh]; simp)
    have e'' : r.hubTok x = (pre' ++ [(CTok.item itA, A ++ [.cupA P S]), (CTok.gap (some P), [.gapM (some P)])]) ++
        (CTok.item itN, Ch) :: post' := by rw [e']; simp
    obtain ⟨hpre, -, -⟩ := hubTok_pos_unique hs hS hd e e''
    set nP := (Cat.flatW (ws.word P)).length with hnP
    have hpair : r.CupGapPair Cat x ws (itA.key, itA.sideCode, patomsFlen Cat ws A + (nP - 1 - o))
        (itN.key, itN.sideCode, o) :=
      ⟨pre', post', itA, itN, A, B, P, S, nP - 1 - o, by rw [e', hCh], by omega, rfl, by rw [show nP - 1 - (nP - 1 - o) = o by omega]⟩
    have l₁ := cupGapPair_linked Cat K hd hCR hpair
    have hfA : (PAtom.cupA P S).flen Cat ws = nP := by simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, hnP]
    have hbA : backL Cat ws (A ++ [.cupA P S]) (patomsFlen Cat ws A + (nP - 1 - o)) = some a := by
      rw [backL_at Cat ws A [] _ (by rw [hfA]; omega)]
      simp only [PAtom.back]
      rw [show nP - 1 - (nP - 1 - o) = o by omega]
      exact ha
    have hlen : pre'.length < n := by rw [← hn, hpre]; simp
    have l₂ := IH pre'.length hlen pre' itA (A ++ [.cupA P S]) _ e' rfl _
      (by rw [patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hfA]; omega) a hbA
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ l₁) l₂
  -- a letter of an old atom is its own image
  have caseOld : ∀ A₁ A₂ it inv o, Ch = A₁ ++ PAtom.old it inv :: A₂ →
      r.cvFwdOld Cat x ws (it, inv, o) = .side itN.key itN.sideCode (patomsFlen Cat ws A₁ + o) := by
    intro A₁ A₂ it inv o hCh
    unfold Record.cvFwdOld
    exact cvFwdSide_eq Cat hs hS hd (hCh ▸ htok) o
  -- the near letter `m` of the same item going back to the same old letter
  have caseL : ∀ m < patomsFlen Cat ws Ch, (∀ P S, PAtom.cupA P S ∈ Ch → ∃ A, Ch = A ++ [.cupA P S] ∧
      m < patomsFlen Cat ws A) → backL Cat ws Ch m = some a →
      Record.WLinked Cat K (r.clearVertex x) (.side itN.key itN.sideCode m) (r.cvFwdOld Cat x ws a) := by
    intro m hm hnoA hbm
    obtain ⟨A₁, c, A₂, o, hCh, hmo, ho, hb⟩ := backL_split Cat ws Ch hm
    rw [hb] at hbm
    cases c with
    | old it inv =>
      simp only [PAtom.back, Option.some.injEq] at hbm
      subst hbm
      rw [caseOld A₁ A₂ it inv o hCh, hmo]
      exact Relation.EqvGen.refl _
    | cupB P S =>
      obtain ⟨B, ⟨hB, hBf⟩, -⟩ := hubTok_cupB (P := P) (S := S) htok (by rw [hCh]; simp)
      obtain ⟨h1, -, h3⟩ := head_split (hCh.symm.trans hB) (hBf P S)
      subst A₁; subst A₂
      simp only [patomsFlen_nil, Nat.zero_add] at hmo
      subst hmo
      exact caseB B P S hB m (by simpa [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, flatW_dualWord_length]
        using ho) a hbm
    | cupA P S =>
      obtain ⟨A, hA, hmA⟩ := hnoA P S (by rw [hCh]; simp)
      obtain ⟨A', ⟨hA', hA'f⟩, -⟩ := hubTok_cupA (P := P) (S := S) htok (by rw [hCh]; simp)
      obtain ⟨h1, -, h3⟩ := last_split (hCh.symm.trans hA') (hA'f P S)
      subst A₁; subst A₂
      have : A' = A := (List.append_inj' (hA'.symm.trans hA) rfl).1
      subst this
      omega
    | gapM g => simp [PAtom.back] at hbm
    | corner c => simp [PAtom.back] at hbm
  obtain ⟨A₁, c, A₂, o, hCh, hpo, ho, hb⟩ := backL_split Cat ws Ch hp
  have ha' := ha
  rw [hb] at ha'
  cases c with
  | old it inv =>
    simp only [PAtom.back, Option.some.injEq] at ha'
    subst ha'
    rw [caseOld A₁ A₂ it inv o hCh, hpo]
    exact Relation.EqvGen.refl _
  | gapM g => simp [PAtom.back] at ha'
  | corner c => simp [PAtom.back] at ha'
  | cupB P S =>
    obtain ⟨B, ⟨hB, hBf⟩, -⟩ := hubTok_cupB (P := P) (S := S) htok (by rw [hCh]; simp)
    obtain ⟨h1, -, h3⟩ := head_split (hCh.symm.trans hB) (hBf P S)
    subst A₁; subst A₂
    simp only [patomsFlen_nil, Nat.zero_add] at hpo
    subst hpo
    exact caseB B P S hB p (by simpa [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, flatW_dualWord_length]
      using ho) a ha'
  | cupA P S =>
    obtain ⟨A, ⟨hA, hAf⟩, -⟩ := hubTok_cupA (P := P) (S := S) htok (by rw [hCh]; simp)
    obtain ⟨h1, -, h3⟩ := last_split (hCh.symm.trans hA) (hAf P S)
    subst A₁; subst A₂
    -- the old letter is a near side of the stack of the cup
    have hnear : a.1.side = some false := by
      simp only [PAtom.back] at ha'
      have hm := (locateA_mem Cat ws S ha').1
      have := (hubTok_cup_stack hs hS hd htok (a := .cupA P S) (by rw [hA]; simp) rfl _ hm).2
      simpa [CAtom.IsNear] using this
    obtain ⟨κ, sd, P'⟩ := itN
    rcases sd with _ | _ | _
    · -- a readout leaf: through the bends of its readout to its near part
      have hit : (⟨κ, none, P'⟩ : RItem) ∈ ch.flatMap RTree.ritems := (hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩
      obtain ⟨c₀, hc₀, hit'⟩ := List.mem_flatMap.mp hit
      obtain ⟨d, hdd⟩ := (RTree.readout_mem_ritems c₀ κ P').mp hit'
      have he : (κ, P', d) ∈ ch.flatMap RTree.readoutsKND := List.mem_flatMap.mpr ⟨c₀, hc₀, hdd⟩
      obtain ⟨Ch', htok', hold | ⟨S', Lc, Rc, key, z₀, Q, hCh', hctx, -, wS', h2, hn₁, hn₂, hn₃, hd1, -⟩⟩ :=
        hubTok_readouts Cat hs hS hd _ he
      · exfalso
        have := cvChunk_inj K hs hS hd htok' htok
        rw [hold.1, hCh] at this
        rcases A with _ | ⟨b, A⟩
        · simp at this
        · simp at this
      have hChe : Ch = Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc := by
        rw [← cvChunk_inj K hs hS hd htok' htok]; exact hCh'
      obtain ⟨Rc', hRc'⟩ : ∃ Rc', Rc = Rc' ++ [.cupA P S] := by
        rcases List.eq_nil_or_concat Rc with rfl | ⟨Rc', y, rfl⟩
        · rw [hCh, List.append_nil] at hChe
          have := (List.append_inj' hChe rfl).2
          simp at this
        · rw [hCh] at hChe
          have e3 : A ++ [PAtom.cupA P S] = (Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc') ++ [y] := by
            rw [hChe]; simp
          have := (List.append_inj' e3 rfl).2
          simp only [List.cons.injEq, and_true] at this
          exact ⟨Rc', by rw [this, List.concat_eq_append]⟩
      subst hRc'
      have hA : A = Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc' := by
        rw [hCh] at hChe
        have e3 : A ++ [PAtom.cupA P S] = (Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc') ++ [PAtom.cupA P S] := by
          rw [hChe]; simp
        exact (List.append_inj' e3 rfl).1
      obtain ⟨hLl, hRl, hLb, hRb⟩ := hctx
      set nR := atomsFlen Cat ws S' with hnR
      set mz := (PAtom.old ⟨key, none, z₀⟩ false).flen Cat ws with hmz
      have hfA : (PAtom.cupA P S).flen Cat ws = (Cat.flatW (ws.word P)).length := by
        simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word]
      have hRl' : patomsFlen Cat ws Rc' + (Cat.flatW (ws.word P)).length = nR := by
        rw [← hRl, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hfA]; rfl
      have hpA : patomsFlen Cat ws A = nR + mz + patomsFlen Cat ws Rc' := by
        rw [hA, patomsFlen_append, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hLl]; rfl
      have ho' : o < (Cat.flatW (ws.word P)).length := by rw [← hfA]; exact ho
      set q := patomsFlen Cat ws Rc' + o with hq
      have hqR : q < nR := by omega
      obtain ⟨a₁, b₁, h1, h2', hrel⟩ := hRb (nR - 1 - q) (by omega)
      rw [show nR - 1 - (nR - 1 - q) = q by omega] at h2'
      have hbp : backL Cat ws Ch p = backL Cat ws (Rc' ++ [.cupA P S]) q := by
        rw [hChe, backL_append, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hLl]
        rw [if_neg (by rw [hpo, hpA]; omega)]
        rw [show p - (nR + (mz + 0)) = q by rw [hpo, hpA]; omega]
      rw [← hbp, ha] at h2'
      simp only [Option.some.injEq] at h2'
      subst h2'
      have ha₁ := oldRel_near hrel hnear
      subst ha₁
      have hbm : backL Cat ws Ch (nR - 1 - q) = some a₁ := by
        have hlt1 : nR - 1 - q < patomsFlen Cat ws (Lc ++ [PAtom.old ⟨key, none, z₀⟩ false]) := by
          rw [patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hLl]; omega
        rw [hChe, backL_append, if_pos hlt1, backL_append, hLl, if_pos (by omega), hLb _ (by omega), h1]
      -- the bend of the readout leaf
      have hp' : (r.clearVertex x).program = ws := Record.clearVertex_program hd
      have hB : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp only at hd1; omega⟩
      simp only at hn₁ hn₂ hn₃ h2
      have hn₁' : nodeAt (r.clearVertex x).program P' = .cat (P' - 1) Q := by rw [hp']; exact hn₁
      have hn₂' : nodeAt (r.clearVertex x).program (P' - 1) = .cat (P' - 2) z₀ := by rw [hp']; exact hn₂
      have hPz : Q < P' - 2 := (backward_dual hB hn₃).2
      have iQ : Record.itemLen Cat (r.clearVertex x) Q = nR := by
        rw [hnR, Record.itemLen, hp', atomsFlen, wS', flatW_dualWord_length]
      have iD : Record.itemLen Cat (r.clearVertex x) (P' - 2) = nR := by
        rw [Record.itemLen, hp', word_dual_of hn₃ hPz, flatW_dualWord_length, ← iQ, Record.itemLen, hp']
      have iZ : Record.itemLen Cat (r.clearVertex x) z₀ = mz := by
        simp [hmz, Record.itemLen, hp', PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, itemWordS]
      have hpair : (nR - 1 - q, p) ∈ Record.readoutPairs Cat (r.clearVertex x) P' (d' + 1) 0 := by
        rw [readoutPairs_absorb Cat _ hn₁' hn₂', iQ, iD, iZ]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨nR - 1 - q, List.mem_range.mpr (by omega), ?_⟩)
        simp only [Prod.mk.injEq, true_and]
        rw [hpo, hpA]; omega
      have hmem : (κ, P', d' + 1) ∈ Record.readoutItems (r.clearVertex x) := by
        exact clearVertex_readout_mem hd hs.hub_lt he
      have j : Record.WJoin Cat K (r.clearVertex x) (.side κ 2 (nR - 1 - q)) (.side κ 2 p) :=
        ⟨rfl, .inr ⟨P', d' + 1, hmem, rfl, rfl, hpair⟩⟩
      have l := caseL (nR - 1 - q) (by rw [hChe, patomsFlen_append, patomsFlen_append, hLl]; omega)
        (fun P'' S'' hc => by
          obtain ⟨A'', ⟨hA'', -⟩, -⟩ := hubTok_cupA (P := P'') (S := S'') htok hc
          refine ⟨A'', hA'', ?_⟩
          have := (List.append_inj' (hCh.symm.trans hA'') rfl).1
          rw [← this, hpA]; omega) hbm
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ j)) l
    · -- a near item: no first half of a cup
      exfalso
      exact RTree.ptoks_near_noA [] [] [] none (r.cvTree x) r.cvState ⟨by simp, by simp⟩ κ P' _ htok P S
        (by rw [hA]; simp)
    · -- a far item: through the sides of the crossing to its near side
      have hfar : (⟨κ, some true, P'⟩ : RItem) ∈ ch.flatMap RTree.ritems :=
        (hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩
      obtain ⟨Lc, hL⟩ := (hubTok_item_iff K hs hS hd).mp (chain_far_near K hs hS hd hfar)
      obtain ⟨pre₂, mid, post₂, Rc₂, e₂⟩ := hubTok_nearFar κ P' Lc hL
      have e₂' : r.hubTok x = (pre₂ ++ (CTok.item ⟨κ, some false, P'⟩, Lc) :: mid) ++
          (CTok.item ⟨κ, some true, P'⟩, Rc₂) :: post₂ := by simp [e₂]
      obtain ⟨hpre, -, -⟩ := hubTok_pos_unique hs hS hd e e₂'
      have hlt : pre₂.length < n := by rw [← hn, hpre]; simp
      obtain ⟨S', Rc, hR, hctx, wS', -⟩ := (hubTok_pairs Cat hs hS hd).1 κ P' Lc hL
      have hRc : Rc = Ch := cvChunk_inj K hs hS hd hR htok
      obtain ⟨hLl, hRl, hLb, hRb⟩ := hctx
      set nR := atomsFlen Cat ws S' with hnR
      have hpR : p < nR := by rw [← hRl, hRc]; exact hp
      obtain ⟨a₁, b₁, h1, h2, hrel⟩ := hRb (nR - 1 - p) (by omega)
      rw [show nR - 1 - (nR - 1 - p) = p by omega, hRc, ha] at h2
      simp only [Option.some.injEq] at h2
      subst h2
      have ha₁ := oldRel_near hrel hnear
      subst ha₁
      have hLm : backL Cat ws Lc (nR - 1 - p) = some a₁ := by rw [hLb _ (by omega), h1]
      have l₁ := IH pre₂.length hlt pre₂ ⟨κ, some false, P'⟩ Lc (mid ++ (CTok.item ⟨κ, some true, P'⟩, Rc₂) :: post₂)
        (by rw [e₂]; simp) rfl (nR - 1 - p) (by rw [hLl]; omega) a₁ hLm
      have hIL : Record.itemLen Cat (r.clearVertex x) P' = nR := by
        rw [hnR, Record.itemLen, Record.clearVertex_program hd, atomsFlen, wS', flatW_dualWord_length]
      have j := cvNew_cross_join Cat K hs hS hd hL (k := nR - 1 - p) (by rw [hIL]; omega)
      rw [hIL, show nR - 1 - (nR - 1 - p) = p by omega] at j
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ j)) l₁

end Hub

end SymPlGH.Paper.Section14Record
