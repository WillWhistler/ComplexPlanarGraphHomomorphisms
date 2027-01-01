module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitCupStep
public import SymPlGH.Paper.Section14RecordWiringSeriesWrap
public import SymPlGH.Paper.Section14RecordWiringSeriesOccs

/-!
# The cups of the visit send the old occurrences back (Lemma 14.39 (b))

A cup of the visit is a placed cup with its crossing, in another face (`Record.cupWrap`) or in the face of its
moved items (`Record.cupOne`); both are transfers of runs whose old nodes are all nodes of the program. So every
occurrence of an old node after the cup has an occurrence of the same letter before it (`Record.cupOne_oldOccBack`,
`Record.visitCupTwoOcc`, `Record.visitCupSameOcc`, `Record.visitCup_repOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section One

variable {r : Record} {f : ℕ} {Pre Rest Pw Mv Qw Rn : List RItem} {c' K₀ Y : ℕ} {s : List Item × List Item}
  {pn : List ℕ} {delay : ℕ → ℕ}

/-- **A cup placed in the face of its moved items sends the old occurrences back**, the nodes below `N` being old
for it. -/
theorem Record.cupOne_oldOccBack (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupOneHyps Cat K r f Pre Rest Pw Mv Qw Rn c' K₀ Y s pn delay) (hr : PlusRunInvW Cat K r)
    {N : ℕ} (hold : ∀ q < N, q + delay q < r.program.length) :
    Record.OldOccBack Cat K N r (r.cupOne f Rn c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupOne_data F hK hWL hOW Hy
  have O := C.cupOcc H
  exact (H.runTransfer hr (Old := fun q => q + delay q < r.program.length)
    (C.chains H O hr) (fun q hq => Hy.oldLetter q hq) (fun q hq _ => by omega)
    (fun q _ => rfl) (fun q hq => C.shared q (by omega)) (fun q hq => O.leafOcc H q (by omega) hq)).oldOccBack hold

end One

section Step

variable {s R pr : Record} {fa fW κ K₀ Q pos : ℕ} {Pre Rest Pw Qw : List RItem}

theorem Record.visitCupTwoOcc (F : Record.WrapFacts Cat K s) (hr : PlusRunInvW Cat K s) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hkey : s.KeyNode)
    (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found fa) (hfaP : fa < pr.faces.length)
    (hR : (pr.cupFace Q fa pos).Extends R) (hc : Record.faceContent s fa = pr.contentOf fa)
    (hfa : fa < s.faces.length) (hfW : fW < s.faces.length) (hne : fa ≠ fW)
    (hrA : Record.faceReading (s.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hrW : Record.faceReading (s.faces.getD fW ([], [], 0)) = Pw ++ [⟨κ, some true, Q⟩] ++ Qw)
    (hpos : pos = (Pre.flatMap s.itemWord).length)
    (hinv : (Record.crossingInvs s).lookup κ = some false) (hcr : (κ, Q) ∈ Record.crossingItems s)
    (hQ : Q < s.program.length)
    (hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems s) (hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems s)
    (hitK : ∀ it ∈ s.allItems, it.key ≠ K₀) (hinvK : K₀ ∉ (Record.crossingInvs s).map Prod.fst) :
    Record.RunLink Cat K s (s.cupWrap fa fW (Pre ++ [⟨κ, some true, Q⟩] ++ [⟨K₀, some false, Q⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q) ∧
    Record.WrapFacts Cat K (s.cupWrap fa fW (Pre ++ [⟨κ, some true, Q⟩] ++ [⟨K₀, some false, Q⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q) ∧
    (s.cupWrap fa fW (Pre ++ [⟨κ, some true, Q⟩] ++ [⟨K₀, some false, Q⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q).KeyNode ∧
    ∀ N ≤ s.program.length, Record.OccBack Cat K N s (s.cupWrap fa fW (Pre ++ [⟨κ, some true, Q⟩] ++ [⟨K₀, some false, Q⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q) := by
  obtain ⟨c₁, c₂, hlegs, w₁, w₂, l₁, hlegs', htag⟩ :=
    Record.visitCup_split (Cat := Cat) F hWL hOW hp he hpn hFd hfaP hR hc hfa hrA hpos
  have hcross := Record.cupWrap_cross s fa fW (Pre ++ [⟨κ, some true, Q⟩] ++ [⟨K₀, some false, Q⟩] ++ Rest)
    (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q
  have hreads := Record.cupWrap_reads s fa fW (Pre ++ [⟨κ, some true, Q⟩] ++ [⟨K₀, some false, Q⟩] ++ Rest)
    (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q
  have hall := Record.cupWrap_allItems (K₀ := K₀) (Y := Q) (c' := (pr.cupFace Q fa pos).contentOf fa) hne hfa hfW
    (Pre := Pre) (Rest := Rest) (Pw := Pw) (Mv := [⟨κ, some true, Q⟩]) (Qw := Qw) hrA hrW
  have Hy : Record.CupWrapHyps Cat K s fa fW Pre Rest Pw [⟨κ, some true, Q⟩] Qw ((pr.cupFace Q fa pos).contentOf fa)
      K₀ Q (c₁, c₂) [Q] (fun _ => 0) :=
    { hne := hne
      hfa := hfa
      hfW := hfW
      hrA := hrA
      hrW := hrW
      hlegs := hlegs
      hA := l₁
      htag := htag
      hY := hQ
      hLY := Record.visitCup_itemLen s hQ
      hLM := Record.visitCup_slotsLen s κ Q
      hcrK := hcrK
      hrdK := hrdK
      hitK := hitK
      hinvK := hinvK
      coverC := Record.visitCup_coverC hF F hrW hinv hcr hQ
      movedCup := Record.visitCup_movedCup hF F hkey hfW hrW hinv hcr hQ
      ycatL := Record.visitCup_ycatL s Q
      ycatR := Record.visitCup_ycatR s Q
      hshared := fun q _ => by
        refine sharedLeaf_congr ?_ ?_
          (Record.itemNodes_fresh (new := [⟨K₀, some false, Q⟩, ⟨K₀, some true, Q⟩]) hall (fun it hit => by
            rcases List.mem_cons.mp hit with rfl | hit
            · rfl
            rcases List.mem_cons.mp hit with rfl | hit
            · rfl
            cases hit) hcross hreads hcr) q <;> rfl
      oldLetter := Record.oldLetter_lt s
      newO := fun _ _ q h₁ h₂ => absurd h₂ (by omega)
      newW := fun q h₁ h₂ => absurd h₂ (by omega)
      newSide := fun q h₁ h₂ => absurd h₂ (by omega)
      newY := fun q h₁ h₂ => absurd h₂ (by omega) }
  have hfar := Record.itemWord_far_of_lookup s (Q := Q) hinv
  have hpnw : itemsWord s.program (fwdItems [Q]) = [⟨κ, some true, Q⟩].flatMap s.itemWord := by
    simp [itemsWord, fwdItems, hfar, Item.word]
  refine ⟨Record.cupWrap_link F hK hWL hOW Hy,
    Record.cupWrap_facts F hK hWL hOW Hy hlegs' w₁ w₂ hpnw (by simp [hfar]), ?_, fun N hN => (Record.cupWrap_oldOccBack F hK hWL hOW Hy hr fun q hq => by simp; omega).1⟩
  exact hkey.fresh (fun x => by rw [hcross]) hreads hcrK hrdK
theorem Record.visitCupSameOcc {Rn : List RItem} (F : Record.WrapFacts Cat K s) (hr : PlusRunInvW Cat K s) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hkey : s.KeyNode)
    (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found fa) (hfaP : fa < pr.faces.length)
    (hR : (pr.cupFace Q fa pos).Extends R) (hc : Record.faceContent s fa = pr.contentOf fa)
    (hfa : fa < s.faces.length)
    (hrW : Record.faceReading (s.faces.getD fa ([], [], 0)) = Pw ++ [⟨κ, some true, Q⟩] ++ Qw)
    (row : CupOneRow Pre Rest Pw [⟨κ, some true, Q⟩] Qw Rn K₀ Q)
    (hpos : pos = (Pre.flatMap s.itemWord).length)
    (hinv : (Record.crossingInvs s).lookup κ = some false) (hcr : (κ, Q) ∈ Record.crossingItems s)
    (hQ : Q < s.program.length)
    (hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems s) (hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems s)
    (hitK : ∀ it ∈ s.allItems, it.key ≠ K₀) (hinvK : K₀ ∉ (Record.crossingInvs s).map Prod.fst) :
    Record.RunLink Cat K s (s.cupOne fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q) ∧
    Record.WrapFacts Cat K (s.cupOne fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q) ∧
    (s.cupOne fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q).KeyNode ∧
    ∀ N ≤ s.program.length, Record.OccBack Cat K N s (s.cupOne fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q) := by
  have hrA : Record.faceReading (s.faces.getD fa ([], [], 0)) = Pre ++ Rest := by rw [hrW, row.reading]
  obtain ⟨c₁, c₂, hlegs, w₁, w₂, l₁, hlegs', htag⟩ :=
    Record.visitCup_split (Cat := Cat) F hWL hOW hp he hpn hFd hfaP hR hc hfa hrA hpos
  have hcross := Record.cupOne_cross s fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q
  have hreads := Record.cupOne_reads s fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q
  have hall := Record.cupOne_allItems (c' := (pr.cupFace Q fa pos).contentOf fa) hfa hrW row
  have Hy : Record.CupOneHyps Cat K s fa Pre Rest Pw [⟨κ, some true, Q⟩] Qw Rn ((pr.cupFace Q fa pos).contentOf fa)
      K₀ Q (c₁, c₂) [Q] (fun _ => 0) :=
    { hf := hfa
      hrW := hrW
      row := row
      hlegs := hlegs
      hA := l₁
      htag := htag
      hY := hQ
      hLY := Record.visitCup_itemLen s hQ
      hLM := Record.visitCup_slotsLen s κ Q
      hcrK := hcrK
      hrdK := hrdK
      hitK := hitK
      hinvK := hinvK
      coverC := Record.visitCup_coverC hF F hrW hinv hcr hQ
      movedCup := Record.visitCup_movedCup hF F hkey hfa hrW hinv hcr hQ
      ycatL := Record.visitCup_ycatL s Q
      ycatR := Record.visitCup_ycatR s Q
      hshared := fun q _ => by
        refine sharedLeaf_congr ?_ ?_
          (Record.itemNodes_fresh (new := [⟨K₀, some false, Q⟩, ⟨K₀, some true, Q⟩]) hall (fun it hit => by
            rcases List.mem_cons.mp hit with rfl | hit
            · rfl
            rcases List.mem_cons.mp hit with rfl | hit
            · rfl
            cases hit) hcross hreads hcr) q <;> rfl
      oldLetter := Record.oldLetter_lt s
      newO := fun _ _ q h₁ h₂ => absurd h₂ (by omega)
      newW := fun q h₁ h₂ => absurd h₂ (by omega)
      newSide := fun q h₁ h₂ => absurd h₂ (by omega)
      newY := fun q h₁ h₂ => absurd h₂ (by omega) }
  have hfar := Record.itemWord_far_of_lookup s (Q := Q) hinv
  have hpnw : itemsWord s.program (fwdItems [Q]) = [⟨κ, some true, Q⟩].flatMap s.itemWord := by
    simp [itemsWord, fwdItems, hfar, Item.word]
  refine ⟨Record.cupOne_link F hK hWL hOW Hy,
    Record.cupOne_facts F hK hWL hOW Hy hlegs' w₁ w₂ hpnw (by simp [hfar]), ?_, fun N hN => (Record.cupOne_oldOccBack F hK hWL hOW Hy hr fun q hq => by simp; omega).1⟩
  exact hkey.fresh (fun x => by rw [hcross]) hreads hcrK hrdK
end Step

section Rep

variable {s R pr : Record} {fa κ K₀ Q pos : ℕ} {Pre Rest : List RItem}

open Classical in
/-- **A cup of the visit on the readings** (see the head of the file): a row of operations keeping the runs of the
diagram and the facts of the row to a record with the same program, expressions, forms and stretches and the new
crossing `K₀` by `Q` as a tree of its own, whose face `fa` reads `Pre b K₀⁻ Rest` with the far side of `K₀` in place of
`b` and holds the content after the cup, every other face reading as before with the far side of `K₀` in place of
`b` and holding its content. -/
theorem Record.visitCup_repOcc (F : Record.WrapFacts Cat K s) (hr : PlusRunInvW Cat K s) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hkey : s.KeyNode)
    (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found fa) (hfaP : fa < pr.faces.length)
    (hR : (pr.cupFace Q fa pos).Extends R) (hc : Record.faceContent s fa = pr.contentOf fa)
    (hfa : fa < s.faces.length) (hrA : Record.faceReading (s.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hpos : pos = (Pre.flatMap s.itemWord).length)
    (hloc : ∃ fW Pw Qw, fW < s.faces.length ∧
      Record.faceReading (s.faces.getD fW ([], [], 0)) = Pw ++ [⟨κ, some true, Q⟩] ++ Qw)
    (hinv : (Record.crossingInvs s).lookup κ = some false) (hcr : (κ, Q) ∈ Record.crossingItems s)
    (hQ : Q < s.program.length)
    (hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems s) (hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems s)
    (hitK : ∀ it ∈ s.allItems, it.key ≠ K₀) (hinvK : K₀ ∉ (Record.crossingInvs s).map Prod.fst) :
    ∃ s' : Record, Record.RunLink Cat K s s' ∧ (∀ N ≤ s.program.length, Record.OccBack Cat K N s s') ∧
      Record.WrapFacts Cat K s' ∧ s'.KeyNode ∧
      s'.program = s.program ∧ s'.exprs = s.exprs ∧ s'.forms = s.forms ∧ s'.stretches = s.stretches ∧
      s'.vertexTrees = s.vertexTrees ++ [(0, .crossing K₀ Q false (.equality .nil))] ∧
      s'.faces.length = s.faces.length ∧
      Record.faceReading (s'.faces.getD fa ([], [], 0)) =
        Pre.map (fun x => if x = ⟨κ, some true, Q⟩ then ⟨K₀, some true, Q⟩ else x) ++
          [⟨κ, some true, Q⟩, ⟨K₀, some false, Q⟩] ++
          Rest.map (fun x => if x = ⟨κ, some true, Q⟩ then ⟨K₀, some true, Q⟩ else x) ∧
      Record.faceContent s' fa = (pr.cupFace Q fa pos).contentOf fa ∧
      (∀ h, h ≠ fa → Record.faceReading (s'.faces.getD h ([], [], 0)) =
        (Record.faceReading (s.faces.getD h ([], [], 0))).map
          (fun x => if x = ⟨κ, some true, Q⟩ then ⟨K₀, some true, Q⟩ else x) ∧
        Record.faceContent s' h = Record.faceContent s h) ∧
      (∀ x, x ∈ Record.crossingItems s' ↔ x = (K₀, Q) ∨ x ∈ Record.crossingItems s) ∧
      Record.readoutItems s' = Record.readoutItems s ∧
      (∀ κ', κ' ≠ K₀ → (Record.crossingInvs s').lookup κ' = (Record.crossingInvs s).lookup κ') ∧
      (Record.crossingInvs s').lookup K₀ = some false ∧
      (∀ κ', κ' ∈ (Record.crossingInvs s').map Prod.fst ↔ κ' = K₀ ∨ κ' ∈ (Record.crossingInvs s).map Prod.fst) ∧
      s'.allItems.Perm (s.allItems ++ [⟨K₀, some false, Q⟩, ⟨K₀, some true, Q⟩]) ∧
      (∀ it : RItem, it.key ≠ K₀ → s'.itemOf it = s.itemOf it ∧ s'.itemWord it = s.itemWord it) := by
  obtain ⟨fW, Pw, Qw, hfW, hrW⟩ := hloc
  set b : RItem := ⟨κ, some true, Q⟩ with hb
  set rep : RItem → RItem := fun x => if x = b then ⟨K₀, some true, Q⟩ else x with hrep
  have hndW : ((Pw ++ [b] ++ Qw).map RItem.vacPair).Nodup := by
    rw [← hrW]; exact faceReading_nodup_of_keyed F.keyed hfW
  obtain ⟨hbPw, hbQw⟩ := not_mem_of_nodup_mid hndW
  have hbW : b ∈ Record.faceReading (s.faces.getD fW ([], [], 0)) := by rw [hrW]; simp
  have hbO : ∀ h, h ≠ fW → b ∉ Record.faceReading (s.faces.getD h ([], [], 0)) := by
    intro h hh hbh
    by_cases hl : h < s.faces.length
    · exact hh (face_eq_of_keyed F.keyed hl hfW hbh hbW)
    · rw [List.getD_eq_default _ _ (by omega)] at hbh; simp [Record.faceReading] at hbh
  have hrepW : (Pw ++ [b] ++ Qw).map rep = Pw ++ [⟨K₀, some true, Q⟩] ++ Qw := by
    simp only [List.map_append, map_rep_of_not_mem Pw hbPw, map_rep_of_not_mem Qw hbQw, hrep]
    simp
  by_cases hW : fW = fa
  · subst hW
    -- the moved side is read in the face of the cup
    rw [hrW] at hrA
    have hrows : (∃ M, Pw = Pre ++ M ∧ Rest = M ++ [b] ++ Qw) ∨ (∃ M, Pre = Pw ++ [b] ++ M ∧ Qw = M ++ Rest) := by
      rcases List.append_eq_append_iff.mp (show Pre ++ Rest = Pw ++ ([b] ++ Qw) by rw [← hrA]; simp) with
        ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · left; exact ⟨a', h1, by rw [h2]; simp⟩
      · rcases c' with _ | ⟨x, c'⟩
        · left; exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
        · simp only [List.cons_append, List.cons.injEq] at h2
          right; exact ⟨c', by rw [h1, ← h2.1]; simp, h2.2⟩
    set Rn : List RItem := Pre.map rep ++ [b, ⟨K₀, some false, Q⟩] ++ Rest.map rep with hRn
    have row : CupOneRow Pre Rest Pw [b] Qw Rn K₀ Q := by
      rcases hrows with ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩
      · have hbM : b ∉ M := fun h => hbPw (List.mem_append_right _ h)
        have hbP : b ∉ Pre := fun h => hbPw (List.mem_append_left _ h)
        left
        refine ⟨M, rfl, rfl, ?_⟩
        rw [hRn]
        have e1 : ∀ l : List RItem, b ∉ l → l.map rep = l := fun l hl => map_rep_of_not_mem l hl
        have e2 : rep b = ⟨K₀, some true, Q⟩ := by simp [hrep]
        simp only [List.map_append, e1 Pre hbP, e1 M hbM, e1 Qw hbQw, List.map_cons, List.map_nil, e2]
        simp
      · have hbM : b ∉ M := fun h => hbQw (List.mem_append_left _ h)
        have hbR : b ∉ Rest := fun h => hbQw (List.mem_append_right _ h)
        right
        refine ⟨M, rfl, rfl, ?_⟩
        rw [hRn]
        have e1 : ∀ l : List RItem, b ∉ l → l.map rep = l := fun l hl => map_rep_of_not_mem l hl
        have e2 : rep b = ⟨K₀, some true, Q⟩ := by simp [hrep]
        simp only [List.map_append, e1 Pw hbPw, e1 M hbM, e1 Rest hbR, List.map_cons, List.map_nil, e2]
        simp
    obtain ⟨hl, hF', hk', hO⟩ := Record.visitCupSameOcc (Rn := Rn) F hr hK hF hWL hOW hkey hp he hpn hFd hfaP hR hc hfW hrW row
      hpos hinv hcr hQ hcrK hrdK hitK hinvK
    refine ⟨_, hl, hO, hF', hk', rfl, rfl, rfl, rfl, rfl, Record.cupOne_faces_length _ _ _ _ _ _ hfW,
      Record.cupOne_reading_self _ _ _ _ _ _ hfW, Record.cupOne_content_self _ _ _ _ _ _ hfW, fun h hh => ⟨?_, ?_⟩,
      fun x => Record.cupOne_cross _ _ _ _ _ _ x, Record.cupOne_reads _ _ _ _ _ _,
      fun κ' h => by rw [Record.cupOne_crossingInvs]; exact Record.cupWrap_lookup_ne _ _ _ _ _ _ _ _ h,
      by rw [Record.cupOne_crossingInvs]; exact Record.cupWrap_lookup_self _ _ _ _ _ _ _ _ hinvK,
      fun κ' => by rw [Record.cupOne_crossingInvs]; exact Record.cupWrap_invs_mem _ _ _ _ _ _ _ _ κ',
      Record.cupOne_allItems hfW hrW row,
      fun it h => ⟨by unfold Record.itemOf; rw [Record.cupOne_rtrees]; exact Record.cupWrap_itemOf_ne _ _ _ _ _ _ _ _ h,
        by rw [Record.cupOne_itemWord]; exact Record.cupWrap_itemWord_ne _ _ _ _ _ _ _ _ h⟩⟩
    · rw [Record.cupOne_getD_other _ _ _ _ _ _ hfW hh, map_rep_of_not_mem _ (hbO h hh)]
    · exact Record.cupOne_content_other _ _ _ _ _ _ hfW hh
  · -- the moved side is read in another face
    have hbA : b ∉ Pre ++ Rest := by rw [← hrA]; exact hbO fa (Ne.symm hW)
    have hbP : b ∉ Pre := fun h => hbA (List.mem_append_left _ h)
    have hbR : b ∉ Rest := fun h => hbA (List.mem_append_right _ h)
    obtain ⟨hl, hF', hk', hO⟩ := Record.visitCupTwoOcc F hr hK hF hWL hOW hkey hp he hpn hFd hfaP hR hc hfa hfW (Ne.symm hW) hrA
      hrW hpos hinv hcr hQ hcrK hrdK hitK hinvK
    refine ⟨_, hl, hO, hF', hk', rfl, rfl, rfl, rfl, rfl, Record.cupWrap_faces_length _ _ _ _ _ _ _ _ hfa hfW, ?_,
      Record.cupWrap_content_A _ _ _ _ _ _ _ _ (Ne.symm hW) hfa, fun h hh => ⟨?_, ?_⟩,
      fun x => Record.cupWrap_cross _ _ _ _ _ _ _ _ x, Record.cupWrap_reads _ _ _ _ _ _ _ _,
      fun κ' h => Record.cupWrap_lookup_ne _ _ _ _ _ _ _ _ h, Record.cupWrap_lookup_self _ _ _ _ _ _ _ _ hinvK,
      fun κ' => Record.cupWrap_invs_mem _ _ _ _ _ _ _ _ κ',
      Record.cupWrap_allItems (Ne.symm hW) hfa hfW hrA hrW,
      fun it h => ⟨Record.cupWrap_itemOf_ne _ _ _ _ _ _ _ _ h, Record.cupWrap_itemWord_ne _ _ _ _ _ _ _ _ h⟩⟩
    · rw [Record.cupWrap_getD_A _ _ _ _ _ _ _ _ (Ne.symm hW) hfa, faceReading_single, map_rep_of_not_mem Pre hbP,
        map_rep_of_not_mem Rest hbR]
      simp [hb]
    · by_cases hhW : h = fW
      · subst hhW
        rw [Record.cupWrap_getD_W _ _ _ _ _ _ _ _ hfa hfW, faceReading_single, hrW, hrepW]
      · rw [Record.cupWrap_getD_O _ _ _ _ _ _ _ _ hh hhW, map_rep_of_not_mem _ (hbO h hhW)]
    · by_cases hhW : h = fW
      · subst hhW; exact Record.cupWrap_content_W _ _ _ _ _ _ _ _ hfa hfW
      · exact Record.cupWrap_content_O _ _ _ _ _ _ _ _ hh hhW

end Rep

end SymPlGH.Paper.Section14Record
