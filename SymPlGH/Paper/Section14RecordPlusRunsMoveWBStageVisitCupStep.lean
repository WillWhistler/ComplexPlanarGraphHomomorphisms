module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitCupOne
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPieceCovers
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb

/-!
# One cup of the visit with its crossing (Lemma 14.40)

In the visit of the unshaded bigon (Theorem 14.10, `The diagram`) every cup of the string `T` of `Q` is placed in
the content of a face by the operation of the visit (`Record.cupFace`). Follow it on a record `s` that has the program
and the expressions of a record `R` extending the operation and whose face `fa` holds the content before the cup and
reads `Pre Rest`, the cup going at the letters of `Pre`. Let the far side `b` of a crossing `κ` by the node `P` of the
cup, with the direct passage, be read in a face `fW`. Then the cup is a placed cup with its crossing
(`Record.cupWrap`, `Record.cupOne`): `b` moves to the cup, followed by the near side of a new crossing `K₀` by `P`,
and the far side of `K₀` takes the place of `b`. The data of the subdivision are those of the operation
(`Record.visitCup_split`) and the occurrences in the port of the cup are those of `b`
(`Record.pieces_coverC`, `Record.pieces_movedCup`). So the cup keeps the runs of the diagram and the facts of the row,
whether `b` is read in another face (`Record.visitCupTwo`) or in `fa` itself (`Record.visitCupSame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The keys of the trees name their nodes**: two crossings or readout leaves with one key have one node. -/
def Record.KeyNode (s : Record) : Prop :=
  ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems s ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems s) →
    ((κ, p') ∈ Record.crossingItems s ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems s) → p = p'

/-! ## The cut of the content -/

section Split

variable {s R pr : Record} {fa Q pos : ℕ} {Pre Rest : List RItem}

/-- **The content of the face of the cup, cut at the cup**: its target items are cut into the items of `Pre` and of
`Rest`, and the content after the cup has the cup placed at the cut. -/
theorem Record.visitCup_split (F : Record.WrapFacts Cat K s) (hWL : Cat.WordsListed s.program)
    (hOW : Cat.OldWords s.program) (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found fa) (hfaP : fa < pr.faces.length)
    (hR : (pr.cupFace Q fa pos).Extends R) (hc : Record.faceContent s fa = pr.contentOf fa)
    (hfa : fa < s.faces.length) (hrA : Record.faceReading (s.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hpos : pos = (Pre.flatMap s.itemWord).length) :
    ∃ c₁ c₂ : List Item, s.exprLegs K (Record.faceContent s fa) = some ([], c₁ ++ c₂) ∧
      itemsWord s.program c₁ = Pre.flatMap s.itemWord ∧ itemsWord s.program c₂ = Rest.flatMap s.itemWord ∧
      Cat.pLen s.program (Cat.ports s.program c₁) = (Record.itemSlots Cat s Pre).length ∧
      s.exprLegs K ((pr.cupFace Q fa pos).contentOf fa) =
        some ([], c₁ ++ fwdItems [Q] ++ dualRevItems [Q] ++ c₂) ∧
      Record.nodeTagged Cat K s ((pr.cupFace Q fa pos).contentOf fa) =
        Cat.chainE s.program (Record.nodeTagged Cat K s (Record.faceContent s fa))
          (Cat.cupDatas s.program (c₁, c₂) [Q] [Q].length) := by
  obtain ⟨t, ht, hw⟩ := F.words fa hfa
  rw [hrA] at hw
  obtain ⟨x, hx⟩ := Record.plusAt_some hWL hOW F.typed F.covered ht
  obtain ⟨hcon, hex⟩ := Record.cupFace_node hFd hfaP Q pos
  have hexR := Extends.getElem?_mg hR hex
  rw [← he, ← hc] at hexR
  have hlt : Record.faceContent s fa < pr.exprs.length + 1 := by
    rw [hc]; have := Record.found_lt hpn hFd; omega
  obtain ⟨c₁, c₂, hsp, hlg, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) F.typed hexR hlt hx ht
  have hin : ∀ it ∈ t, it.InProgram s.program := by
    obtain ⟨src', tgt', hlg', -, -, hon⟩ := F.typed _ (Record.exprLegs_lt ht)
    rw [ht] at hlg'
    cases hlg'
    exact fun it hit => hon it (List.mem_append_right _ hit)
  rw [hpos] at hsp
  obtain ⟨e, w₁, w₂, l₁, -⟩ := split_reading (Cat := Cat) s hin hw hsp
  rw [← hcon] at hlg hpl
  refine ⟨c₁, c₂, by rw [ht, e], w₁, w₂, l₁, ?_, ?_⟩
  · rw [hlg]; simp [fwdItems, dualRevItems, List.append_assoc]
  · have e1 : Record.nodeTagged Cat K s ((pr.cupFace Q fa pos).contentOf fa) =
        (Record.plusAt Cat (Cat.legTag s.program) K s ((pr.cupFace Q fa pos).contentOf fa)).getD
          (.identity (Cat.emptyAddr s.program, false)) := rfl
    have e2 : Record.nodeTagged Cat K s (Record.faceContent s fa) = x := by
      show (Record.plusAt Cat (Cat.legTag s.program) K s (Record.faceContent s fa)).getD _ = x
      rw [hx]; rfl
    rw [e1, hpl, e2]
    simp [PlusCatalogue.cupDatas, PlusCatalogue.cupData, PlusCatalogue.chainE, fwdItems, dualRevItems]

end Split

/-! ## The occurrences in the port of the cup -/

section Port

variable {s : Record} {fW κ Q : ℕ} {Pw Qw : List RItem}

theorem Record.visitCup_slotsLen (s : Record) (κ Q : ℕ) :
    (Record.itemSlots Cat s [⟨κ, some true, Q⟩]).length = Record.itemLen Cat s Q := by
  simp [Record.itemSlots]

/-- **The port of the cup is covered by the moved far side.** -/
theorem Record.visitCup_coverC (hF : Cat.FlatCat) (F : Record.WrapFacts Cat K s)
    (hrW : Record.faceReading (s.faces.getD fW ([], [], 0)) = Pw ++ [⟨κ, some true, Q⟩] ++ Qw)
    (hinv : (Record.crossingInvs s).lookup κ = some false) (hcr : (κ, Q) ∈ Record.crossingItems s)
    (hQ : Q < s.program.length) :
    ∀ q, q + (fun _ => 0) q < s.program.length →
      Record.PortCoverB Cat K s s.program q (Cat.ports s.program (fwdItems [Q]))
        (Record.movedS Cat s fW (Record.itemSlots Cat s Pw).length (Record.itemLen Cat s Q))
        (Record.movedT Cat K s fW (Record.itemSlots Cat s Pw).length (Record.itemLen Cat s Q)) := by
  intro q hq
  have h := Record.pieces_coverC (Cat := Cat) (K := K) (r := s) (fW := fW) (Pw := Pw) (Mv := [⟨κ, some true, Q⟩])
    (Qw := Qw) (pn := [Q]) hF F.backward rfl
    (fun j hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      left
      refine ⟨rfl, ?_⟩
      show Record.sideDual s κ farSide = false
      unfold Record.sideDual; rw [hinv]; rfl)
    (fun it hit => by rw [List.mem_singleton.mp hit]; exact hQ)
    hrW
    (fun it hit => by
      rw [List.mem_singleton.mp hit]
      exact ⟨fun b _ => hcr, fun h => by cases h⟩)
    (by simpa using hq) (fun j hj hne => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0; exact absurd rfl hne)
    (Record.movedT Cat K s fW (Record.itemSlots Cat s Pw).length (Record.itemLen Cat s Q))
  rwa [Record.visitCup_slotsLen] at h

/-- **A side read at the moved far side is read at the port of the cup.** -/
theorem Record.visitCup_movedCup (hF : Cat.FlatCat) (F : Record.WrapFacts Cat K s) (hkey : s.KeyNode)
    {fW' : ℕ} (hfW : fW' < s.faces.length)
    (hrW : Record.faceReading (s.faces.getD fW' ([], [], 0)) = Pw ++ [⟨κ, some true, Q⟩] ++ Qw)
    (hinv : (Record.crossingInvs s).lookup κ = some false) (hcr : (κ, Q) ∈ Record.crossingItems s)
    (hQ : Q < s.program.length) :
    ∀ q < s.program.length, 0 < Record.itemLen Cat s q → ∀ κ' c sd (m : ℕ → ℕ),
      Record.SideOcc Cat s q κ' c sd →
      (∀ p < Record.itemLen Cat s q,
        (Record.movedS Cat s fW' (Record.itemSlots Cat s Pw).length (Record.itemLen Cat s Q))[m p]? =
          some (κ', c, occPos (Record.itemLen Cat s q) sd p)) →
      ∃ L₀ w R₀ kd', Cat.ports s.program (fwdItems [Q]) = L₀ ++ w :: R₀ ∧
        kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w ∧
        ∀ p < Record.itemLen Cat s q, Cat.pLen s.program L₀ + Cat.occPos s.program (Cat.flatAddr s.program q) kd' p =
          m p := by
  intro q hq hpos κ' c sd m hso hm
  have hnd : ((Pw ++ [(⟨κ, some true, Q⟩ : RItem)] ++ Qw).map RItem.vacPair).Nodup := by
    rw [← hrW]; exact faceReading_nodup_of_keyed F.keyed hfW
  refine Record.pieces_movedCup (Cat := Cat) (r := s) (fW := fW') (Pw := Pw) (Mv := [⟨κ, some true, Q⟩])
    (Qw := Qw) (pn := [Q]) hF F.backward rfl
    (fun j hj => by
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      left
      refine ⟨rfl, ?_⟩
      show Record.sideDual s κ farSide = false
      unfold Record.sideDual; rw [hinv]; rfl)
    (fun it hit => by rw [List.mem_singleton.mp hit]; exact hQ)
    hrW hnd (fun h₁ h₂ => hkey h₁ h₂)
    (fun it hit => by
      rw [List.mem_singleton.mp hit]
      exact ⟨fun b _ => hcr, fun h => by cases h⟩)
    (fun j hj j' hj' hne => by
      have hj0 : j' = 0 := by simpa using hj'
      subst hj0; exact absurd rfl hne) hq hpos m hso ?_
  intro p hp
  rw [Record.visitCup_slotsLen]
  exact hm p hp

theorem Record.visitCup_ycatL (s : Record) (Q : ℕ) :
    ∀ q < s.program.length, ∀ L₀ w R₀ kd', Cat.ports s.program (fwdItems [Q]) = L₀ ++ w :: R₀ →
      kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w →
      (Cat.pLen s.program L₀ + kd'.1, kd'.2) ∈
        portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program Q, false) := by
  intro q _ L₀ w R₀ kd' hW hk
  have hW' : [(Cat.flatAddr s.program Q, false)] = L₀ ++ w :: R₀ := by
    simpa [PlusCatalogue.ports, PlusCatalogue.itemPorts, fwdItems] using hW
  rcases L₀ with _ | ⟨a, L₀⟩
  · simp only [List.nil_append, List.cons.injEq] at hW'
    obtain ⟨rfl, -⟩ := hW'
    simpa [PlusCatalogue.pLen] using hk
  · simp at hW'

theorem Record.visitCup_ycatR (s : Record) (Q : ℕ) :
    ∀ q, q + (fun _ => 0) q < s.program.length → ∀ kd ∈ portOccs (Cat.plusProgram s.program)
        (Cat.flatAddr s.program q) (Cat.flatAddr s.program Q, false),
      ∃ L₀ w R₀ kd', Cat.ports s.program (fwdItems [Q]) = L₀ ++ w :: R₀ ∧
        kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w ∧
        kd = (Cat.pLen s.program L₀ + kd'.1, kd'.2) := by
  intro q _ kd hk
  refine ⟨[], (Cat.flatAddr s.program Q, false), [], kd, ?_, hk, by simp [PlusCatalogue.pLen]⟩
  simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, fwdItems]

end Port

/-! ## The step -/

section Step

variable {s R pr : Record} {fa fW κ K₀ Q pos : ℕ} {Pre Rest Pw Qw : List RItem}

theorem Record.itemWord_far_of_lookup (s : Record) {κ Q : ℕ} (hinv : (Record.crossingInvs s).lookup κ = some false) :
    s.itemWord ⟨κ, some true, Q⟩ = s.program.word Q := by
  have h := Record.passOf_eq_lookup s κ
  unfold Record.passOf at h
  unfold Record.itemWord
  rw [h, hinv]; rfl

theorem Record.visitCup_itemLen (s : Record) {Q : ℕ} (hQ : Q < s.program.length) :
    Record.itemLen Cat s Q = Cat.pLen s.program (Cat.ports s.program (fwdItems [Q])) := by
  rw [itemLen_eq_qLen hQ]
  simp [PlusCatalogue.pLen, PlusCatalogue.ports, PlusCatalogue.itemPorts, fwdItems, plen_eq]

theorem Record.oldLetter_lt (s : Record) :
    ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → q + (fun _ => 0) q < s.program.length := by
  rintro q ⟨c, o, h⟩
  by_contra hq
  rw [List.getD_eq_default _ _ (by simp only at hq; omega)] at h
  cases h

/-- The keys of the trees still name their nodes after a crossing with a fresh key. -/
theorem Record.KeyNode.fresh {s s' : Record} {K₀ Q : ℕ} (h : s.KeyNode)
    (hcross : ∀ x, x ∈ Record.crossingItems s' ↔ x = (K₀, Q) ∨ x ∈ Record.crossingItems s)
    (hreads : Record.readoutItems s' = Record.readoutItems s) (hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems s)
    (hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems s) : s'.KeyNode := by
  intro κ p p' h₁ h₂
  rw [hreads] at h₁ h₂
  by_cases hκ : κ = K₀
  · subst hκ
    have g : ∀ {p : ℕ}, ((κ, p) ∈ Record.crossingItems s' ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems s) → p = Q := by
      intro p hp
      rcases hp with hp | ⟨e, hp⟩
      · rcases (hcross _).mp hp with hp | hp
        · exact (Prod.mk.inj hp).2
        · exact absurd hp (hcrK p)
      · exact absurd hp (hrdK p e)
    rw [g h₁, g h₂]
  · have g : ∀ {p : ℕ}, ((κ, p) ∈ Record.crossingItems s' ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems s) →
        ((κ, p) ∈ Record.crossingItems s ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems s) := by
      intro p hp
      rcases hp with hp | hp
      · rcases (hcross _).mp hp with hp | hp
        · exact absurd (Prod.mk.inj hp).1 hκ
        · exact .inl hp
      · exact .inr hp
    exact h (g h₁) (g h₂)

/-- The nodes of the items stay when the new crossing is by a node of a crossing already present. -/
theorem Record.itemNodes_fresh {s s' : Record} {K₀ Q κ : ℕ} {new : List RItem}
    (hall : s'.allItems.Perm (s.allItems ++ new)) (hnew : ∀ it ∈ new, it.node = Q)
    (hcross : ∀ x, x ∈ Record.crossingItems s' ↔ x = (K₀, Q) ∨ x ∈ Record.crossingItems s)
    (hreads : Record.readoutItems s' = Record.readoutItems s) (hcr : (κ, Q) ∈ Record.crossingItems s) (p : ℕ) :
    p ∈ Record.itemNodes s' ↔ p ∈ Record.itemNodes s := by
  rw [mem_itemNodes, mem_itemNodes, hreads]
  have hQ : ∃ κ, (κ, Q) ∈ Record.crossingItems s := ⟨κ, hcr⟩
  constructor
  · rintro (h | ⟨κ', h⟩ | h)
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp (hall.subset hit) with h' | h'
      · exact .inl (List.mem_map_of_mem h')
      · rw [hnew it h']; exact .inr (.inl hQ)
    · rcases (hcross _).mp h with h | h
      · rw [(Prod.mk.inj h).2]; exact .inr (.inl hQ)
      · exact .inr (.inl ⟨κ', h⟩)
    · exact .inr (.inr h)
  · rintro (h | ⟨κ', h⟩ | h)
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h
      exact .inl (List.mem_map_of_mem (hall.symm.subset (List.mem_append_left _ hit)))
    · exact .inr (.inl ⟨κ', (hcross _).mpr (.inr h)⟩)
    · exact .inr (.inr h)

/-- **A cup of the visit whose moved far side is read in another face** keeps the runs of the diagram and the facts
of the row. -/
theorem Record.visitCupTwo (F : Record.WrapFacts Cat K s) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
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
      (Pw ++ [⟨K₀, some true, Q⟩] ++ Qw) ((pr.cupFace Q fa pos).contentOf fa) K₀ Q).KeyNode := by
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
    Record.cupWrap_facts F hK hWL hOW Hy hlegs' w₁ w₂ hpnw (by simp [hfar]), ?_⟩
  exact hkey.fresh (fun x => by rw [hcross]) hreads hcrK hrdK

/-- **A cup of the visit whose moved far side is read in its own face** keeps the runs of the diagram and the facts
of the row. -/
theorem Record.visitCupSame {Rn : List RItem} (F : Record.WrapFacts Cat K s) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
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
    (s.cupOne fa Rn ((pr.cupFace Q fa pos).contentOf fa) K₀ Q).KeyNode := by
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
    Record.cupOne_facts F hK hWL hOW Hy hlegs' w₁ w₂ hpnw (by simp [hfar]), ?_⟩
  exact hkey.fresh (fun x => by rw [hcross]) hreads hcrK hrdK

end Step

/-! ## The step on the readings -/

section Rep

/-- Two items of two faces with one key and side are in one face. -/
theorem face_eq_of_keyed {s : Record} (hk : (s.allItems.map RItem.vacPair).Nodup) {k l : ℕ}
    (hkl : k < s.faces.length) (hll : l < s.faces.length) {x : RItem}
    (hx : x ∈ Record.faceReading (s.faces.getD k ([], [], 0))) (hy : x ∈ Record.faceReading (s.faces.getD l ([], [], 0))) :
    k = l := by
  rw [allItems_pairs_eq] at hk
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hk).2
  rw [List.getD_eq_getElem _ _ hkl] at hx
  rw [List.getD_eq_getElem _ _ hll] at hy
  have hx' : x.vacPair ∈ s.faces[k].2.1.flatten.map RItem.vacPair :=
    List.mem_map_of_mem ((faceReading_mem_iff _ _).mp hx)
  have hy' : x.vacPair ∈ s.faces[l].2.1.flatten.map RItem.vacPair :=
    List.mem_map_of_mem ((faceReading_mem_iff _ _).mp hy)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp k l hkl hll hlt hx' hy'
  · exact hp l k hll hkl hlt hy' hx'

open Classical in
theorem map_rep_of_not_mem {b b' : RItem} : ∀ (l : List RItem), b ∉ l → l.map (fun x => if x = b then b' else x) = l
  | [], _ => rfl
  | x :: l, h => by
    have hx : x ≠ b := fun e => h (e ▸ List.mem_cons_self)
    simp only [List.map_cons, if_neg hx, map_rep_of_not_mem l (fun hb => h (List.mem_cons_of_mem _ hb))]

theorem not_mem_of_nodup_mid {b : RItem} {Pw Qw : List RItem} (h : ((Pw ++ [b] ++ Qw).map RItem.vacPair).Nodup) :
    b ∉ Pw ∧ b ∉ Qw := by
  have h' : (Pw ++ [b] ++ Qw).Nodup := List.Nodup.of_map _ h
  rw [List.append_assoc] at h'
  have h1 := List.nodup_append.mp h'
  have h2 := List.nodup_append.mp h1.2.1
  refine ⟨fun hb => h1.2.2 b hb b (by simp) rfl, fun hb => h2.2.2 b (by simp) b hb rfl⟩

theorem Record.cupWrap_invs_mem (r : Record) (fa fW : ℕ) (Ra Rw : List RItem) (c' K₀ Y κ : ℕ) :
    κ ∈ (Record.crossingInvs (r.cupWrap fa fW Ra Rw c' K₀ Y)).map Prod.fst ↔
      κ = K₀ ∨ κ ∈ (Record.crossingInvs r).map Prod.fst := by
  rw [Record.cupWrap_invs, Record.crossingInvs_split]
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
  tauto

variable {s R pr : Record} {fa κ K₀ Q pos : ℕ} {Pre Rest : List RItem}

open Classical in
/-- **A cup of the visit on the readings** (see the head of the file): a row of operations keeping the runs of the
diagram and the facts of the row to a record with the same program, expressions, forms and stretches and the new
crossing `K₀` by `Q` as a tree of its own, whose face `fa` reads `Pre b K₀⁻ Rest` with the far side of `K₀` in place of
`b` and holds the content after the cup, every other face reading as before with the far side of `K₀` in place of
`b` and holding its content. -/
theorem Record.visitCup_rep (F : Record.WrapFacts Cat K s) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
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
    ∃ s' : Record, Record.RunLink Cat K s s' ∧ Record.WrapFacts Cat K s' ∧ s'.KeyNode ∧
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
    obtain ⟨hl, hF', hk'⟩ := Record.visitCupSame (Rn := Rn) F hK hF hWL hOW hkey hp he hpn hFd hfaP hR hc hfW hrW row
      hpos hinv hcr hQ hcrK hrdK hitK hinvK
    refine ⟨_, hl, hF', hk', rfl, rfl, rfl, rfl, rfl, Record.cupOne_faces_length _ _ _ _ _ _ hfW,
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
    obtain ⟨hl, hF', hk'⟩ := Record.visitCupTwo F hK hF hWL hOW hkey hp he hpn hFd hfaP hR hc hfa hfW (Ne.symm hW) hrA
      hrW hpos hinv hcr hQ hcrK hrdK hitK hinvK
    refine ⟨_, hl, hF', hk', rfl, rfl, rfl, rfl, rfl, Record.cupWrap_faces_length _ _ _ _ _ _ _ _ hfa hfW, ?_,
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
