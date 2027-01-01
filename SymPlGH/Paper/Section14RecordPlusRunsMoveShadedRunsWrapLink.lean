module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapRec
public import SymPlGH.Paper.Section14RecordPlusRunsCupChainGeneric
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPieces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPorts

/-!
# A placed cup with its crossing keeps the runs of the diagram (Lemma 14.40)

Let the face `fa` of a record `r` read `Pre Rest`, with the target items of its content cut into `s` at the letters of
`Pre`, and let the face `fW` read `Pw Mv Qw`. Let `c'` be a node whose expansion is that of the content of `fa` with
the cups of the nodes `pn` placed one after the other at the cut, and let `Y` be a node whose string has as many letters
as the moved items `Mv`. The record `Record.cupWrap` reading `Pre Mv K₀⁻ Rest` at `fa` (the near side of a new crossing
`K₀` by `Y`) and `Pw K₀⁺ Qw` at `fW` (its far side) is a subdivision by cups and a crossing of `r`, with its chain and
occurrence data, when the occurrences of the nodes in the cup ports and in `Y` are those of the moved items
(`Record.cupWrap_link`). So it keeps the runs of the diagram.

The facts of a record along the row (`Record.WrapFacts`): the program backward, the expressions below it, well typed
and covered; every face with a content whose target reads the strings of its items; distinct keys and sides among all
items; the nodes of the trees in the program; the cover of the faces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **The facts of a record along the row of the runs.** -/
structure Record.WrapFacts (r : Record) : Prop where
  backward : Backward r.program
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  typed : r.WellTyped K
  covered : Record.Covered Cat K r
  words : ∀ f < r.faces.length, ∃ t, r.exprLegs K (Record.faceContent r f) = some ([], t) ∧
    itemsWord r.program t = (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap r.itemWord
  keyed : (r.allItems.map RItem.vacPair).Nodup
  crossLt : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p < r.program.length
  readLt : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → p < r.program.length
  cover : FaceCover Cat K r

/-! ## Lists of slots -/

theorem replL_mid {α : Type} (X M Z B : List α) (h : B.length = M.length) :
    replL X.length B (X ++ M ++ Z) = X ++ B ++ Z := by
  unfold replL
  have h1 : (X ++ M ++ Z).take X.length = X := by rw [List.append_assoc, List.take_left]
  have h2 : (X ++ M ++ Z).drop (X.length + M.length) = Z := by rw [← List.length_append, List.drop_left]
  rw [h, h1, h2]

theorem insL_mid {α : Type} (X Z B : List α) : insL X.length B (X ++ Z) = X ++ B ++ Z := by
  unfold insL; simp

theorem itemSlots_near (r : Record) (K₀ Y : ℕ) :
    Record.itemSlots Cat r [⟨K₀, some false, Y⟩] = nearSlots K₀ (Record.itemLen Cat r Y) := by
  simp [Record.itemSlots, nearSlots, RItem.sideCode, nearSide]

theorem itemSlots_far (r : Record) (K₀ Y : ℕ) :
    Record.itemSlots Cat r [⟨K₀, some true, Y⟩] = farSlots K₀ (Record.itemLen Cat r Y) := by
  simp [Record.itemSlots, farSlots, RItem.sideCode, farSide]

theorem itemSlots_eq_slotsOf (r : Record) (l : List RItem) : Record.itemSlots Cat r l = slotsOf Cat r l := rfl

/-- The items of a face of a record with distinct keys and sides among all its items have distinct keys and sides. -/
theorem faceReading_nodup_of_keyed {r : Record} (hk : (r.allItems.map RItem.vacPair).Nodup) {f : ℕ}
    (hf : f < r.faces.length) :
    ((Record.faceReading (r.faces.getD f ([], [], 0))).map RItem.vacPair).Nodup := by
  rw [allItems_pairs_eq] at hk
  rw [List.getD_eq_getElem _ _ hf]
  exact ((faceReading_perm _).map _).nodup_iff.mpr ((List.nodup_flatMap.mp hk).1 _ (List.getElem_mem hf))

/-- **The target of a face has as many letters as its reading**, when it reads the strings of its items. -/
theorem length_runTgt_of_words {r : Record} (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hT : r.WellTyped K) (hcov : Record.Covered Cat K r) {f : ℕ} {t : List Item}
    (ht : r.exprLegs K (Record.faceContent r f) = some ([], t))
    (hw : itemsWord r.program t = (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap r.itemWord) :
    (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length := by
  unfold Record.tagF
  rw [(Record.nodeTagged_lengths hl hold hT hcov ht 0).2]
  obtain ⟨src', tgt', he, -, -, hon⟩ := hT _ (Record.exprLegs_lt ht)
  rw [ht] at he
  cases he
  rw [pLen_ports_flat _ _ (fun it hit => hon it (List.mem_append_right _ hit))]
  unfold flatLenItems
  rw [hw, length_flatW_flatMap_itemWord, readingSlots_eq]

/-! ## The link -/

section Link

variable {r : Record} {fa fW : ℕ} {Pre Rest Pw Mv Qw : List RItem} {c' K₀ Y : ℕ} {s : List Item × List Item}
  {pn : List ℕ} {delay : ℕ → ℕ}

variable (Cat K) in
/-- **The hypotheses of a placed cup with its crossing** (see the head of the file). -/
structure Record.CupWrapHyps (r : Record) (fa fW : ℕ) (Pre Rest Pw Mv Qw : List RItem) (c' K₀ Y : ℕ)
    (s : List Item × List Item) (pn : List ℕ) (delay : ℕ → ℕ) : Prop where
  hne : fa ≠ fW
  hfa : fa < r.faces.length
  hfW : fW < r.faces.length
  hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest
  hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw
  hlegs : r.exprLegs K (Record.faceContent r fa) = some ([], s.1 ++ s.2)
  hA : Cat.pLen r.program (Cat.ports r.program s.1) = (Record.itemSlots Cat r Pre).length
  htag : Record.nodeTagged Cat K r c' = Cat.chainE r.program (Record.nodeTagged Cat K r (Record.faceContent r fa))
    (Cat.cupDatas r.program s pn pn.length)
  hY : Y < r.program.length
  hLY : Record.itemLen Cat r Y = Cat.pLen r.program (Cat.ports r.program (fwdItems pn))
  hLM : (Record.itemSlots Cat r Mv).length = Record.itemLen Cat r Y
  hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems r
  hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r
  hitK : ∀ it ∈ r.allItems, it.key ≠ K₀
  hinvK : K₀ ∉ (Record.crossingInvs r).map Prod.fst
  coverC : ∀ q, q + delay q < r.program.length →
    Record.PortCoverB Cat K r r.program q (Cat.ports r.program (fwdItems pn))
      (Record.movedS Cat r fW (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y))
      (Record.movedT Cat K r fW (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y))
  movedCup : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ κ c sd (m : ℕ → ℕ),
    Record.SideOcc Cat r q κ c sd →
    (∀ p < Record.itemLen Cat r q,
      (Record.movedS Cat r fW (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y))[m p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p)) →
    ∃ L₀ w R₀ kd', Cat.ports r.program (fwdItems pn) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
      ∀ p < Record.itemLen Cat r q, Cat.pLen r.program L₀ + Cat.occPos r.program (Cat.flatAddr r.program q) kd' p = m p
  ycatL : ∀ q < r.program.length, ∀ L₀ w R₀ kd', Cat.ports r.program (fwdItems pn) = L₀ ++ w :: R₀ →
    kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w →
    (Cat.pLen r.program L₀ + kd'.1, kd'.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false)
  ycatR : ∀ q, q + delay q < r.program.length → ∀ kd ∈ portOccs (Cat.plusProgram r.program)
      (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
    ∃ L₀ w R₀ kd', Cat.ports r.program (fwdItems pn) = L₀ ++ w :: R₀ ∧
      kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
      kd = (Cat.pLen r.program L₀ + kd'.1, kd'.2)
  hshared : ∀ q < r.program.length, (Record.SharedLeaf K (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest) (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) q ↔ Record.SharedLeaf K r q)
  oldLetter : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → q + delay q < r.program.length
  newO : ∀ f < r.faces.length, ∀ q, r.program.length ≤ q + delay q → q < r.program.length →
    0 < Record.itemLen Cat r q → ∀ B,
    ¬ OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r f) (Cat.flatAddr r.program q) B
  newW : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ w ∈ Cat.ports r.program (s.1 ++ s.2),
    portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w = []
  newSide : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ κ c kd, ¬ Record.SideOcc Cat r q κ c kd
  newY : ∀ q, r.program.length ≤ q + delay q → q < r.program.length →
    ∀ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
    ∀ kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
      kd = kd'

/-- **A placed cup with its crossing is a subdivision by cups and a crossing, with its chain data.** -/
theorem Record.cupWrap_data (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapHyps Cat K r fa fW Pre Rest Pw Mv Qw c' K₀ Y s pn delay) :
    Record.CupSub Cat K r (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) fa fW
      (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y) K₀ Y (Cat.pLen r.program (Cat.ports r.program s.1))
      (Cat.traceR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
        (Cat.cupDatas r.program s pn pn.length).reverse)
      (Cat.cupFwdR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
        (Cat.cupDatas r.program s pn pn.length).reverse) ∧
    Record.CupChain Cat K r (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) fa fW
      (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y) K₀ Y (Cat.pLen r.program (Cat.ports r.program s.1))
      (Record.tagF Cat K r fa) (Cat.ports r.program s.1) (Cat.ports r.program (fwdItems pn)) (Cat.ports r.program s.2)
      delay := by
  obtain ⟨hne, hfa, hfW, hrA, hrW, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, coverC, movedCup, ycatL,
    ycatR, hshared, oldLetter, newO, newW, newSide, newY⟩ := Hy
  set r' := r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest) (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y
    with hr'
  set L := Record.itemLen Cat r Y with hL
  set u := (Record.itemSlots Cat r Pw).length with hu
  have hp : r'.program = r.program := rfl
  have he : r'.exprs = r.exprs := rfl
  have hlen : r'.faces.length = r.faces.length := Record.cupWrap_faces_length _ _ _ _ _ _ _ _ hfa hfW
  have hntag : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := nodeTagged_congr hp he
  have hcontA : Record.faceContent r' fa = c' := Record.cupWrap_content_A _ _ _ _ _ _ _ _ hne hfa
  have hold : ∀ f < r.faces.length, f ≠ fa → Record.tagF Cat K r' f = Record.tagF Cat K r f := by
    intro f _ hf
    unfold Record.tagF
    rw [hntag]
    by_cases hW : f = fW
    · subst hW; rw [Record.cupWrap_content_W _ _ _ _ _ _ _ _ hfa hfW]
    · rw [Record.cupWrap_content_O _ _ _ _ _ _ _ _ hf hW]
  have htagA : Record.tagF Cat K r' fa = Cat.chainE r.program (Record.tagF Cat K r fa)
      (Cat.cupDatas r.program s pn pn.length) := by
    unfold Record.tagF; rw [hntag, hcontA, htag]
  have hX : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).length =
      Cat.pLen r.program (Cat.ports r.program (s.1 ++ s.2)) :=
    (Record.nodeTagged_lengths hWL hOW F.typed F.covered hlegs 0).2
  have htgtLen : ∀ f < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length = (Record.readingSlots Cat r f).length := by
    intro f hf
    obtain ⟨t, ht, hw⟩ := F.words f hf
    exact length_runTgt_of_words hWL hOW F.typed F.covered ht hw
  have hslA : Record.readingSlots Cat r fa = Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Rest := by
    rw [readingSlots_eq_itemSlots, hrA, itemSlots_append]
  have hslW : Record.readingSlots Cat r fW =
      Record.itemSlots Cat r Pw ++ Record.itemSlots Cat r Mv ++ Record.itemSlots Cat r Qw := by
    rw [readingSlots_eq_itemSlots, hrW, itemSlots_append, itemSlots_append]
  have hmov : ((Record.readingSlots Cat r fW).drop u).take L = Record.itemSlots Cat r Mv := by
    rw [hslW, hu, List.append_assoc, List.drop_left, ← hLM, List.take_left]
  have hsW : fW ≠ fa → Record.readingSlots Cat r' fW = replL u (farSlots K₀ L) (Record.readingSlots Cat r fW) := by
    intro _
    rw [Record.cupWrap_slots_W _ _ _ _ _ _ _ _ hfa hfW, hslW, hu, replL_mid _ _ _ _ (by simp [hLM]),
      itemSlots_append, itemSlots_append, itemSlots_far]
  have hsA : Record.readingSlots Cat r' fa = insL (Cat.pLen r.program (Cat.ports r.program s.1))
      (((Record.readingSlots Cat r fW).drop u).take L ++ nearSlots K₀ L)
      (if fa = fW then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa) := by
    rw [if_neg hne, hmov, Record.cupWrap_slots_A _ _ _ _ _ _ _ _ hne hfa, hslA, hA, insL_mid,
      itemSlots_append, itemSlots_append, itemSlots_append, itemSlots_near]
    simp only [List.append_assoc]
    rfl
  have hsO : ∀ f < r.faces.length, f ≠ fa → f ≠ fW → Record.readingSlots Cat r' f = Record.readingSlots Cat r f :=
    fun f _ h₁ h₂ => Record.cupWrap_slots_O _ _ _ _ _ _ _ _ h₁ h₂
  have huL : u + L ≤ (Record.readingSlots Cat r fW).length := by
    rw [hslW]; simp [hu, ← hLM]
  have hAle : Cat.pLen r.program (Cat.ports r.program s.1) ≤ (Record.readingSlots Cat r fa).length := by
    rw [hA, hslA]; simp
  have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ = K₀ ∧ p = Y) ∨ (κ, p) ∈ Record.crossingItems r := by
    intro κ p
    rw [Record.cupWrap_cross]
    simp only [Prod.mk.injEq]
  have hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ ≠ K₀ ∧ p < r.program.length :=
    fun κ p h => ⟨fun e => hcrK p (e ▸ h), F.crossLt κ p h⟩
  have hreads : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r := by
    intro κ p d; rw [Record.cupWrap_reads]
  have hreadRel : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → κ ≠ K₀ ∧ p < r.program.length :=
    fun κ p d h => ⟨fun e => hrdK p d (e ▸ h), F.readLt κ p d h⟩
  have hfreshS : ∀ f < r.faces.length, ∀ t ∈ Record.readingSlots Cat r f, t.1 ≠ K₀ := by
    intro f hf t ht
    rw [readingSlots_eq_itemSlots] at ht
    obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    refine hitK it ?_
    rw [List.getD_eq_getElem _ _ hf] at hit
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩
  have H := Record.cupSub_of_chain_same (Cat := Cat) (K := K) (r := r) (r' := r') hK F.backward F.exprsBelow hp he
    hlen hfa hfW hold s pn htagA hX rfl hLY.symm htgtLen hsO hsW hsA huL hAle (fun h => absurd h hne) hcross hcrossRel
    hreads hreadRel rfl hfreshS
  -- the chain data
  have hcd := cupDatas_eq_cupSeq (Cat := Cat) r.program s pn
  have htagS : Record.tagF Cat K r' fa = Cat.chainE r.program (Record.tagF Cat K r fa)
      (cupSeq (Cat.ports r.program s.1) (Cat.ports r.program (fwdItems pn)) (Cat.ports r.program s.2)
        (Cat.ports r.program (fwdItems pn)).length) := by rw [htagA, hcd]
  have hinv : (Record.crossingInvs r').lookup K₀ = some false :=
    Record.cupWrap_lookup_self _ _ _ _ _ _ _ _ hinvK
  have hports : Cat.ports r.program s.1 ++ Cat.ports r.program s.2 = Cat.ports r.program (s.1 ++ s.2) := by
    unfold PlusCatalogue.ports; rw [List.flatMap_append]
  have C := Record.cupChain_of_chain_same (Cat := Cat) (K := K) (r := r) (r' := r') (fa := fa) (fW := fW) (u := u)
    (L := L) (K₀ := K₀) (Y := Y) (A := Cat.pLen r.program (Cat.ports r.program s.1))
    (W₁ := Cat.ports r.program s.1) (Wc := Cat.ports r.program (fwdItems pn)) (W₂ := Cat.ports r.program s.2)
    delay hp hold htagS
    (fun q hq => by
      rw [hports]; exact Record.tgtCover_nodeTagged (Cat := Cat) (K := K) hWL hOW F.typed F.covered hq _ hlegs)
    rfl hLY.symm
    (fun q hq => by
      have h := slotOcc_portCoverB (Cat := Cat) (K := K) (r := r) (ws' := r.program) (σ := id)
        (progRename_id _) hq rfl (F.cover fa hfa _ hlegs)
      have e : ∀ W : List (ℕ × Bool), W.map (renamePort id) = W := fun W => by
        induction W with
        | nil => rfl
        | cons a W ih => simp only [List.map_cons, ih]; rfl
      rw [e] at h
      rw [hports]
      exact h)
    coverC movedCup hY
    (by unfold Record.sideDual; rw [hinv]; rfl) (by unfold Record.sideDual; rw [hinv]; rfl)
    ycatL ycatR
    (fun q _ κ c kd hκ => by
      have hsd : Record.sideDual r' κ c = Record.sideDual r κ c := Record.cupWrap_sideDual_ne _ _ _ _ _ _ _ _ hκ c
      unfold Record.SideOcc
      simp only [hcross, hreads, hsd, hp]
      simp only [hκ, false_and, false_or])
    (fun f hf κ c => by
      rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed_nd r _ (faceReading_nodup_of_keyed F.keyed hf) κ c)
    (by
      intro j j' κ c k k' h h' hu' hL'
      have hnd := faceReading_nodup_of_keyed F.keyed hfW
      rw [hrW] at hnd
      rw [readingSlots_eq, hrW] at h h'
      have hj : ((Record.itemSlots Cat r Mv))[j - u]? = some (κ, c, k) := by
        rw [← hmov, List.getElem?_take, if_pos (by omega), List.getElem?_drop, show u + (j - u) = j by omega,
          readingSlots_eq, hrW]
        exact h
      obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hj)
      obtain ⟨hk₁, hc₁, -⟩ := mem_slotG.mp hs
      obtain ⟨it', hit', hs'⟩ := List.mem_flatMap.mp (List.mem_of_getElem? h')
      obtain ⟨hk₂, hc₂, -⟩ := mem_slotG.mp hs'
      have e : it' = it := List.inj_on_of_nodup_map hnd hit' (by simp [hit])
        (vacPair_eq_of_sideCode (hk₂.trans hk₁.symm) (hc₂.trans hc₁.symm))
      subst e
      have hm : (κ, c, k') ∈ Record.itemSlots Cat r Mv := List.mem_flatMap.mpr ⟨it', hit, hs'⟩
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
      have hSi : (Record.readingSlots Cat r fW)[u + i]? = some (κ, c, k') := by
        have : (Record.itemSlots Cat r Mv)[i]? = some (κ, c, k') := by rw [List.getElem?_eq_getElem hi, hie]
        rw [← hmov, List.getElem?_take, if_pos (by omega), List.getElem?_drop] at this
        exact this
      obtain ⟨b, hb⟩ := itemSlots_keyed_nd r _ (faceReading_nodup_of_keyed F.keyed hfW) κ c
      rw [← readingSlots_eq_itemSlots] at hb
      have e1 := hb _ _ hSi
      have e2 := hb _ _ (by rw [readingSlots_eq, hrW]; exact h')
      have hlm : (Record.itemSlots Cat r Mv).length = L := hLM
      omega)
    hshared
    (fun f hf hne q hnew hq hpos B => by rw [hold f hf hne]; exact newO f hf q hnew hq hpos B)
    (fun q hnew hq hpos B => newO fa hfa q hnew hq hpos B)
    (fun q hnew hq w hw => newW q hnew hq w (by rw [← hports]; exact hw))
    (fun q hnew hq κ c kd h => by
      by_contra hκ
      have hsd : Record.sideDual r' κ c = Record.sideDual r κ c := Record.cupWrap_sideDual_ne _ _ _ _ _ _ _ _ hκ c
      apply newSide q hnew hq κ c kd
      unfold Record.SideOcc at h ⊢
      simp only [hcross, hreads, hsd, hp] at h
      simpa only [hκ, false_and, false_or] using h)
    newY
  exact ⟨H, C⟩

/-- **A placed cup with its crossing keeps the runs of the diagram** (see the head of the file). -/
theorem Record.cupWrap_link (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapHyps Cat K r fa fW Pre Rest Pw Mv Qw c' K₀ Y s pn delay) :
    Record.RunLink Cat K r (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupWrap_data F hK hWL hOW Hy
  have O := C.cupOcc H
  refine Record.RunLink.transfer fun hr => ⟨_, _, _, _, H.runTransfer hr (Old := fun q => q + delay q < r.program.length)
    (C.chains H O hr) (fun q hq => Hy.oldLetter q hq) (fun q hq _ => by omega)
    (fun q _ => rfl) (fun q hq => C.shared q (by omega)) (fun q hq => O.leafOcc H q (by omega) hq)⟩

end Link

end SymPlGH.Paper.Section14Record
