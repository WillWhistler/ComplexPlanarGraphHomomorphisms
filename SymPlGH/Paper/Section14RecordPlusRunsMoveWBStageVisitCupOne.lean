module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapFacts

/-!
# A placed cup with its crossing in one face (Lemma 14.40)

The visit of the unshaded bigon (Theorem 14.10, `The diagram`) places each cup of the string of `Q` in the content of
a face, and the item that it moves may be read in that same face. Let the face `f` of a record `r` read
`Pw Mv Qw`, with the target items of its content cut into `s` at the letters of `Pre`, where the cut lies before the
moved items `Mv` (`Pw = Pre M`) or after them (`Pre = Pw Mv M`). The record `Record.cupOne` reads at `f` the new
reading `Pre Mv K₀⁻ M K₀⁺ Qw`, respectively `Pw K₀⁺ M Mv K₀⁻ Rest`, holds the content `c'` there and has the new
crossing `K₀` by `Y` as a tree of its own. When `c'` expands to the old content with the cups of the nodes `pn` placed
at the cut, it is a subdivision by cups and a crossing of `r` with its chain data (`Record.cupOne_data`), so it keeps
the runs of the diagram (`Record.cupOne_link`), and it keeps the facts of the row (`Record.cupOne_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A cup of a string placed in the face `f`, the string moved within the same face**: the new reading `Rn` and
the new content `c'` at `f`, with the new crossing `K₀` by `Y` as a tree of its own. -/
def Record.cupOne (r : Record) (f : ℕ) (Rn : List RItem) (c' K₀ Y : ℕ) : Record :=
  (r.cupWrap f f [] Rn c' K₀ Y).setContent f c'

namespace Record

variable (r : Record) (f : ℕ) (Rn : List RItem) (c' K₀ Y : ℕ)

theorem cupOne_program : (r.cupOne f Rn c' K₀ Y).program = r.program := rfl
theorem cupOne_exprs : (r.cupOne f Rn c' K₀ Y).exprs = r.exprs := rfl
theorem cupOne_forms : (r.cupOne f Rn c' K₀ Y).forms = r.forms := rfl
theorem cupOne_stretches : (r.cupOne f Rn c' K₀ Y).stretches = r.stretches := rfl
theorem cupOne_vertexTrees : (r.cupOne f Rn c' K₀ Y).vertexTrees =
    r.vertexTrees ++ [(0, .crossing K₀ Y false (.equality .nil))] := rfl

theorem cupOne_trees : (r.cupOne f Rn c' K₀ Y).trees = (r.cupWrap f f [] Rn c' K₀ Y).trees := rfl
theorem cupOne_rtrees : (r.cupOne f Rn c' K₀ Y).rtrees = (r.cupWrap f f [] Rn c' K₀ Y).rtrees := rfl
theorem cupOne_crossingItems :
    Record.crossingItems (r.cupOne f Rn c' K₀ Y) = Record.crossingItems (r.cupWrap f f [] Rn c' K₀ Y) := rfl
theorem cupOne_readoutItems :
    Record.readoutItems (r.cupOne f Rn c' K₀ Y) = Record.readoutItems (r.cupWrap f f [] Rn c' K₀ Y) := rfl
theorem cupOne_crossingInvs :
    Record.crossingInvs (r.cupOne f Rn c' K₀ Y) = Record.crossingInvs (r.cupWrap f f [] Rn c' K₀ Y) := rfl
theorem cupOne_itemWord (it : RItem) :
    (r.cupOne f Rn c' K₀ Y).itemWord it = (r.cupWrap f f [] Rn c' K₀ Y).itemWord it := rfl
theorem cupOne_sideDual (κ c : ℕ) :
    Record.sideDual (r.cupOne f Rn c' K₀ Y) κ c = Record.sideDual (r.cupWrap f f [] Rn c' K₀ Y) κ c := rfl

theorem cupOne_cross (x : ℕ × ℕ) :
    x ∈ Record.crossingItems (r.cupOne f Rn c' K₀ Y) ↔ x = (K₀, Y) ∨ x ∈ Record.crossingItems r := by
  rw [cupOne_crossingItems]; exact Record.cupWrap_cross r f f [] Rn c' K₀ Y x

theorem cupOne_reads : Record.readoutItems (r.cupOne f Rn c' K₀ Y) = Record.readoutItems r := by
  rw [cupOne_readoutItems]; exact Record.cupWrap_reads r f f [] Rn c' K₀ Y

/-- **The faces of the record of a cup placed in one face**: the face `f` set to the new reading and content. -/
theorem cupOne_faces (hf : f < r.faces.length) :
    (r.cupOne f Rn c' K₀ Y).faces = r.faces.set f ((r.faces.getD f ([], [], 0)).1, [Rn], c') := by
  show ((r.faces.set f _).set f _).modify f _ = _
  rw [List.set_set]
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_modify, List.getElem_set]
  by_cases hj : f = j
  · subst hj; simp
  · simp [hj]

theorem cupOne_faces_length (hf : f < r.faces.length) : (r.cupOne f Rn c' K₀ Y).faces.length = r.faces.length := by
  rw [cupOne_faces r f Rn c' K₀ Y hf, List.length_set]

theorem cupOne_getD_self (hf : f < r.faces.length) :
    (r.cupOne f Rn c' K₀ Y).faces.getD f ([], [], 0) = ((r.faces.getD f ([], [], 0)).1, [Rn], c') := by
  rw [cupOne_faces r f Rn c' K₀ Y hf, List.getD_eq_getElem?_getD, List.getElem?_set_self hf]; rfl

theorem cupOne_getD_other (hf : f < r.faces.length) {g : ℕ} (hg : g ≠ f) :
    (r.cupOne f Rn c' K₀ Y).faces.getD g ([], [], 0) = r.faces.getD g ([], [], 0) := by
  rw [cupOne_faces r f Rn c' K₀ Y hf]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hg)]

theorem cupOne_content_self (hf : f < r.faces.length) : Record.faceContent (r.cupOne f Rn c' K₀ Y) f = c' := by
  unfold Record.faceContent; rw [cupOne_getD_self r f Rn c' K₀ Y hf]

theorem cupOne_content_other (hf : f < r.faces.length) {g : ℕ} (hg : g ≠ f) :
    Record.faceContent (r.cupOne f Rn c' K₀ Y) g = Record.faceContent r g := by
  unfold Record.faceContent; rw [cupOne_getD_other r f Rn c' K₀ Y hf hg]

theorem cupOne_reading_self (hf : f < r.faces.length) :
    Record.faceReading ((r.cupOne f Rn c' K₀ Y).faces.getD f ([], [], 0)) = Rn := by
  rw [cupOne_getD_self r f Rn c' K₀ Y hf, faceReading_single]

theorem cupOne_slots_self (hf : f < r.faces.length) :
    Record.readingSlots Cat (r.cupOne f Rn c' K₀ Y) f = Record.itemSlots Cat r Rn := by
  rw [readingSlots_eq_itemSlots, cupOne_reading_self r f Rn c' K₀ Y hf]; rfl

theorem cupOne_slots_other (hf : f < r.faces.length) {g : ℕ} (hg : g ≠ f) :
    Record.readingSlots Cat (r.cupOne f Rn c' K₀ Y) g = Record.readingSlots Cat r g := by
  rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, cupOne_getD_other r f Rn c' K₀ Y hf hg]; rfl

end Record

/-! ## The hypotheses and the subdivision -/

/-- **The two rows of a cup placed in the face of its moved items**: the cut lies before the moved items
(`Pw = Pre M`, `Rest = M Mv Qw`) or after them (`Pre = Pw Mv M`, `Qw = M Rest`), and the new reading reads the moved
items and the near side of `K₀` at the cut and its far side in place of the moved items. -/
def CupOneRow (Pre Rest Pw Mv Qw Rn : List RItem) (K₀ Y : ℕ) : Prop :=
  (∃ M : List RItem, Pw = Pre ++ M ∧ Rest = M ++ Mv ++ Qw ∧
      Rn = Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ M ++ [⟨K₀, some true, Y⟩] ++ Qw) ∨
    (∃ M : List RItem, Pre = Pw ++ Mv ++ M ∧ Qw = M ++ Rest ∧
      Rn = Pw ++ [⟨K₀, some true, Y⟩] ++ M ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)

theorem CupOneRow.reading {Pre Rest Pw Mv Qw Rn : List RItem} {K₀ Y : ℕ} (h : CupOneRow Pre Rest Pw Mv Qw Rn K₀ Y) :
    Pre ++ Rest = Pw ++ Mv ++ Qw := by
  rcases h with ⟨M, rfl, rfl, -⟩ | ⟨M, rfl, rfl, -⟩ <;> simp

/-- **The slots of the new reading of a cup placed in the face of its moved items**: the far side in place of the
moved items, then the moved items and the near side inserted at the cut. -/
theorem CupOneRow.slots {Pre Rest Pw Mv Qw Rn : List RItem} {K₀ Y : ℕ} (r : Record)
    (h : CupOneRow Pre Rest Pw Mv Qw Rn K₀ Y) (hLM : (Record.itemSlots Cat r Mv).length = Record.itemLen Cat r Y) :
    Record.itemSlots Cat r Rn = insL (Record.itemSlots Cat r Pre).length
      (Record.itemSlots Cat r Mv ++ nearSlots K₀ (Record.itemLen Cat r Y))
      (replL (Record.itemSlots Cat r Pw).length (farSlots K₀ (Record.itemLen Cat r Y))
        (Record.itemSlots Cat r (Pw ++ Mv ++ Qw))) ∧
    ((Record.itemSlots Cat r Pre).length ≤ (Record.itemSlots Cat r Pw).length ∨
      (Record.itemSlots Cat r Pw).length + Record.itemLen Cat r Y ≤ (Record.itemSlots Cat r Pre).length) := by
  rcases h with ⟨M, rfl, rfl, rfl⟩ | ⟨M, rfl, rfl, rfl⟩
  · refine ⟨?_, .inl (by simp only [itemSlots_append, List.length_append]; omega)⟩
    have e : replL (Record.itemSlots Cat r (Pre ++ M)).length (farSlots K₀ (Record.itemLen Cat r Y))
        (Record.itemSlots Cat r (Pre ++ M ++ Mv ++ Qw)) = Record.itemSlots Cat r Pre ++
          (Record.itemSlots Cat r M ++ farSlots K₀ (Record.itemLen Cat r Y) ++ Record.itemSlots Cat r Qw) := by
      simp only [itemSlots_append]
      rw [replL_mid _ _ _ _ (by simp [hLM])]
      simp
    rw [e, insL_mid]
    simp only [itemSlots_append, itemSlots_near, itemSlots_far, List.append_assoc]
  · refine ⟨?_, .inr (by simp only [itemSlots_append, List.length_append]; omega)⟩
    have e : replL (Record.itemSlots Cat r Pw).length (farSlots K₀ (Record.itemLen Cat r Y))
        (Record.itemSlots Cat r (Pw ++ Mv ++ (M ++ Rest))) =
          (Record.itemSlots Cat r Pw ++ farSlots K₀ (Record.itemLen Cat r Y) ++ Record.itemSlots Cat r M) ++
            Record.itemSlots Cat r Rest := by
      simp only [itemSlots_append]
      rw [replL_mid _ _ _ _ (by simp [hLM])]
      simp
    have hl : (Record.itemSlots Cat r (Pw ++ Mv ++ M)).length =
        (Record.itemSlots Cat r Pw ++ farSlots K₀ (Record.itemLen Cat r Y) ++ Record.itemSlots Cat r M).length := by
      simp only [itemSlots_append, List.length_append, length_farSlots, hLM]
    rw [e, hl, insL_mid]
    simp only [itemSlots_append, itemSlots_near, itemSlots_far, List.append_assoc]

section Data

variable {r : Record} {f : ℕ} {Pre Rest Pw Mv Qw Rn : List RItem} {c' K₀ Y : ℕ} {s : List Item × List Item}
  {pn : List ℕ} {delay : ℕ → ℕ}

variable (Cat K) in
/-- **The hypotheses of a cup placed in the face of its moved items** (see the head of the file). -/
structure Record.CupOneHyps (r : Record) (f : ℕ) (Pre Rest Pw Mv Qw Rn : List RItem) (c' K₀ Y : ℕ)
    (s : List Item × List Item) (pn : List ℕ) (delay : ℕ → ℕ) : Prop where
  hf : f < r.faces.length
  hrW : Record.faceReading (r.faces.getD f ([], [], 0)) = Pw ++ Mv ++ Qw
  row : CupOneRow Pre Rest Pw Mv Qw Rn K₀ Y
  hlegs : r.exprLegs K (Record.faceContent r f) = some ([], s.1 ++ s.2)
  hA : Cat.pLen r.program (Cat.ports r.program s.1) = (Record.itemSlots Cat r Pre).length
  htag : Record.nodeTagged Cat K r c' = Cat.chainE r.program (Record.nodeTagged Cat K r (Record.faceContent r f))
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
      (Record.movedS Cat r f (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y))
      (Record.movedT Cat K r f (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y))
  movedCup : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ κ c sd (m : ℕ → ℕ),
    Record.SideOcc Cat r q κ c sd →
    (∀ p < Record.itemLen Cat r q,
      (Record.movedS Cat r f (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y))[m p]? =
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
  hshared : ∀ q < r.program.length, (Record.SharedLeaf K (r.cupOne f Rn c' K₀ Y) q ↔ Record.SharedLeaf K r q)
  oldLetter : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → q + delay q < r.program.length
  newO : ∀ g < r.faces.length, ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ B,
    ¬ OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r g) (Cat.flatAddr r.program q) B
  newW : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ w ∈ Cat.ports r.program (s.1 ++ s.2),
    portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w = []
  newSide : ∀ q, r.program.length ≤ q + delay q → q < r.program.length → ∀ κ c kd, ¬ Record.SideOcc Cat r q κ c kd
  newY : ∀ q, r.program.length ≤ q + delay q → q < r.program.length →
    ∀ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
    ∀ kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Y, false),
      kd = kd'

/-- **A cup placed in the face of its moved items is a subdivision by cups and a crossing, with its chain data.** -/
theorem Record.cupOne_data (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupOneHyps Cat K r f Pre Rest Pw Mv Qw Rn c' K₀ Y s pn delay) :
    Record.CupSub Cat K r (r.cupOne f Rn c' K₀ Y) f f
      (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y) K₀ Y (Cat.pLen r.program (Cat.ports r.program s.1))
      (Cat.traceR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r f)
        (Cat.cupDatas r.program s pn pn.length).reverse)
      (Cat.cupFwdR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r f)
        (Cat.cupDatas r.program s pn pn.length).reverse) ∧
    Record.CupChain Cat K r (r.cupOne f Rn c' K₀ Y) f f
      (Record.itemSlots Cat r Pw).length (Record.itemLen Cat r Y) K₀ Y (Cat.pLen r.program (Cat.ports r.program s.1))
      (Record.tagF Cat K r f) (Cat.ports r.program s.1) (Cat.ports r.program (fwdItems pn)) (Cat.ports r.program s.2)
      delay := by
  obtain ⟨hf, hrW, row, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, coverC, movedCup, ycatL,
    ycatR, hshared, oldLetter, newO, newW, newSide, newY⟩ := Hy
  set r' := r.cupOne f Rn c' K₀ Y with hr'
  set L := Record.itemLen Cat r Y with hL
  set u := (Record.itemSlots Cat r Pw).length with hu
  have hp : r'.program = r.program := rfl
  have he : r'.exprs = r.exprs := rfl
  have hlen : r'.faces.length = r.faces.length := Record.cupOne_faces_length _ _ _ _ _ _ hf
  have hntag : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := nodeTagged_congr hp he
  have hcontA : Record.faceContent r' f = c' := Record.cupOne_content_self _ _ _ _ _ _ hf
  have hold : ∀ g < r.faces.length, g ≠ f → Record.tagF Cat K r' g = Record.tagF Cat K r g := by
    intro g _ hg
    unfold Record.tagF
    rw [hntag, Record.cupOne_content_other _ _ _ _ _ _ hf hg]
  have htagA : Record.tagF Cat K r' f = Cat.chainE r.program (Record.tagF Cat K r f)
      (Cat.cupDatas r.program s pn pn.length) := by
    unfold Record.tagF; rw [hntag, hcontA, htag]
  have hX : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r f) 0).length =
      Cat.pLen r.program (Cat.ports r.program (s.1 ++ s.2)) :=
    (Record.nodeTagged_lengths hWL hOW F.typed F.covered hlegs 0).2
  have htgtLen : ∀ g < r.faces.length,
      (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r g) 0).length = (Record.readingSlots Cat r g).length := by
    intro g hg
    obtain ⟨t, ht, hw⟩ := F.words g hg
    exact length_runTgt_of_words hWL hOW F.typed F.covered ht hw
  have hslW : Record.readingSlots Cat r f = Record.itemSlots Cat r (Pw ++ Mv ++ Qw) := by
    rw [readingSlots_eq_itemSlots, hrW]
  have hmov : ((Record.readingSlots Cat r f).drop u).take L = Record.itemSlots Cat r Mv := by
    rw [hslW, itemSlots_append, itemSlots_append, hu, List.append_assoc, List.drop_left, ← hLM, List.take_left]
  obtain ⟨hRnS, hap⟩ := CupOneRow.slots (Cat := Cat) r row hLM
  have hsA : Record.readingSlots Cat r' f = insL (Cat.pLen r.program (Cat.ports r.program s.1))
      (((Record.readingSlots Cat r f).drop u).take L ++ nearSlots K₀ L)
      (if f = f then replL u (farSlots K₀ L) (Record.readingSlots Cat r f) else Record.readingSlots Cat r f) := by
    rw [if_pos rfl, hmov, Record.cupOne_slots_self _ _ _ _ _ _ hf, hA, hslW]
    exact hRnS
  have hsO : ∀ g < r.faces.length, g ≠ f → g ≠ f → Record.readingSlots Cat r' g = Record.readingSlots Cat r g :=
    fun g _ h₁ _ => Record.cupOne_slots_other _ _ _ _ _ _ hf h₁
  have huL : u + L ≤ (Record.readingSlots Cat r f).length := by
    rw [hslW]; simp [hu, itemSlots_append, ← hLM]
  have hAle : Cat.pLen r.program (Cat.ports r.program s.1) ≤ (Record.readingSlots Cat r f).length := by
    rw [hA, hslW, ← row.reading, itemSlots_append]; simp
  have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ = K₀ ∧ p = Y) ∨ (κ, p) ∈ Record.crossingItems r := by
    intro κ p
    rw [Record.cupOne_cross]
    simp only [Prod.mk.injEq]
  have hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ ≠ K₀ ∧ p < r.program.length :=
    fun κ p h => ⟨fun e => hcrK p (e ▸ h), F.crossLt κ p h⟩
  have hreads : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r := by
    intro κ p d; rw [Record.cupOne_reads]
  have hreadRel : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → κ ≠ K₀ ∧ p < r.program.length :=
    fun κ p d h => ⟨fun e => hrdK p d (e ▸ h), F.readLt κ p d h⟩
  have hfreshS : ∀ g < r.faces.length, ∀ t ∈ Record.readingSlots Cat r g, t.1 ≠ K₀ := by
    intro g hg t ht
    rw [readingSlots_eq_itemSlots] at ht
    obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    refine hitK it ?_
    rw [List.getD_eq_getElem _ _ hg] at hit
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hg, (faceReading_mem_iff _ _).mp hit⟩
  have hapart : f = f → Cat.pLen r.program (Cat.ports r.program s.1) ≤ u ∨
      u + L ≤ Cat.pLen r.program (Cat.ports r.program s.1) := fun _ => by rw [hA]; exact hap
  have H := Record.cupSub_of_chain_same (Cat := Cat) (K := K) (r := r) (r' := r') hK F.backward F.exprsBelow hp he
    hlen hf hf hold s pn htagA hX rfl hLY.symm htgtLen hsO (fun h => absurd rfl h) hsA huL hAle hapart hcross
    hcrossRel hreads hreadRel rfl hfreshS
  -- the chain data
  have hcd := cupDatas_eq_cupSeq (Cat := Cat) r.program s pn
  have htagS : Record.tagF Cat K r' f = Cat.chainE r.program (Record.tagF Cat K r f)
      (cupSeq (Cat.ports r.program s.1) (Cat.ports r.program (fwdItems pn)) (Cat.ports r.program s.2)
        (Cat.ports r.program (fwdItems pn)).length) := by rw [htagA, hcd]
  have hinv : (Record.crossingInvs r').lookup K₀ = some false := by
    rw [Record.cupOne_crossingInvs]; exact Record.cupWrap_lookup_self _ _ _ _ _ _ _ _ hinvK
  have hports : Cat.ports r.program s.1 ++ Cat.ports r.program s.2 = Cat.ports r.program (s.1 ++ s.2) := by
    unfold PlusCatalogue.ports; rw [List.flatMap_append]
  have hsdne : ∀ κ c, κ ≠ K₀ → Record.sideDual r' κ c = Record.sideDual r κ c := fun κ c hκ => by
    rw [Record.cupOne_sideDual]; exact Record.cupWrap_sideDual_ne _ _ _ _ _ _ _ _ hκ c
  have C := Record.cupChain_of_chain_same (Cat := Cat) (K := K) (r := r) (r' := r') (fa := f) (fW := f) (u := u)
    (L := L) (K₀ := K₀) (Y := Y) (A := Cat.pLen r.program (Cat.ports r.program s.1))
    (W₁ := Cat.ports r.program s.1) (Wc := Cat.ports r.program (fwdItems pn)) (W₂ := Cat.ports r.program s.2)
    delay hp hold htagS
    (fun q hq => by
      rw [hports]; exact Record.tgtCover_nodeTagged (Cat := Cat) (K := K) hWL hOW F.typed F.covered hq _ hlegs)
    rfl hLY.symm
    (fun q hq => by
      have h := slotOcc_portCoverB (Cat := Cat) (K := K) (r := r) (ws' := r.program) (σ := id)
        (progRename_id _) hq rfl (F.cover f hf _ hlegs)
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
      unfold Record.SideOcc
      simp only [hcross, hreads, hsdne κ c hκ, hp]
      simp only [hκ, false_and, false_or])
    (fun g hg κ c => by
      rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed_nd r _ (faceReading_nodup_of_keyed F.keyed hg) κ c)
    (by
      intro j j' κ c k k' h h' hu' hL'
      have hnd := faceReading_nodup_of_keyed F.keyed hf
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
      have hSi : (Record.readingSlots Cat r f)[u + i]? = some (κ, c, k') := by
        have : (Record.itemSlots Cat r Mv)[i]? = some (κ, c, k') := by rw [List.getElem?_eq_getElem hi, hie]
        rw [← hmov, List.getElem?_take, if_pos (by omega), List.getElem?_drop] at this
        exact this
      obtain ⟨b, hb⟩ := itemSlots_keyed_nd r _ (faceReading_nodup_of_keyed F.keyed hf) κ c
      rw [← readingSlots_eq_itemSlots] at hb
      have e1 := hb _ _ hSi
      have e2 := hb _ _ (by rw [readingSlots_eq, hrW]; exact h')
      have hlm : (Record.itemSlots Cat r Mv).length = L := hLM
      omega)
    hshared
    (fun g hg hne q hnew hq _ B => by rw [hold g hg hne]; exact newO g hg q hnew hq B)
    (fun q hnew hq _ B => newO f hf q hnew hq B)
    (fun q hnew hq w hw => newW q hnew hq w (by rw [← hports]; exact hw))
    (fun q hnew hq κ c kd h => by
      by_contra hκ
      apply newSide q hnew hq κ c kd
      unfold Record.SideOcc at h ⊢
      simp only [hcross, hreads, hsdne κ c hκ, hp] at h
      simpa only [hκ, false_and, false_or] using h)
    newY
  exact ⟨H, C⟩

/-- **A cup placed in the face of its moved items keeps the runs of the diagram.** -/
theorem Record.cupOne_link (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupOneHyps Cat K r f Pre Rest Pw Mv Qw Rn c' K₀ Y s pn delay) :
    Record.RunLink Cat K r (r.cupOne f Rn c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupOne_data F hK hWL hOW Hy
  have O := C.cupOcc H
  refine Record.RunLink.transfer fun hr => ⟨_, _, _, _, H.runTransfer hr (Old := fun q => q + delay q < r.program.length)
    (C.chains H O hr) (fun q hq => Hy.oldLetter q hq) (fun q hq _ => by omega)
    (fun q _ => rfl) (fun q hq => C.shared q (by omega)) (fun q hq => O.leafOcc H q (by omega) hq)⟩

open Classical in
/-- The new reading of a cup placed in the face of its moved items holds the old items and the two sides of the new
crossing. -/
theorem CupOneRow.perm {Pre Rest Pw Mv Qw Rn : List RItem} {K₀ Y : ℕ} (h : CupOneRow Pre Rest Pw Mv Qw Rn K₀ Y) :
    Rn.Perm (Pw ++ Mv ++ Qw ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩]) := by
  rcases h with ⟨M, rfl, rfl, rfl⟩ | ⟨M, rfl, rfl, rfl⟩ <;>
  · refine List.perm_iff_count.mpr fun a => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

open Classical in
/-- **The items of the record of a cup placed in one face** are the old ones with the two sides of the new
crossing. -/
theorem Record.cupOne_allItems (hf : f < r.faces.length)
    (hrW : Record.faceReading (r.faces.getD f ([], [], 0)) = Pw ++ Mv ++ Qw)
    (hrow : CupOneRow Pre Rest Pw Mv Qw Rn K₀ Y) :
    (r.cupOne f Rn c' K₀ Y).allItems.Perm (r.allItems ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩]) := by
  set g : List ℕ × List (List RItem) × ℕ → List RItem := fun f => f.2.1.flatten with hg
  set x : List ℕ × List (List RItem) × ℕ := ((r.faces.getD f ([], [], 0)).1, [Rn], c') with hx
  have hall : (r.cupOne f Rn c' K₀ Y).allItems = (r.faces.set f x).flatMap g := by
    show (r.cupOne f Rn c' K₀ Y).faces.flatMap g = _
    rw [Record.cupOne_faces _ _ _ _ _ _ hf]
  have e := flatMap_set_append_perm g r.faces hf x
  have hpa : (g r.faces[f]).Perm (Pw ++ Mv ++ Qw) := by
    rw [← hrW, List.getD_eq_getElem _ _ hf]; exact (faceReading_perm _).symm
  have hgx : g x = Rn := by simp [hg, hx]
  rw [hgx] at e
  have hpR := hrow.perm
  rw [hall]
  have key : ((r.faces.set f x).flatMap g ++ g r.faces[f]).Perm
      ((r.allItems ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩]) ++ g r.faces[f]) := by
    refine e.trans ?_
    refine (List.Perm.append_left _ hpR).trans ?_
    refine List.perm_iff_count.mpr fun a => ?_
    have hc := (List.perm_iff_count.mp hpa) a
    simp only [List.count_append] at hc ⊢
    show _ = (r.faces.flatMap g).count a + _ + _
    omega
  exact (List.perm_append_right_iff _).mp key

/-- **The record of a cup placed in the face of its moved items keeps the facts of the row.** -/
theorem Record.cupOne_facts (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupOneHyps Cat K r f Pre Rest Pw Mv Qw Rn c' K₀ Y s pn delay)
    (hlegs' : r.exprLegs K c' = some ([], s.1 ++ fwdItems pn ++ dualRevItems pn ++ s.2))
    (hs1w : itemsWord r.program s.1 = Pre.flatMap r.itemWord)
    (hs2w : itemsWord r.program s.2 = Rest.flatMap r.itemWord)
    (hpnw : itemsWord r.program (fwdItems pn) = Mv.flatMap r.itemWord)
    (hYw : r.program.word Y = Mv.flatMap r.itemWord) :
    Record.WrapFacts Cat K (r.cupOne f Rn c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupOne_data F hK hWL hOW Hy
  obtain ⟨hf, hrW, row, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, -, -, -, -, -, -, -, -, -, -⟩ := Hy
  set r' := r.cupOne f Rn c' K₀ Y with hr'
  have hp : r'.program = r.program := rfl
  have he : r'.exprs = r.exprs := rfl
  have hlen : r'.faces.length = r.faces.length := Record.cupOne_faces_length _ _ _ _ _ _ hf
  have hlg : r'.exprLegs K = r.exprLegs K := exprLegs_congr hp he
  have hmemR : ∀ {g : ℕ}, g < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD g ([], [], 0)),
      it ∈ r.allItems :=
    fun {g} hg it hit => by
      rw [List.getD_eq_getElem _ _ hg] at hit
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hg, (faceReading_mem_iff _ _).mp hit⟩
  have hiw : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) → l.flatMap r'.itemWord = l.flatMap r.itemWord :=
    fun l hl => List.flatMap_congr fun it hit => by
      rw [Record.cupOne_itemWord]; exact Record.cupWrap_itemWord_ne _ _ _ _ _ _ _ _ (hitK it (hl it hit))
  have hnone : ∀ t ∈ r.rtrees, RTree.invOf K₀ t = none := by
    intro t ht
    rw [RTree.invOf_eq_lookupKI]
    refine lookup_eq_none_of_not_mem fun hm => hinvK ?_
    unfold Record.crossingInvs
    rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨t, ht, by simpa using hm⟩
  have hpass : ∀ b : Bool, r'.itemWord ⟨K₀, some b, Y⟩ = crossWord r.program Y (!b) := by
    intro b
    rw [Record.cupOne_itemWord]
    unfold Record.itemWord
    rw [Record.cupWrap_invOf_self _ _ _ _ _ _ _ _ hnone]
    cases b <;> rfl
  have hin : ∀ it ∈ Pw ++ Mv ++ Qw, it ∈ r.allItems := fun it h => hmemR hf it (by rw [hrW]; exact h)
  have hN : r'.itemWord ⟨K₀, some false, Y⟩ = WordNode.dualWord (Mv.flatMap r.itemWord) := by
    rw [hpass, ← hYw]; rfl
  have hFw : r'.itemWord ⟨K₀, some true, Y⟩ = Mv.flatMap r.itemWord := by
    rw [hpass, ← hYw]; rfl
  refine ⟨F.backward, F.exprsBelow, wellTyped_congr_wlp hp he F.typed, F.covered, ?_, ?_, ?_, ?_, ?_⟩
  · -- the words
    intro g hg
    rw [hlen] at hg
    by_cases hgf : g = f
    · subst hgf
      refine ⟨_, by rw [Record.cupOne_content_self _ _ _ _ _ _ hg, hlg]; exact hlegs', ?_⟩
      rw [Record.cupOne_reading_self _ _ _ _ _ _ hg, hp]
      simp only [itemsWord_append_cc, hs1w, hs2w, hpnw, itemsWord_dualRevItems_fwd]
      rcases row with ⟨M, rfl, rfl, rfl⟩ | ⟨M, rfl, rfl, rfl⟩
      · have hl := hiw (Pre ++ M ++ Mv ++ Qw) hin
        have hM := hiw M (fun it h => hin it (by simp [h]))
        have hPre := hiw Pre (fun it h => hin it (by simp [h]))
        have hMv := hiw Mv (fun it h => hin it (by simp [h]))
        have hQw := hiw Qw (fun it h => hin it (by simp [h]))
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hM, hPre, hMv, hQw,
          hN, hFw, List.append_assoc]
      · have hM := hiw M (fun it h => hin it (by simp [h]))
        have hPw := hiw Pw (fun it h => hin it (by simp [h]))
        have hMv := hiw Mv (fun it h => hin it (by simp [h]))
        have hRest := hiw Rest (fun it h => hin it (by simp [h]))
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hM, hPw, hMv, hRest,
          hN, hFw, List.append_assoc]
    · obtain ⟨t, ht, hw⟩ := F.words g hg
      refine ⟨t, by rw [Record.cupOne_content_other _ _ _ _ _ _ hf hgf, hlg]; exact ht, ?_⟩
      rw [Record.cupOne_getD_other _ _ _ _ _ _ hf hgf, hp, hw]
      exact (hiw _ (hmemR hg)).symm
  · -- the keys and sides
    rw [((Record.cupOne_allItems hf hrW row).map _).nodup_iff, List.map_append]
    refine List.nodup_append.mpr ⟨F.keyed, by simp [RItem.vacPair], ?_⟩
    intro a ha b hb e
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hitK it hit (congrArg Prod.fst e)
  · intro κ p h
    rcases (Record.cupOne_cross _ _ _ _ _ _ _).mp h with e | h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hY
    · exact F.crossLt κ p h
  · intro κ p d h
    rw [Record.cupOne_reads] at h
    exact F.readLt κ p d h
  · -- the cover of the faces
    have hports : Cat.ports r.program (s.1 ++ s.2) = Cat.ports r.program s.1 ++ Cat.ports r.program s.2 := by
      unfold PlusCatalogue.ports; rw [List.flatMap_append]
    refine C.face_cover H (fun t ht => ?_) ?_ (fun g hg hgf t ht => ?_)
    · rw [Record.cupOne_content_self _ _ _ _ _ _ hf, hlg, hlegs'] at ht
      cases ht
      rw [Record.CupChain.seqPorts_full, hp]
      unfold PlusCatalogue.ports
      simp only [List.flatMap_append]
      rw [← PlusCatalogue.ports, ← PlusCatalogue.ports, ← PlusCatalogue.ports, ← PlusCatalogue.ports,
        ports_dualRevItems_fwd]
    · obtain ⟨t, ht, hw⟩ := F.words f hf
      rw [hlegs] at ht
      cases ht
      rw [hp, ← hports, ← (Record.nodeTagged_lengths hWL hOW F.typed F.covered hlegs 0).2]
      exact length_runTgt_of_words hWL hOW F.typed F.covered hlegs hw
    · rw [Record.cupOne_content_other _ _ _ _ _ _ hf hgf, hlg] at ht
      obtain ⟨t', ht', hw⟩ := F.words g hg
      rw [ht'] at ht
      cases ht
      refine ⟨?_, fun q hq => ?_, fun q hq hq' => by rw [hp] at hq'; omega⟩
      · rw [hp, ← (Record.nodeTagged_lengths hWL hOW F.typed F.covered ht' 0).2]
        exact length_runTgt_of_words hWL hOW F.typed F.covered ht' hw
      · have h := slotOcc_portCoverB (Cat := Cat) (K := K) (r := r) (ws' := r.program) (σ := id)
          (progRename_id _) hq rfl (F.cover g hg _ ht')
        have e : ∀ W : List (ℕ × Bool), W.map (renamePort id) = W := fun W => by
          induction W with
          | nil => rfl
          | cons a W ih => simp only [List.map_cons, ih]; rfl
        rw [e] at h
        rw [hp]
        exact h

end Data

end SymPlGH.Paper.Section14Record
