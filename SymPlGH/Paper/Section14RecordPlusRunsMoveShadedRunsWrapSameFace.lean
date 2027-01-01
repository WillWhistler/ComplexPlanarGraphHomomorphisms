module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapString

/-!
# A cup with its crossing placed in the face of the moved items (Lemma 14.40)

A cup of a string placed in the content of the face `fa`, with the items of the string moved within the same face and
joined to their old places by a new crossing `K₀` by the node `Y` (`Record.cupWrapIn`): the record `r` with a tree of
its own for the crossing (the direct passage) and the face `fa` reading `R` and holding the new content `c'`. The cup
stands either before the moved items (`lo = true`: the face reads `Pre Mid Mv Post` and then
`Pre Mv K₀⁻ Mid K₀⁺ Post`) or after them (`lo = false`: `Pre Mv Mid Post` and then `Pre K₀⁺ Mid Mv K₀⁻ Post`).
Such a record is a subdivision by cups and a crossing with the two faces equal (`Record.CupSub`, whose `apart`
condition holds), so it keeps the runs of the diagram (`Record.cupWrapIn_link`) and the facts of the row
(`Record.cupWrapIn_facts`); for the node of a written string it has all its hypotheses (`Record.cupStringIn_hyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A cup of a string placed in the face `fa`, the string moved within the face**, with the new crossing `K₀` by
`Y` as a tree of its own. -/
def Record.cupWrapIn (r : Record) (fa : ℕ) (R : List RItem) (c' K₀ Y : ℕ) : Record :=
  { r with
    vertexTrees := r.vertexTrees ++ [(0, .crossing K₀ Y false (.equality .nil))]
    faces := r.faces.set fa ((r.faces.getD fa ([], [], 0)).1, [R], c') }

/-! ## The readings before and after -/

/-- The reading of the face before the cup. -/
def cupInOld (lo : Bool) (Pre Mid Mv Post : List RItem) : List RItem :=
  if lo then Pre ++ Mid ++ Mv ++ Post else Pre ++ Mv ++ Mid ++ Post

/-- **The reading of the face after the cup**: the moved items with the near side of `K₀` at the cup, the far side
in their old place. -/
def cupInNew (lo : Bool) (Pre Mid Mv Post : List RItem) (K₀ Y : ℕ) : List RItem :=
  if lo then Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Mid ++ [⟨K₀, some true, Y⟩] ++ Post
  else Pre ++ [⟨K₀, some true, Y⟩] ++ Mid ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Post

/-- The items before the moved items. -/
def cupInPw (lo : Bool) (Pre Mid : List RItem) : List RItem := if lo then Pre ++ Mid else Pre

/-- The items after the moved items. -/
def cupInQw (lo : Bool) (Mid Post : List RItem) : List RItem := if lo then Post else Mid ++ Post

/-- The items before the cup. -/
def cupInSite (lo : Bool) (Pre Mid Mv : List RItem) : List RItem := if lo then Pre else Pre ++ Mv ++ Mid

/-- The items of the old reading after the cup. -/
def cupInRest (lo : Bool) (Mid Mv Post : List RItem) : List RItem := if lo then Mid ++ Mv ++ Post else Post

theorem cupInOld_eq (lo : Bool) (Pre Mid Mv Post : List RItem) :
    cupInOld lo Pre Mid Mv Post = cupInPw lo Pre Mid ++ Mv ++ cupInQw lo Mid Post := by
  cases lo <;> simp [cupInOld, cupInPw, cupInQw]

theorem cupInOld_eq_site (lo : Bool) (Pre Mid Mv Post : List RItem) :
    cupInOld lo Pre Mid Mv Post = cupInSite lo Pre Mid Mv ++ cupInRest lo Mid Mv Post := by
  cases lo <;> simp [cupInOld, cupInSite, cupInRest]

theorem cupInNew_perm (lo : Bool) (Pre Mid Mv Post : List RItem) (K₀ Y : ℕ) :
    (cupInNew lo Pre Mid Mv Post K₀ Y).Perm
      (cupInOld lo Pre Mid Mv Post ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩]) := by
  rw [← Multiset.coe_eq_coe]
  have e : ([⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩] : List RItem) = [⟨K₀, some false, Y⟩] ++ [⟨K₀, some true, Y⟩] :=
    rfl
  cases lo <;> simp only [cupInNew, cupInOld, Bool.false_eq_true, ↓reduceIte, e, ← Multiset.coe_add] <;> abel

namespace Record

variable (r : Record) (fa : ℕ) (R : List RItem) (c' K₀ Y : ℕ)

theorem cupWrapIn_program : (r.cupWrapIn fa R c' K₀ Y).program = r.program := rfl
theorem cupWrapIn_exprs : (r.cupWrapIn fa R c' K₀ Y).exprs = r.exprs := rfl
theorem cupWrapIn_stretches : (r.cupWrapIn fa R c' K₀ Y).stretches = r.stretches := rfl
theorem cupWrapIn_forms : (r.cupWrapIn fa R c' K₀ Y).forms = r.forms := rfl
theorem cupWrapIn_vertexTrees :
    (r.cupWrapIn fa R c' K₀ Y).vertexTrees = r.vertexTrees ++ [(0, .crossing K₀ Y false (.equality .nil))] := rfl

theorem cupWrapIn_trees : (r.cupWrapIn fa R c' K₀ Y).trees = (r.cupWrap fa fa R R c' K₀ Y).trees := rfl
theorem cupWrapIn_rtrees : (r.cupWrapIn fa R c' K₀ Y).rtrees = (r.cupWrap fa fa R R c' K₀ Y).rtrees := rfl

theorem cupWrapIn_cross (x : ℕ × ℕ) :
    x ∈ Record.crossingItems (r.cupWrapIn fa R c' K₀ Y) ↔ x = (K₀, Y) ∨ x ∈ Record.crossingItems r :=
  Record.cupWrap_cross r fa fa R R c' K₀ Y x

theorem cupWrapIn_reads : Record.readoutItems (r.cupWrapIn fa R c' K₀ Y) = Record.readoutItems r :=
  Record.cupWrap_reads r fa fa R R c' K₀ Y

theorem cupWrapIn_invs_eq : Record.crossingInvs (r.cupWrapIn fa R c' K₀ Y) =
    Record.crossingInvs (r.cupWrap fa fa R R c' K₀ Y) := rfl

theorem cupWrapIn_lookup_self (h : K₀ ∉ (Record.crossingInvs r).map Prod.fst) :
    (Record.crossingInvs (r.cupWrapIn fa R c' K₀ Y)).lookup K₀ = some false :=
  Record.cupWrap_lookup_self r fa fa R R c' K₀ Y h

theorem cupWrapIn_sideDual_ne {κ : ℕ} (h : κ ≠ K₀) (c : ℕ) :
    Record.sideDual (r.cupWrapIn fa R c' K₀ Y) κ c = Record.sideDual r κ c :=
  Record.cupWrap_sideDual_ne r fa fa R R c' K₀ Y h c

theorem cupWrapIn_itemWord_ne {it : RItem} (h : it.key ≠ K₀) :
    (r.cupWrapIn fa R c' K₀ Y).itemWord it = r.itemWord it :=
  Record.cupWrap_itemWord_ne r fa fa R R c' K₀ Y h

theorem cupWrapIn_itemOf_ne {it : RItem} (h : it.key ≠ K₀) :
    (r.cupWrapIn fa R c' K₀ Y).itemOf it = r.itemOf it :=
  Record.cupWrap_itemOf_ne r fa fa R R c' K₀ Y h

theorem cupWrapIn_invOf_self (h : ∀ t ∈ r.rtrees, RTree.invOf K₀ t = none) :
    ((r.cupWrapIn fa R c' K₀ Y).rtrees.map (RTree.invOf K₀)).reduceOption = [false] :=
  Record.cupWrap_invOf_self r fa fa R R c' K₀ Y h

theorem cupWrapIn_faces_length : (r.cupWrapIn fa R c' K₀ Y).faces.length = r.faces.length := by
  simp [Record.cupWrapIn]

theorem cupWrapIn_getD_A (hfa : fa < r.faces.length) :
    (r.cupWrapIn fa R c' K₀ Y).faces.getD fa ([], [], 0) = ((r.faces.getD fa ([], [], 0)).1, [R], c') := by
  show (r.faces.set fa _).getD fa ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa]; rfl

theorem cupWrapIn_getD_O {f : ℕ} (h : f ≠ fa) :
    (r.cupWrapIn fa R c' K₀ Y).faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
  show (r.faces.set fa _).getD f ([], [], 0) = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm h)]

theorem cupWrapIn_content_A (hfa : fa < r.faces.length) :
    Record.faceContent (r.cupWrapIn fa R c' K₀ Y) fa = c' := by
  unfold Record.faceContent; rw [cupWrapIn_getD_A r fa R c' K₀ Y hfa]

theorem cupWrapIn_content_O {f : ℕ} (h : f ≠ fa) :
    Record.faceContent (r.cupWrapIn fa R c' K₀ Y) f = Record.faceContent r f := by
  unfold Record.faceContent; rw [cupWrapIn_getD_O r fa R c' K₀ Y h]

theorem cupWrapIn_itemLen : Record.itemLen Cat (r.cupWrapIn fa R c' K₀ Y) = Record.itemLen Cat r := rfl

theorem cupWrapIn_slots_A (hfa : fa < r.faces.length) :
    Record.readingSlots Cat (r.cupWrapIn fa R c' K₀ Y) fa = Record.itemSlots Cat r R := by
  rw [readingSlots_eq_itemSlots, cupWrapIn_getD_A r fa R c' K₀ Y hfa, faceReading_single]; rfl

theorem cupWrapIn_slots_O {f : ℕ} (h : f ≠ fa) :
    Record.readingSlots Cat (r.cupWrapIn fa R c' K₀ Y) f = Record.readingSlots Cat r f := by
  rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, cupWrapIn_getD_O r fa R c' K₀ Y h]; rfl

end Record

/-! ## The link -/

section Link

variable {r : Record} {fa : ℕ} {lo : Bool} {Pre Mid Mv Post : List RItem} {c' K₀ Y : ℕ}
  {s : List Item × List Item} {pn : List ℕ} {delay : ℕ → ℕ}

variable (Cat K) in
/-- **The hypotheses of a cup with its crossing placed in the face of the moved items** (see the head of the
file). -/
structure Record.CupWrapInHyps (r : Record) (fa : ℕ) (lo : Bool) (Pre Mid Mv Post : List RItem) (c' K₀ Y : ℕ)
    (s : List Item × List Item) (pn : List ℕ) (delay : ℕ → ℕ) : Prop where
  hfa : fa < r.faces.length
  hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = cupInOld lo Pre Mid Mv Post
  hlegs : r.exprLegs K (Record.faceContent r fa) = some ([], s.1 ++ s.2)
  hA : Cat.pLen r.program (Cat.ports r.program s.1) = (Record.itemSlots Cat r (cupInSite lo Pre Mid Mv)).length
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
      (Record.movedS Cat r fa (Record.itemSlots Cat r (cupInPw lo Pre Mid)).length (Record.itemLen Cat r Y))
      (Record.movedT Cat K r fa (Record.itemSlots Cat r (cupInPw lo Pre Mid)).length (Record.itemLen Cat r Y))
  movedCup : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ κ c sd (m : ℕ → ℕ),
    Record.SideOcc Cat r q κ c sd →
    (∀ p < Record.itemLen Cat r q,
      (Record.movedS Cat r fa (Record.itemSlots Cat r (cupInPw lo Pre Mid)).length (Record.itemLen Cat r Y))[m p]? =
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
  hshared : ∀ q < r.program.length,
    (Record.SharedLeaf K (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) q ↔ Record.SharedLeaf K r q)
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

/-- The slots of the new reading are those of the old with the far side in place of the moved items and the moved
items with the near side inserted at the cup. -/
theorem cupIn_slots (r : Record) (lo : Bool) (Pre Mid Mv Post : List RItem) (K₀ Y : ℕ)
    (hLM : (Record.itemSlots Cat r Mv).length = Record.itemLen Cat r Y) :
    Record.itemSlots Cat r (cupInNew lo Pre Mid Mv Post K₀ Y) =
      insL (Record.itemSlots Cat r (cupInSite lo Pre Mid Mv)).length
        (Record.itemSlots Cat r Mv ++ nearSlots K₀ (Record.itemLen Cat r Y))
        (replL (Record.itemSlots Cat r (cupInPw lo Pre Mid)).length (farSlots K₀ (Record.itemLen Cat r Y))
          (Record.itemSlots Cat r (cupInOld lo Pre Mid Mv Post))) := by
  cases lo
  · simp only [cupInNew, cupInSite, cupInPw, cupInOld, Bool.false_eq_true, ↓reduceIte, itemSlots_append,
      itemSlots_near, itemSlots_far]
    rw [show Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Mv ++ Record.itemSlots Cat r Mid ++
        Record.itemSlots Cat r Post = Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Mv ++
        (Record.itemSlots Cat r Mid ++ Record.itemSlots Cat r Post) by simp only [List.append_assoc],
      replL_mid _ _ _ _ (by simp [hLM])]
    have hl : (Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Mv ++ Record.itemSlots Cat r Mid).length =
        (Record.itemSlots Cat r Pre ++ farSlots K₀ (Record.itemLen Cat r Y) ++ Record.itemSlots Cat r Mid).length := by
      simp [hLM]
    rw [hl, show Record.itemSlots Cat r Pre ++ farSlots K₀ (Record.itemLen Cat r Y) ++
        (Record.itemSlots Cat r Mid ++ Record.itemSlots Cat r Post) =
        (Record.itemSlots Cat r Pre ++ farSlots K₀ (Record.itemLen Cat r Y) ++ Record.itemSlots Cat r Mid) ++
        Record.itemSlots Cat r Post by simp only [List.append_assoc], insL_mid]
    simp only [List.append_assoc]
  · simp only [cupInNew, cupInSite, cupInPw, cupInOld, ↓reduceIte, itemSlots_append, itemSlots_near, itemSlots_far]
    rw [show Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Mid ++ Record.itemSlots Cat r Mv ++
        Record.itemSlots Cat r Post = (Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Mid) ++
        Record.itemSlots Cat r Mv ++ Record.itemSlots Cat r Post by simp only [List.append_assoc],
      replL_mid _ _ _ _ (by simp [hLM]),
      show Record.itemSlots Cat r Pre ++ Record.itemSlots Cat r Mid ++ farSlots K₀ (Record.itemLen Cat r Y) ++
        Record.itemSlots Cat r Post = Record.itemSlots Cat r Pre ++ (Record.itemSlots Cat r Mid ++
        farSlots K₀ (Record.itemLen Cat r Y) ++ Record.itemSlots Cat r Post) by simp only [List.append_assoc],
      insL_mid]
    simp only [List.append_assoc]

/-- **A cup with its crossing placed in the face of the moved items is a subdivision by cups and a crossing, with
its chain data.** -/
theorem Record.cupWrapIn_data (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapInHyps Cat K r fa lo Pre Mid Mv Post c' K₀ Y s pn delay) :
    Record.CupSub Cat K r (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) fa fa
      (Record.itemSlots Cat r (cupInPw lo Pre Mid)).length (Record.itemLen Cat r Y) K₀ Y
      (Cat.pLen r.program (Cat.ports r.program s.1))
      (Cat.traceR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
        (Cat.cupDatas r.program s pn pn.length).reverse)
      (Cat.cupFwdR r.program (Cat.plusProgram r.program) (Record.tagF Cat K r fa)
        (Cat.cupDatas r.program s pn pn.length).reverse) ∧
    Record.CupChain Cat K r (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) fa fa
      (Record.itemSlots Cat r (cupInPw lo Pre Mid)).length (Record.itemLen Cat r Y) K₀ Y
      (Cat.pLen r.program (Cat.ports r.program s.1))
      (Record.tagF Cat K r fa) (Cat.ports r.program s.1) (Cat.ports r.program (fwdItems pn)) (Cat.ports r.program s.2)
      delay := by
  obtain ⟨hfa, hrA, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, coverC, movedCup, ycatL,
    ycatR, hshared, oldLetter, newO, newW, newSide, newY⟩ := Hy
  set r' := r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y with hr'
  set L := Record.itemLen Cat r Y with hL
  set Pw := cupInPw lo Pre Mid with hPw
  set Qw := cupInQw lo Mid Post with hQw
  set u := (Record.itemSlots Cat r Pw).length with hu
  have hrW : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pw ++ Mv ++ Qw := by rw [hrA, cupInOld_eq]
  have hp : r'.program = r.program := rfl
  have he : r'.exprs = r.exprs := rfl
  have hlen : r'.faces.length = r.faces.length := Record.cupWrapIn_faces_length _ _ _ _ _ _
  have hntag : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := nodeTagged_congr hp he
  have hcontA : Record.faceContent r' fa = c' := Record.cupWrapIn_content_A _ _ _ _ _ _ hfa
  have hold : ∀ f < r.faces.length, f ≠ fa → Record.tagF Cat K r' f = Record.tagF Cat K r f := by
    intro f _ hf
    unfold Record.tagF
    rw [hntag, Record.cupWrapIn_content_O _ _ _ _ _ _ hf]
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
  have hslW : Record.readingSlots Cat r fa =
      Record.itemSlots Cat r Pw ++ Record.itemSlots Cat r Mv ++ Record.itemSlots Cat r Qw := by
    rw [readingSlots_eq_itemSlots, hrW, itemSlots_append, itemSlots_append]
  have hmov : ((Record.readingSlots Cat r fa).drop u).take L = Record.itemSlots Cat r Mv := by
    rw [hslW, hu, List.append_assoc, List.drop_left, ← hLM, List.take_left]
  have hsA : Record.readingSlots Cat r' fa = insL (Cat.pLen r.program (Cat.ports r.program s.1))
      (((Record.readingSlots Cat r fa).drop u).take L ++ nearSlots K₀ L)
      (if fa = fa then replL u (farSlots K₀ L) (Record.readingSlots Cat r fa) else Record.readingSlots Cat r fa) := by
    rw [if_pos rfl, hmov, Record.cupWrapIn_slots_A _ _ _ _ _ _ hfa, hA, readingSlots_eq_itemSlots, hrA]
    exact cupIn_slots r lo Pre Mid Mv Post K₀ Y hLM
  have hsO : ∀ f < r.faces.length, f ≠ fa → f ≠ fa → Record.readingSlots Cat r' f = Record.readingSlots Cat r f :=
    fun f _ h₁ _ => Record.cupWrapIn_slots_O _ _ _ _ _ _ h₁
  have huL : u + L ≤ (Record.readingSlots Cat r fa).length := by
    rw [hslW]; simp [hu, ← hLM]
  have hAle : Cat.pLen r.program (Cat.ports r.program s.1) ≤ (Record.readingSlots Cat r fa).length := by
    rw [hA, readingSlots_eq_itemSlots, hrA, cupInOld_eq_site, itemSlots_append]; simp
  have hapart : fa = fa → Cat.pLen r.program (Cat.ports r.program s.1) ≤ u ∨
      u + L ≤ Cat.pLen r.program (Cat.ports r.program s.1) := by
    intro _
    rw [hA, hu, hPw]
    cases lo
    · right; simp [cupInSite, cupInPw, itemSlots_append, ← hLM]
    · left; simp [cupInSite, cupInPw, itemSlots_append]
  have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (κ = K₀ ∧ p = Y) ∨ (κ, p) ∈ Record.crossingItems r := by
    intro κ p
    rw [Record.cupWrapIn_cross]
    simp only [Prod.mk.injEq]
  have hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ ≠ K₀ ∧ p < r.program.length :=
    fun κ p h => ⟨fun e => hcrK p (e ▸ h), F.crossLt κ p h⟩
  have hreads : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (κ, p, d) ∈ Record.readoutItems r := by
    intro κ p d; rw [Record.cupWrapIn_reads]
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
    hlen hfa hfa hold s pn htagA hX rfl hLY.symm htgtLen hsO (fun h => absurd rfl h) hsA huL hAle hapart hcross
    hcrossRel hreads hreadRel rfl hfreshS
  -- the chain data
  have hcd := cupDatas_eq_cupSeq (Cat := Cat) r.program s pn
  have htagS : Record.tagF Cat K r' fa = Cat.chainE r.program (Record.tagF Cat K r fa)
      (cupSeq (Cat.ports r.program s.1) (Cat.ports r.program (fwdItems pn)) (Cat.ports r.program s.2)
        (Cat.ports r.program (fwdItems pn)).length) := by rw [htagA, hcd]
  have hinv : (Record.crossingInvs r').lookup K₀ = some false :=
    Record.cupWrapIn_lookup_self _ _ _ _ _ _ hinvK
  have hports : Cat.ports r.program s.1 ++ Cat.ports r.program s.2 = Cat.ports r.program (s.1 ++ s.2) := by
    unfold PlusCatalogue.ports; rw [List.flatMap_append]
  have C := Record.cupChain_of_chain_same (Cat := Cat) (K := K) (r := r) (r' := r') (fa := fa) (fW := fa) (u := u)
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
      have hsd : Record.sideDual r' κ c = Record.sideDual r κ c := Record.cupWrapIn_sideDual_ne _ _ _ _ _ _ hκ c
      unfold Record.SideOcc
      simp only [hcross, hreads, hsd, hp]
      simp only [hκ, false_and, false_or])
    (fun f hf κ c => by
      rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed_nd r _ (faceReading_nodup_of_keyed F.keyed hf) κ c)
    (by
      intro j j' κ c k k' h h' hu' hL'
      have hnd := faceReading_nodup_of_keyed F.keyed hfa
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
      have hSi : (Record.readingSlots Cat r fa)[u + i]? = some (κ, c, k') := by
        have : (Record.itemSlots Cat r Mv)[i]? = some (κ, c, k') := by rw [List.getElem?_eq_getElem hi, hie]
        rw [← hmov, List.getElem?_take, if_pos (by omega), List.getElem?_drop] at this
        exact this
      obtain ⟨b, hb⟩ := itemSlots_keyed_nd r _ (faceReading_nodup_of_keyed F.keyed hfa) κ c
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
      have hsd : Record.sideDual r' κ c = Record.sideDual r κ c := Record.cupWrapIn_sideDual_ne _ _ _ _ _ _ hκ c
      apply newSide q hnew hq κ c kd
      unfold Record.SideOcc at h ⊢
      simp only [hcross, hreads, hsd, hp] at h
      simpa only [hκ, false_and, false_or] using h)
    newY
  exact ⟨H, C⟩

/-- **A cup with its crossing placed in the face of the moved items keeps the runs of the diagram** (see the head of
the file). -/
theorem Record.cupWrapIn_link (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapInHyps Cat K r fa lo Pre Mid Mv Post c' K₀ Y s pn delay) :
    Record.RunLink Cat K r (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupWrapIn_data F hK hWL hOW Hy
  have O := C.cupOcc H
  refine Record.RunLink.transfer fun hr => ⟨_, _, _, _, H.runTransfer hr (Old := fun q => q + delay q < r.program.length)
    (C.chains H O hr) (fun q hq => Hy.oldLetter q hq) (fun q hq _ => by omega)
    (fun q _ => rfl) (fun q hq => C.shared q (by omega)) (fun q hq => O.leafOcc H q (by omega) hq)⟩

end Link

/-! ## The facts of the row -/

section Facts

variable {r : Record} {fa : ℕ} {lo : Bool} {Pre Mid Mv Post : List RItem} {c' K₀ Y : ℕ}
  {s : List Item × List Item} {pn : List ℕ} {delay : ℕ → ℕ}

/-- **The items of the record of a cup placed in the face of the moved items** are the old ones with the two sides
of the new crossing. -/
theorem Record.cupWrapIn_allItems (hfa : fa < r.faces.length)
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = cupInOld lo Pre Mid Mv Post) :
    (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y).allItems.Perm
      (r.allItems ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩]) := by
  set g : List ℕ × List (List RItem) × ℕ → List RItem := fun f => f.2.1.flatten with hg
  set F := r.faces with hF
  set A' : List ℕ × List (List RItem) × ℕ :=
    ((F.getD fa ([], [], 0)).1, [cupInNew lo Pre Mid Mv Post K₀ Y], c') with hA'
  have hall : (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y).allItems = (F.set fa A').flatMap g := rfl
  have e₂ := flatMap_set_append_perm g F hfa A'
  have hpa : (g F[fa]).Perm (cupInOld lo Pre Mid Mv Post) := by
    rw [← hrA, List.getD_eq_getElem _ _ hfa]; exact (faceReading_perm _).symm
  have hgA : g A' = cupInNew lo Pre Mid Mv Post K₀ Y := by simp [hg, hA']
  rw [hall]
  rw [hgA] at e₂
  have e₃ := cupInNew_perm lo Pre Mid Mv Post K₀ Y
  rw [← Multiset.coe_eq_coe] at e₂ e₃ hpa ⊢
  simp only [← Multiset.coe_add] at e₂ e₃ hpa ⊢
  rw [e₃, hpa] at e₂
  have key : (↑((F.set fa A').flatMap g) : Multiset RItem) + ↑(cupInOld lo Pre Mid Mv Post) =
      (↑(F.flatMap g) + ↑[(⟨K₀, some false, Y⟩ : RItem), ⟨K₀, some true, Y⟩]) + ↑(cupInOld lo Pre Mid Mv Post) := by
    rw [e₂]; abel
  exact add_right_cancel key

/-- **The record of a cup placed in the face of the moved items keeps the facts of the row.** -/
theorem Record.cupWrapIn_facts (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapInHyps Cat K r fa lo Pre Mid Mv Post c' K₀ Y s pn delay)
    (hlegs' : r.exprLegs K c' = some ([], s.1 ++ fwdItems pn ++ dualRevItems pn ++ s.2))
    (hs1w : itemsWord r.program s.1 = (cupInSite lo Pre Mid Mv).flatMap r.itemWord)
    (hs2w : itemsWord r.program s.2 = (cupInRest lo Mid Mv Post).flatMap r.itemWord)
    (hpnw : itemsWord r.program (fwdItems pn) = Mv.flatMap r.itemWord)
    (hYw : r.program.word Y = Mv.flatMap r.itemWord) :
    Record.WrapFacts Cat K (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupWrapIn_data F hK hWL hOW Hy
  obtain ⟨hfa, hrA, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, -, -, -, -, -, -, -, -, -, -⟩ := Hy
  set r' := r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y with hr'
  have hp : r'.program = r.program := rfl
  have he : r'.exprs = r.exprs := rfl
  have hlen : r'.faces.length = r.faces.length := Record.cupWrapIn_faces_length _ _ _ _ _ _
  have hlg : r'.exprLegs K = r.exprLegs K := exprLegs_congr hp he
  have hmemR : ∀ {f : ℕ}, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it ∈ r.allItems :=
    fun {f} hf it hit => by
      rw [List.getD_eq_getElem _ _ hf] at hit
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩
  have hiw : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) → l.flatMap r'.itemWord = l.flatMap r.itemWord :=
    fun l hl => List.flatMap_congr fun it hit => Record.cupWrapIn_itemWord_ne _ _ _ _ _ _ (hitK it (hl it hit))
  have hnone : ∀ t ∈ r.rtrees, RTree.invOf K₀ t = none := by
    intro t ht
    rw [RTree.invOf_eq_lookupKI]
    refine lookup_eq_none_of_not_mem fun hm => hinvK ?_
    unfold Record.crossingInvs
    rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨t, ht, by simpa using hm⟩
  have hpass : ∀ b : Bool, r'.itemWord ⟨K₀, some b, Y⟩ = crossWord r.program Y (!b) := by
    intro b
    unfold Record.itemWord
    rw [Record.cupWrapIn_invOf_self _ _ _ _ _ _ hnone]
    cases b <;> rfl
  have hin : ∀ it ∈ cupInOld lo Pre Mid Mv Post, it ∈ r.allItems := fun it h => hmemR hfa it (by rw [hrA]; exact h)
  have hPre := hiw Pre fun it h => hin it (by cases lo <;> simp [cupInOld, h])
  have hMid := hiw Mid fun it h => hin it (by cases lo <;> simp [cupInOld, h])
  have hMv := hiw Mv fun it h => hin it (by cases lo <;> simp [cupInOld, h])
  have hPost := hiw Post fun it h => hin it (by cases lo <;> simp [cupInOld, h])
  have hfar : r'.itemWord ⟨K₀, some true, Y⟩ = Mv.flatMap r.itemWord := by
    rw [hpass, show crossWord r.program Y (!true) = r.program.word Y from rfl, hYw]
  have hnear : r'.itemWord ⟨K₀, some false, Y⟩ = itemsWord r.program (dualRevItems pn) := by
    rw [hpass, show crossWord r.program Y (!false) = WordNode.dualWord (r.program.word Y) from rfl,
      itemsWord_dualRevItems_fwd, hpnw, hYw]
  refine ⟨F.backward, F.exprsBelow, wellTyped_congr_wlp hp he F.typed, F.covered, ?_, ?_, ?_, ?_, ?_⟩
  · -- the words
    intro f hf
    rw [hlen] at hf
    by_cases hfa' : f = fa
    · subst hfa'
      refine ⟨_, by rw [Record.cupWrapIn_content_A _ _ _ _ _ _ hf, hlg]; exact hlegs', ?_⟩
      rw [Record.cupWrapIn_getD_A _ _ _ _ _ _ hf, faceReading_single, hp]
      simp only [itemsWord_append_cc, hs1w, hs2w, hpnw]
      cases lo
      · simp only [cupInNew, cupInSite, cupInRest, Bool.false_eq_true, ↓reduceIte, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, hPre, hMid, hMv, hPost, hfar, hnear,
          List.append_assoc]
      · simp only [cupInNew, cupInSite, cupInRest, ↓reduceIte, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, hPre, hMid, hMv, hPost, hfar, hnear,
          List.append_assoc]
    · obtain ⟨t, ht, hw⟩ := F.words f hf
      refine ⟨t, by rw [Record.cupWrapIn_content_O _ _ _ _ _ _ hfa', hlg]; exact ht, ?_⟩
      rw [Record.cupWrapIn_getD_O _ _ _ _ _ _ hfa', hp, hw]
      exact (hiw _ (hmemR hf)).symm
  · -- the keys and sides
    rw [((Record.cupWrapIn_allItems hfa hrA).map _).nodup_iff, List.map_append]
    refine List.nodup_append.mpr ⟨F.keyed, by simp [RItem.vacPair], ?_⟩
    intro a ha b hb e
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hitK it hit (congrArg Prod.fst e)
  · intro κ p h
    rcases (Record.cupWrapIn_cross _ _ _ _ _ _ _).mp h with e | h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hY
    · exact F.crossLt κ p h
  · intro κ p d h
    rw [Record.cupWrapIn_reads] at h
    exact F.readLt κ p d h
  · -- the cover of the faces
    have hports : Cat.ports r.program (s.1 ++ s.2) = Cat.ports r.program s.1 ++ Cat.ports r.program s.2 := by
      unfold PlusCatalogue.ports; rw [List.flatMap_append]
    refine C.face_cover H (fun t ht => ?_) ?_ (fun f hf hfa' t ht => ?_)
    · rw [Record.cupWrapIn_content_A _ _ _ _ _ _ hfa, hlg, hlegs'] at ht
      cases ht
      rw [Record.CupChain.seqPorts_full, hp]
      unfold PlusCatalogue.ports
      simp only [List.flatMap_append]
      rw [← PlusCatalogue.ports, ← PlusCatalogue.ports, ← PlusCatalogue.ports, ← PlusCatalogue.ports,
        ports_dualRevItems_fwd]
    · obtain ⟨t, ht, hw⟩ := F.words fa hfa
      rw [hlegs] at ht
      cases ht
      rw [hp, ← hports, ← (Record.nodeTagged_lengths hWL hOW F.typed F.covered hlegs 0).2]
      exact length_runTgt_of_words hWL hOW F.typed F.covered hlegs hw
    · rw [Record.cupWrapIn_content_O _ _ _ _ _ _ hfa', hlg] at ht
      obtain ⟨t', ht', hw⟩ := F.words f hf
      rw [ht'] at ht
      cases ht
      refine ⟨?_, fun q hq => ?_, fun q hq hq' => by rw [hp] at hq'; omega⟩
      · rw [hp, ← (Record.nodeTagged_lengths hWL hOW F.typed F.covered ht' 0).2]
        exact length_runTgt_of_words hWL hOW F.typed F.covered ht' hw
      · have h := slotOcc_portCoverB (Cat := Cat) (K := K) (r := r) (ws' := r.program) (σ := id)
          (progRename_id _) hq rfl (F.cover f hf _ ht')
        have e : ∀ W : List (ℕ × Bool), W.map (renamePort id) = W := fun W => by
          induction W with
          | nil => rfl
          | cons a W ih => simp only [List.map_cons, ih]; rfl
        rw [e] at h
        rw [hp]
        exact h

end Facts

/-! ## The shared leaves and a written string -/

section Str

variable {r : Record} {fa : ℕ} {lo : Bool} {Pre Mid Mv Post : List RItem} {c' K₀ Y : ℕ}
  {s : List Item × List Item} {pn C : List ℕ} {lo' hi : ℕ} {w' ws₀ : WordProgram}

/-- **A cup placed in the face of the moved items keeps the shared leaves**, when the letters that `Y` reaches are
reached by the nodes of old items. -/
theorem Record.cupWrapIn_shared (hfa : fa < r.faces.length)
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = cupInOld lo Pre Mid Mv Post)
    (hY : ∀ q, ProgReach r.program Y q → (∃ c o, r.program.getD q .empty = .letter c o) →
      ∃ p ∈ Record.itemNodes r, ProgReach r.program p q) (q : ℕ) :
    Record.SharedLeaf K (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) q ↔ Record.SharedLeaf K r q := by
  set r' := r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y
  have hall := Record.cupWrapIn_allItems (c' := c') (K₀ := K₀) (Y := Y) hfa hrA
  have hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r ∨ p = Y := by
    intro p
    rw [mem_itemNodes, mem_itemNodes]
    have h1 : p ∈ r'.allItems.map RItem.node ↔ p ∈ r.allItems.map RItem.node ∨ p = Y := by
      rw [(hall.map RItem.node).mem_iff]
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      tauto
    have h2 : (∃ κ, (κ, p) ∈ Record.crossingItems r') ↔ (∃ κ, (κ, p) ∈ Record.crossingItems r) ∨ p = Y := by
      constructor
      · rintro ⟨κ, h⟩
        rcases (Record.cupWrapIn_cross _ _ _ _ _ _ _).mp h with e | h
        · exact .inr (Prod.mk.inj e).2
        · exact .inl ⟨κ, h⟩
      · rintro (⟨κ, h⟩ | rfl)
        · exact ⟨κ, (Record.cupWrapIn_cross _ _ _ _ _ _ _).mpr (.inr h)⟩
        · exact ⟨K₀, (Record.cupWrapIn_cross _ _ _ _ _ _ _).mpr (.inl rfl)⟩
    have h3 : Record.readoutItems r' = Record.readoutItems r := Record.cupWrapIn_reads _ _ _ _ _ _
    rw [h1, h2, h3]
    constructor
    · rintro ((h | h) | (h | h) | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inl h))
      · exact .inr h
      · exact .inl (.inr (.inr h))
    · rintro ((h | h | h) | h)
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr h)
      · exact .inl (.inr h)
  unfold Record.SharedLeaf
  rw [show r'.program = r.program from rfl, portFree_eq (r := r) (r' := r') rfl rfl]
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨hl, fun p hp => hn p ((hnodes p).mpr (.inl hp))⟩
  · rintro ⟨hl, hn⟩
    refine ⟨hl, fun p hp hr => ?_⟩
    rcases (hnodes p).mp hp with hp | rfl
    · exact hn p hp hr
    · obtain ⟨c, o, e, -⟩ := hl
      obtain ⟨p', hp', hr'⟩ := hY q hr ⟨c, o, e⟩
      exact hn p' hp' hr'

/-- **A cup of a written string placed in the face of the moved items has the hypotheses of a placed cup with its
crossing.** -/
theorem Record.cupStringIn_hyps (F : Record.WrapFacts Cat K r) (hF : Cat.FlatCat)
    (hfa : fa < r.faces.length)
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = cupInOld lo Pre Mid Mv Post)
    (hlegs : r.exprLegs K (Record.faceContent r fa) = some ([], s.1 ++ s.2))
    (hA : Cat.pLen r.program (Cat.ports r.program s.1) = (Record.itemSlots Cat r (cupInSite lo Pre Mid Mv)).length)
    (htag : Record.nodeTagged Cat K r c' = Cat.chainE r.program (Record.nodeTagged Cat K r (Record.faceContent r fa))
      (Cat.cupDatas r.program s pn pn.length))
    (hcrK : ∀ p, (K₀, p) ∉ Record.crossingItems r) (hrdK : ∀ p d, (K₀, p, d) ∉ Record.readoutItems r)
    (hitK : ∀ it ∈ r.allItems, it.key ≠ K₀) (hinvK : K₀ ∉ (Record.crossingInvs r).map Prod.fst)
    (hw' : ∃ more, r.program = w' ++ more) (hhi : w'.length = hi) (hlohi : lo' ≤ hi)
    {off : ℕ → ℕ} (I : StrInv Cat r.program lo' (w', Y) pn C off)
    (hlen : pn.length = Mv.length)
    (hpc : ∀ j (hj : j < Mv.length), PieceOf r.program (pn[j]'(by omega)) (Mv[j]).node
      (Record.sideDual r (Mv[j]).key (Mv[j]).sideCode))
    (hdual : ∀ j (hj : j < Mv.length), (pn[j]'(by omega)) ≠ (Mv[j]).node →
      lo' ≤ pn[j]'(by omega) ∧ pn[j]'(by omega) < hi)
    (hMv : ∀ it ∈ Mv, it.node < lo')
    (hitem : ∀ it ∈ Mv, (∀ b, it.side = some b → (it.key, it.node) ∈ Record.crossingItems r) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ Record.readoutItems r))
    (hkey : ∀ {κ p p' : ℕ}, ((κ, p) ∈ Record.crossingItems r ∨ ∃ e, (κ, p, e) ∈ Record.readoutItems r) →
      ((κ, p') ∈ Record.crossingItems r ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems r) → p = p')
    (hreach : ∀ q, ProgReach r.program Y q → (lo' ≤ q ∧ q < hi) ∨ ∃ it ∈ Mv, ProgReach r.program it.node q)
    (hnotLetter : ∀ q, lo' ≤ q → q < hi → ∀ c o, r.program.getD q .empty ≠ .letter c o)
    (hno : Record.NoOcc Cat K r lo' hi)
    (hcrN : ∀ x ∈ Record.crossingItems r, x.2 < lo') (hrdN : ∀ x ∈ Record.readoutItems r, x.2.1 < lo')
    (hws₀ : ws₀.length = lo') (htgt : ∀ it ∈ s.1 ++ s.2, it.InProgram ws₀) :
    Record.CupWrapInHyps Cat K r fa lo Pre Mid Mv Post c' K₀ Y s pn (strDelay lo' hi r.program.length) := by
  have hrW : Record.faceReading (r.faces.getD fa ([], [], 0)) = cupInPw lo Pre Mid ++ Mv ++ cupInQw lo Mid Post := by
    rw [hrA, cupInOld_eq]
  set n := r.program.length with hn
  have hB := F.backward
  obtain ⟨more, hmore⟩ := hw'
  have hhin : hi ≤ n := by rw [hn, hmore, List.length_append]; omega
  have hY : Y < n := by have := I.acc; simp only at this; omega
  have hplen : ∀ j (hj : j < Mv.length),
      Cat.plen r.program (Cat.flatAddr r.program (pn[j]'(by omega)), false) = Record.itemLen Cat r (Mv[j]).node := by
    intro j hj
    have hx : (Mv[j]).node < n := by have := hMv _ (List.getElem_mem hj); omega
    rcases hpc j hj with ⟨e, -⟩ | ⟨hxp, hp, hd, -⟩
    · rw [e, plen_eq, itemLen_eq_qLen hx]
    · have hdi : r.program[pn[j]'(by omega)] = .dual (Mv[j]).node := by
        rw [List.getD_eq_getElem _ _ hp] at hd; exact hd
      rw [plen_eq, Cat.word_flatAddr _ _ hp, itemLen_eq_qLen hx, Cat.word_flatAddr _ _ hx,
        word_dual _ _ hp _ hxp hdi]
      have := length_flatW_dualWord (Cat := Cat) (r.program.word (Mv[j]).node)
      unfold PlusCatalogue.flatW at this; exact this
  have hLY : Record.itemLen Cat r Y = Cat.pLen r.program (Cat.ports r.program (fwdItems pn)) := by
    rw [ports_fwdItems_piecePorts, ← I.plen, plen_eq, itemLen_eq_qLen hY]
  have hLM : (Record.itemSlots Cat r Mv).length = Record.itemLen Cat r Y := by
    rw [hLY, ports_fwdItems_piecePorts]
    have key : ∀ k ≤ Mv.length, Cat.pLen r.program (piecePorts Cat r.program (pn.take k)) =
        ((Mv.take k).flatMap (slotG Cat r)).length := by
      intro k hk
      induction k with
      | zero => simp [piecePorts, PlusCatalogue.pLen]
      | succ k ih =>
        have hk' : k < Mv.length := by omega
        rw [take_succ_getD' pn k 0 (by omega), pLen_piecePorts_snoc, ih (by omega),
          take_succ_getD' Mv k ⟨0, none, 0⟩ hk', List.flatMap_append, List.length_append, List.flatMap_singleton,
          length_slotG, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk', hplen k hk']
    have := key Mv.length le_rfl
    rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl] at this
    rw [this]; rfl
  have hold_ne : ∀ q, q < n → q + strDelay lo' hi n q < n → ∀ j (hj : j < Mv.length),
      (pn[j]'(by omega)) ≠ (Mv[j]).node → q ≠ pn[j]'(by omega) := by
    intro q hq hO j hj hne' he
    exact strDelay_old hq hO (by rw [he]; exact hdual j hj hne')
  have hnd := faceReading_nodup_of_keyed F.keyed hfa
  rw [hrW] at hnd
  have hfresh : ∀ j (hj : j < Mv.length) j' (hj' : j' < Mv.length), (pn[j']'(by omega)) ≠ (Mv[j']).node →
      (Mv[j]).node < pn[j']'(by omega) := by
    intro j hj j' hj' hne'
    have := hMv _ (List.getElem_mem hj)
    have := (hdual j' hj' hne').1
    omega
  have hMvn : ∀ it ∈ Mv, it.node < n := fun it hit => by have := hMv it hit; omega
  refine ⟨hfa, hrA, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro q hO
    have hq : q < n := by omega
    rw [← hLM]
    exact Record.pieces_coverC hF hB hlen hpc hMvn hrW hitem hq (hold_ne q hq hO) _
  · intro q hq hpos κ c sd m hso hm
    rw [← hLM] at hm
    exact Record.pieces_movedCup hF hB hlen hpc hMvn hrW hnd hkey hitem hfresh hq hpos m hso hm
  · intro q hq L₀ w R₀ kd' hW hk
    rw [ports_fwdItems_piecePorts] at hW
    exact I.occ_Y hq hW hk
  · intro q hO kd hk
    have hq : q < n := by omega
    have hout := strDelay_old hq hO
    by_cases hql : q < lo'
    · rw [ports_fwdItems_piecePorts]
      exact I.occ_pieces hq hql hk
    · exfalso
      have hqhi : hi ≤ q := by omega
      have hlt : Cat.flatAddr r.program Y < Cat.flatAddr r.program q :=
        (hF r.program hB Y hY q hq).2.2 (by have := I.acc; simp only at this; omega)
      rw [portOccs_of_lt _ hlt] at hk
      exact List.not_mem_nil hk
  · intro q _
    refine Record.cupWrapIn_shared hfa hrA (fun q' hr hl => ?_) q
    rcases hreach q' hr with hm | ⟨it, hit, h⟩
    · obtain ⟨c, o, e⟩ := hl
      exact absurd e (hnotLetter q' hm.1 hm.2 c o)
    · refine ⟨it.node, ?_, h⟩
      rw [mem_itemNodes]
      refine .inl (List.mem_map_of_mem ?_)
      have hm : it ∈ Record.faceReading (r.faces.getD fa ([], [], 0)) := by rw [hrW]; simp [hit]
      rw [List.getD_eq_getElem _ _ hfa] at hm
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hfa, (faceReading_mem_iff _ _).mp hm⟩
  · rintro q ⟨c, o, e⟩
    have hq : q < n := by
      by_contra h
      rw [List.getD_eq_default _ _ (by omega)] at e
      cases e
    refine strDelay_out hq fun hm => hnotLetter q hm.1 hm.2 c o e
  · intro f hf q hnew hq hpos B
    have hm := strDelay_new hq hnew
    exact hno.occ hm.1 hm.2 hpos hf B
  · intro q hnew hq w hw
    have hm := strDelay_new hq hnew
    exact portOccs_ports_new hF hB hq hm.1 hws₀ htgt w hw
  · intro q hnew hq κ c kd h
    have hm := strDelay_new hq hnew
    refine sideOcc_new hF hB rfl hq hm.1 (fun p' hp' => ?_) h
    rcases hp' with hp' | ⟨e, hp'⟩
    · exact hcrN _ hp'
    · exact hrdN _ hp'
  · intro q hnew hq kd hk kd' hk'
    have hm := strDelay_new hq hnew
    exact I.occ_new_unique hF hB (by simp only; omega) hq hm.1 hk hk'

end Str

end SymPlGH.Paper.Section14Record
