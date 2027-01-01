module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelSteps
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold

/-!
# The labels of the contents of the faces of the entrance

Every sector, every pair of sectors and every face content of the entrance with forms is written with its items and an
anchored state whose joins keep the labels of the letters, its target letters carrying the labels of the ports of its
items (`entranceWithForms_faces_lab`), given that the labels of the ports are symmetric under duals, that the codes of
the legs of the boxes carry the labels of their words, and that a node and its dual carry the labels of a cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}
variable {W : Type} {pl : ℕ × Bool → ℕ → W} {mk : ℕ → W} {none₀ : W}

variable (Cat K L pl mk) in
/-- **The records before the final one, with labels.** -/
def PreL (r : Record) : Prop := PreF Cat K L r ∧ MkBox Cat pl mk r

theorem PreL.of_extends {r r' : Record} (h : Extends r r') (hp : PreL Cat K L pl mk r') : PreL Cat K L pl mk r :=
  ⟨hp.1.of_extends h, hp.2.of_extends h⟩

theorem boxStep_labC (banks : List ℕ) (base₀ : ℕ) (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) (hp : PreL Cat K L pl mk (boxStep banks base₀ R Lo tag t g r).1) :
    LabIs Cat K L pl mk none₀ (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) := by
  have hmem : ENode.fixed t [] g ∈ (boxStep banks base₀ R Lo tag t g r).1.exprs := by
    show ENode.fixed t [] g ∈ (r.pushExprs _).exprs
    rw [Record.pushExprs_exprs]; simp
  have hc := hp.1.2 _ hmem
  simp only [PlusCatalogue.NodeCovered] at hc
  rw [show (boxStep banks base₀ R Lo tag t g r).1.program = r.program from Record.pushExprs_program _ _] at hc
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
  exact boxStep_labM banks base₀ R Lo tag t g r k hk hg hp.2

variable (Cat K L pl mk none₀) in
/-- **A sector with labels**: the cup of its incidence leg, or an anchored state with labels. -/
def SecLab (r : Record) (i m o k : ℕ) : Prop :=
  (m ≠ 1 ∧ k = 0 ∧ CupIs Cat K L r i (keepDual m o k)) ∨
    ((m = 1 ∨ k ≠ 0) ∧ LabIs Cat K L pl mk none₀ r i (Item.node (keepDual m o k) false :: secTail m o k))

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- The node of the program of the entrance at a position of a site. -/
theorem baseGetD_site (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < nodesPerSite (halfDegree x v)) :
    (entranceBase C x wt K banks).program.getD (siteOffset x v + j) .empty =
      siteNode C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v) j := by
  obtain ⟨hi, he⟩ := efWord_of_get C x wt _ _ (efProgram_node C x wt v j hj)
  show ((entranceAt C x wt).program ++ _).getD _ _ = _
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi, he]

/-- **The incidence leg of a sector is the dual of the leaf of its wire `W_{s,1}`.** -/
theorem baseGetD_keepDual (v : PublicExteriorSite (seedGraph x)) {k : ℕ} (hk : k < halfDegree x v) :
    (entranceBase C x wt K banks).program.getD (keepDual (halfDegree x v) (siteOffset x v) k) .empty =
      .dual (keepNode (halfDegree x v) (siteOffset x v) k) := by
  unfold keepDual keepNode
  split_ifs with h0 h2
  · rw [baseGetD_site C x wt banks v _ (by unfold nodesPerSite; omega)]
    unfold siteNode
    split_ifs <;> first | omega | (congr 1; omega) | rfl
  · rw [Nat.add_assoc, baseGetD_site C x wt banks v _ (by unfold nodesPerSite; omega)]
    unfold siteNode
    split_ifs <;> first | omega | (congr 1; omega)
  · rw [show siteOffset x v + 3 * halfDegree x v - 1 + k = siteOffset x v + (3 * halfDegree x v - 1 + k) by omega,
      baseGetD_site C x wt banks v _ (by unfold nodesPerSite; omega)]
    unfold siteNode
    split_ifs <;> first | omega | (congr 1; omega)

/-- The dual node of the class wire `W_{s,m}` of a site. -/
theorem baseGetD_classDual (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    (entranceBase C x wt K banks).program.getD (siteOffset x v + (halfDegree x v + j)) .empty =
      .dual (siteOffset x v + j) := by
  rw [baseGetD_site C x wt banks v _ (by unfold nodesPerSite; omega)]
  unfold siteNode
  split_ifs <;> first | omega | (congr 1; omega)

variable (hC : EntranceClassWires C)
  (hs : DualSymm (Cat.plusProgram (entranceBase C x wt K banks).program) pl)
  (hD : ∀ q qd, (entranceBase C x wt K banks).program.getD qd .empty = .dual q →
    portLetters pl (Cat.plusProgram (entranceBase C x wt K banks).program)
      (Cat.ports (entranceBase C x wt K banks).program [Item.node q false, Item.node qd false]) =
    capLabels (Cat.plusProgram (entranceBase C x wt K banks).program) pl
      (Cat.flatAddr (entranceBase C x wt K banks).program q, true))
include hC hs hD

theorem sectorStep_lab (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hkm : k < halfDegree x v) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreL Cat K L pl mk
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1) :
    SecLab Cat K L pl mk none₀
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2.node
      (halfDegree x v) (siteOffset x v) k := by
  have hkd := keepDual_lt (C := C) (wt := wt) v hkm
  set s := shoreSide v with hs'
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
  have hlen : (entranceAt C x wt).program.length ≤ r.program.length := by
    rw [hr]; simp [entranceBase]
  have wc : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + j) = [(C.classWire s m j, false)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt j (by unfold nodesPerSite; omega))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + (m + j)) = [(C.classWire s m j, true)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt (m + j) (by unfold nodesPerSite; omega))]; exact efWord_classDual C x wt v j h1 h2
  have wo : r.program.word o = [(C.readoutWire (wt v), true)] := by
    rw [hr, baseWord_lt (by simpa using lt 0 (by unfold nodesPerSite; omega))]; exact efWord_readout C x wt v
  have wi : r.program.word (keepDual m o k) = [(C.classWire s 1 1, true)] := by
    rw [hr, baseWord_lt hkd]; exact efWord_keepDual C x wt hC v k hkm
  unfold sectorStep at hp ⊢
  split_ifs at hp ⊢ with h1 h0 h2
  · right
    refine ⟨Or.inl h1, ?_⟩
    have hk0 : k = 0 := by omega
    have hg : ∀ q ∈ [o + 2, o], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show o + 2 = o + (m + 1) by omega, wcd 1 le_rfl (by omega)]; rfl
      · rw [wo]; rfl
    have := boxStep_labC (Cat := Cat) (L := L) (none₀ := none₀) banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v))
      (B.wTag (wt v)) (C.wbox (wt v)) [o + 2, o] r hg hp
    rw [show secTail m o k = [Item.node o false] by simp [secTail, h1],
      show keepDual m o k = o + 2 by simp [keepDual, hk0, h1]]
    exact this
  · left
    exact ⟨h1, h0, cupStep_is _ r (by omega) (by rw [wi]; rfl)⟩
  · right
    refine ⟨Or.inr h0, ?_⟩
    set b0 := boxStep banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1))
      (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r
    have hb0 : StepOK b0.1 b0 := ⟨Extends.refl _, (boxStep_ok K banks _ _ _ _ _ _ r).1.2⟩
    have hext := (rotStep_ok K ops (o + m + (k + 1)) 1 hb0).1.1
    have hg : ∀ q ∈ [o + k + 1, keepDual m o k, o + m + k], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [show o + k + 1 = o + (k + 1) by omega, wc (k + 1) (by omega) (by omega)]; rfl
      · rw [wi]; rfl
      · rw [show o + m + k = o + (m + k) by omega, wcd k (by omega) (by omega)]; rfl
    have hb := boxStep_labC (Cat := Cat) (L := L) (none₀ := none₀) banks (bankBase C x wt) (B.sR s m (k + 1))
      (B.sL s m (k + 1)) (B.sTag s m (k + 1)) (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r hg
      (hp.of_extends hext)
    have hb0p : b0.1.program = r.program := Record.pushExprs_program _ _
    have := rotStep_lab ops (o + m + (k + 1)) (by rw [hb0p, hr]; exact hs) hb hp.1.1
    rw [show secTail m o k = [Item.node (o + m + k) false, Item.node (o + k + 1) false] by simp [secTail, h1, h0, h2]]
    simpa using this
  · right
    refine ⟨Or.inr h0, ?_⟩
    have hkm' : k + 1 = m := by omega
    set a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r)
    set bb := boxStep banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1
    set j := juxtStep banks (bankBase C x wt) ops a.2 bb
    have hbox := boxStep_ok K banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r
    have ha := rotStep_ok K ops (o + 2 * m) 1 (⟨Extends.refl _, hbox.1.2⟩ : StepOK _ (boxStep banks (bankBase C x wt)
      (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r))
    have hbb := boxStep_ok K banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1
    have hj := juxtStep_ok K banks (bankBase C x wt) ops a.2 (⟨Extends.refl _, hbb.1.2⟩ : StepOK bb.1 bb)
      (lt_of_lt_of_le ha.1.2 hbb.1.1.length_le)
    have hc := closeStep_ok K 2 (o + m) (⟨Extends.refl _, hj.1.2⟩ : StepOK j.1 j)
    have hpj := hp.of_extends hc.1.1
    have hpbb := hpj.of_extends hj.1.1
    have hpa := hpbb.of_extends hbb.1.1
    have hpb := hpa.of_extends ha.1.1
    have hbp : (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r).1.program = r.program := Record.pushExprs_program _ _
    have hap : a.1.program = r.program := ha.1.1.program
    have hg : ∀ q ∈ [o + m, keepDual m o k, o + 2 * m - 1], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [wc m (by omega) le_rfl]; rfl
      · rw [wi]; rfl
      · rw [show o + 2 * m - 1 = o + (m + (m - 1)) by omega, wcd (m - 1) (by omega) (by omega)]; rfl
    have hg' : ∀ q ∈ [o + 2 * m, o], (a.1.program.word q).length = 1 := by
      intro q hq
      rw [hap]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]; rfl
      · rw [wo]; rfl
    have h1' := boxStep_labC (Cat := Cat) (L := L) (none₀ := none₀) banks (bankBase C x wt) (B.sR s m m)
      (B.sL s m m) (B.sTag s m m) (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r hg hpb
    have h2' := rotStep_lab ops (o + 2 * m) (by rw [hbp, hr]; exact hs) h1' hpa.1.1
    have h3' := boxStep_labC (Cat := Cat) (L := L) (none₀ := none₀) banks (bankBase C x wt) (B.wR (wt v))
      (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v)) [o + 2 * m, o] a.1 hg' hpbb
    have h4' := juxtStep_lab banks (bankBase C x wt) ops a.2 (rf := bb) (h2'.ext hbb.1.1) h3'
    have hjp : j.1.program = r.program := hj.1.1.program.trans (hbb.1.1.program.trans hap)
    have h5' := closeStep_lab 2 (o + m) (rf := j)
      (c1 := [Item.node (keepDual m o k) false, Item.node (o + 2 * m - 1) false])
      (d1 := [Item.node (o + m) false, Item.node (o + 2 * m) false]) (d2 := [Item.node o false])
      (by simpa using h4') hp.1.1 rfl (by rw [hjp]; exact lt_of_lt_of_le (lt m (by unfold nodesPerSite; omega)) hlen)
      (by
        rw [hjp]
        simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wc m (by omega) le_rfl, show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]
        rfl)
      (by
        rw [hjp, hr]
        apply hD
        rw [show o + 2 * m = o + (m + m) by omega]
        exact baseGetD_classDual C x wt banks v (by omega) le_rfl)
    rw [show secTail m o k = [Item.node (o + 2 * m - 1) false, Item.node o false] by simp [secTail, h1, h0, h2]]
    simpa using h5'

theorem dartStep_lab (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreL Cat K L pl mk (dartStep C x wt ops B banks d r).1) :
    SecLab Cat K L pl mk none₀ (dartStep C x wt ops B banks d r).1 (dartStep C x wt ops B banks d r).2.node
      (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) :=
  sectorStep_lab C x wt ops B banks hC hs hD (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd) r hr hp

omit hC in
/-- **The juxtaposition of a state with a sector, closed on the wire `W_{s,1}` of the sector, with labels.** -/
theorem closeSector_lab (f₁ : BVForm) {rf : Record × BVForm} {l₀ : List Item} {q m o k : ℕ} (i : ℕ)
    (h₁ : LabIs Cat K L pl mk none₀ rf.1 f₁.node (l₀ ++ [Item.node q false]))
    (h₂ : SecLab Cat K L pl mk none₀ rf.1 rf.2.node m o k)
    (hA : Agree K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1) (hi : i = l₀.length)
    (hq : q < rf.1.program.length) (hr : rf.1.program = (entranceBase C x wt K banks).program)
    (hw : itemsWord rf.1.program [Item.node q false, Item.node (keepDual m o k) false] =
      rf.1.program.word q ++ WordNode.dualWord (rf.1.program.word q))
    (hdual : (entranceBase C x wt K banks).program.getD (keepDual m o k) .empty = .dual q) :
    LabIs Cat K L pl mk none₀ (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1
      (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).2.node (l₀ ++ secTail m o k) := by
  have hjp : (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program = rf.1.program :=
    (juxtStep_eq banks (bankBase C x wt) ops f₁ rf).1 ▸ Record.pushExprs_program _ _
  have hL : portLetters pl (Cat.plusProgram (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program)
      (Cat.ports (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program [Item.node q false, Item.node (keepDual m o k) false]) =
      capLabels (Cat.plusProgram (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program) pl
        (Cat.flatAddr (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program q, true) := by
    rw [hjp, hr]; exact hD _ _ hdual
  rcases h₂ with ⟨h1, h0, hc⟩ | ⟨h1, hn⟩
  · have hj := juxtCup_lab banks (bankBase C x wt) ops f₁ h₁ hc
    have := closeCup_lab i q (by rw [hjp, hr]; exact hs) hj hA hi (by rw [hjp]; exact hq) (by rw [hjp]; exact hw)
      hL
    rwa [show secTail m o k = [Item.node (keepDual m o k) true] by simp [secTail, h1, h0]]
  · have hj := juxtStep_lab banks (bankBase C x wt) ops f₁ h₁ hn
    exact closeStep_lab i q (c1 := l₀) (d1 := [Item.node q false, Item.node (keepDual m o k) false])
      (d2 := secTail m o k) (by simpa using hj) hA hi (by rw [hjp]; exact hq) (by rw [hjp]; exact hw) hL

theorem pairStep_lab (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false)
    (hL : icol x dL = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreL Cat K L pl mk (pairStep C x wt ops B banks dR dL r).1) :
    LabIs Cat K L pl mk none₀ (pairStep C x wt ops B banks dR dL r).1 (pairStep C x wt ops B banks dR dL r).2.node
      (dartTail x dR ++ dartTail x dL) := by
  have hlen : (entranceAt C x wt).program.length ≤ r.program.length := by rw [hr]; simp [entranceBase]
  obtain ⟨wR, wRd, ltR, ltRd⟩ := word_dartKeep C x wt (banks := banks) hC dR hR hr
  obtain ⟨wL, wLd, ltL, ltLd⟩ := word_dartKeep C x wt (banks := banks) hC dL hL hr
  set e0 := boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  set e := rotStep ops (dartKeepDual x dR) 1 e0
  set sR := dartStep C x wt ops B banks dR e.1
  set c₁ := closeStep 1 (dartKeep x dR) (juxtStep banks (bankBase C x wt) ops e.2 sR)
  set r₁ := rotStep ops (dartKeepDual x dL) 1 c₁
  set sL := dartStep C x wt ops B banks dL r₁.1
  have he0 := boxStep_ok K banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r
  have he := rotStep_ok K ops (dartKeepDual x dR) 1 (⟨Extends.refl _, he0.1.2⟩ : StepOK e0.1 e0)
  have hsR := (dartStep_val C x wt K ops B banks dR e.1).1
  have hj₁ := juxtStep_ok K banks (bankBase C x wt) ops e.2 (⟨Extends.refl _, hsR.2⟩ : StepOK sR.1 sR)
    (lt_of_lt_of_le he.1.2 hsR.1.length_le)
  have hc₁ := closeStep_ok K 1 (dartKeep x dR)
    (⟨Extends.refl _, hj₁.1.2⟩ : StepOK _ (juxtStep banks (bankBase C x wt) ops e.2 sR))
  have hr₁ := rotStep_ok K ops (dartKeepDual x dL) 1 (⟨Extends.refl _, hc₁.1.2⟩ : StepOK c₁.1 c₁)
  have hsL := (dartStep_val C x wt K ops B banks dL r₁.1).1
  have hj₂ := juxtStep_ok K banks (bankBase C x wt) ops r₁.2 (⟨Extends.refl _, hsL.2⟩ : StepOK sL.1 sL)
    (lt_of_lt_of_le hr₁.1.2 hsL.1.length_le)
  have hc₂ := closeStep_ok K (dartItems x dR).length (dartKeep x dL)
    (⟨Extends.refl _, hj₂.1.2⟩ : StepOK _ (juxtStep banks (bankBase C x wt) ops r₁.2 sL))
  have hfin : (pairStep C x wt ops B banks dR dL r) =
      closeStep (dartItems x dR).length (dartKeep x dL) (juxtStep banks (bankBase C x wt) ops r₁.2 sL) := rfl
  rw [hfin] at hp ⊢
  have hpj₂ := hp.of_extends hc₂.1.1
  have hpsL := hpj₂.of_extends hj₂.1.1
  have hpr₁ := hpsL.of_extends hsL.1
  have hpc₁ := hpr₁.of_extends hr₁.1.1
  have hpj₁ := hpc₁.of_extends hc₁.1.1
  have hpsR := hpj₁.of_extends hj₁.1.1
  have hpe := hpsR.of_extends hsR.1
  have hpe0 := hpe.of_extends he.1.1
  have pe0 : e0.1.program = r.program := he0.1.1.program
  have pe : e.1.program = r.program := he.1.1.program.trans pe0
  have psR : sR.1.program = r.program := hsR.1.program.trans pe
  have pc₁ : c₁.1.program = r.program := hc₁.1.1.program.trans (hj₁.1.1.program.trans psR)
  have pr₁ : r₁.1.program = r.program := hr₁.1.1.program.trans pc₁
  have psL : sL.1.program = r.program := hsL.1.program.trans pr₁
  have hdR := baseGetD_keepDual (K := K) C x wt banks (dartSite x dR) (ef_sectorIndex_lt x dR hR)
  have hdL := baseGetD_keepDual (K := K) C x wt banks (dartSite x dL) (ef_sectorIndex_lt x dL hL)
  have h0 := boxStep_labC (Cat := Cat) (L := L) (none₀ := none₀) banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox
    [dartKeep x dR, dartKeep x dL] r (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [wR]; rfl
      · rw [wL]; rfl) hpe0
  have h1 := rotStep_lab ops (dartKeepDual x dR) (by rw [pe0, hr]; exact hs) h0 hpe.1.1
  have h2 := dartStep_lab (none₀ := none₀) C x wt ops B banks hC hs hD dR hR e.1 (by rw [pe]; exact hr) hpsR
  have h3 := closeSector_lab C x wt ops banks hs hD (l₀ := [Item.node (dartKeep x dL) false]) e.2 1
    (by simpa using h1.ext hsR.1) h2 hpc₁.1.1 rfl (by rw [psR]; omega) (by rw [psR]; exact hr)
    (by rw [psR]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wR]; simp only [dartKeepDual] at wRd; rw [wRd]; rfl) hdR
  have h4 := rotStep_lab ops (dartKeepDual x dL) (by rw [pc₁, hr]; exact hs) h3 hpr₁.1.1
  have h5 := dartStep_lab (none₀ := none₀) C x wt ops B banks hC hs hD dL hL r₁.1 (by rw [pr₁]; exact hr) hpsL
  have h6 := closeSector_lab C x wt ops banks hs hD (l₀ := dartTail x dR) r₁.2 (dartItems x dR).length
    (h4.ext hsL.1) h5 hp.1.1 (length_dartTail x dR hR).symm (by rw [psL]; omega) (by rw [psL]; exact hr)
    (by rw [psL]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wL]; simp only [dartKeepDual] at wLd; rw [wLd]; rfl) hdL
  exact h6

theorem pairsRest_lab :
    ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) (acc : List Item), (∀ d ∈ l, icol x d = false) →
      rf.1.program = (entranceBase C x wt K banks).program → LabIs Cat K L pl mk none₀ rf.1 rf.2.node acc →
      PreL Cat K L pl mk (pairsRest C x wt ops B banks l rf).1 →
      LabIs Cat K L pl mk none₀ (pairsRest C x wt ops B banks l rf).1 (pairsRest C x wt ops B banks l rf).2.node
        (acc ++ pairsItems x l)
  | dR :: dL :: l, rf, acc, hcol, hr, hn, hp => by
    have hps := pairStep_val C x wt K ops B banks dR dL rf.1
    have hj := juxtStep_ok K banks (bankBase C x wt) ops rf.2
      (⟨Extends.refl _, hps.1.2⟩ : StepOK (pairStep C x wt ops B banks dR dL rf.1).1 (pairStep C x wt ops B banks dR dL rf.1))
      (lt_of_lt_of_le hn.1.1 hps.1.1.length_le)
    have hrest := pairsRest_spec_ext C x wt ops B banks l
      (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1))
    simp only [pairsRest] at hp ⊢
    have hpj := hp.of_extends hrest
    have hpp := hpj.of_extends hj.1.1
    have hpair := pairStep_lab (none₀ := none₀) C x wt ops B banks hC hs hD dR dL (hcol dR (by simp)) (hcol dL (by simp)) rf.1 hr hpp
    have h1 := juxtStep_lab banks (bankBase C x wt) ops rf.2 (hn.ext hps.1.1) hpair
    have h2 := pairsRest_lab l _ (acc ++ (dartTail x dR ++ dartTail x dL)) (fun d hd => hcol d (by simp [hd]))
      (by rw [hj.1.1.program, hps.1.1.program, hr]) h1 hp
    simpa [pairsItems, List.append_assoc] using h2
  | [], rf, acc, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn
  | [_], rf, acc, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn

theorem faceStep_lab (d : Fin (board D x).dartCount)
    (hcol : ∀ e ∈ faceWalk x d, icol x e = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreL Cat K L pl mk (faceStep C x wt ops B banks d r).1) :
    LabIs Cat K L pl mk none₀ (faceStep C x wt ops B banks d r).1 (faceStep C x wt ops B banks d r).2.node
      (faceContentItems x d) := by
  unfold faceStep faceContentItems at *
  cases h : (faceWalk x d).reverse with
  | nil =>
    simp only [h] at hp ⊢
    exact boxStep_labC (Cat := Cat) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp
  | cons dR l =>
    cases l with
    | nil =>
      simp only [h] at hp ⊢
      exact boxStep_labC (Cat := Cat) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp
    | cons dL l =>
      simp only [h] at hp ⊢
      have hcol' : ∀ e ∈ dR :: dL :: l, icol x e = false := fun e he =>
        hcol e (List.mem_reverse.mp (by rw [h]; exact he))
      have hps := pairStep_val C x wt K ops B banks dR dL r
      have hpp := hp.of_extends (pairsRest_spec_ext C x wt ops B banks l _)
      have h1 := pairStep_lab (none₀ := none₀) C x wt ops B banks hC hs hD dR dL (hcol' dR (by simp)) (hcol' dL (by simp)) r hr hpp
      have h2 := pairsRest_lab (none₀ := none₀) C x wt ops B banks hC hs hD l _ _ (fun e he => hcol' e (by simp [he]))
        (by rw [hps.1.1.program, hr]) h1 hp
      simpa [pairsItems] using h2

omit hC hs hD in
theorem scalarsStep_lab : ∀ (cs : List ℕ) (rf : Record × BVForm) (items : List Item),
    LabIs Cat K L pl mk none₀ rf.1 rf.2.node items →
      LabIs Cat K L pl mk none₀ (scalarsStep cs rf).1 (scalarsStep cs rf).2.node items
  | [], rf, items, h => h
  | c :: cs, rf, items, h => by
    have := scalarsStep_lab cs (scalarStep c rf) items (scalarStep_lab c h)
    simpa [scalarsStep] using this

theorem facesStep_lab : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (∀ d ∈ ds, ∀ e ∈ faceWalk x d, icol x e = false) → r.program = (entranceBase C x wt K banks).program →
    PreL Cat K L pl mk (facesStep C x wt ops B banks first ds r).1 →
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
      LabIs Cat K L pl mk none₀ (facesStep C x wt ops B banks first ds r).1 f.2.2 (faceContentItems x d))
      (facesStep C x wt ops B banks first ds r).2.1 ds
  | _, [], r, _, _, _ => by simp [facesStep]
  | first, d :: ds, r, hcol, hr, hp => by
    have hf := (faceStep_val C x wt K ops B banks d r).1.1
    simp only [facesStep] at hp ⊢
    set rf := if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
      else faceStep C x wt ops B banks d r with hrf
    have hext : Extends (faceStep C x wt ops B banks d r).1 rf.1 := by
      rw [hrf]; split_ifs
      · exact scalarsStep_ext _ _
      · exact Extends.refl _
    have hrest := facesStep_ext C x wt ops B banks false ds rf.1
    have hpf := (hp.of_extends hrest).of_extends hext
    have h1 := faceStep_lab (none₀ := none₀) C x wt ops B banks hC hs hD d (hcol d (by simp)) r hr hpf
    have h2 : LabIs Cat K L pl mk none₀ rf.1 rf.2.node (faceContentItems x d) := by
      rw [hrf]; split_ifs
      · exact scalarsStep_lab _ _ _ h1
      · exact h1
    refine .cons (h2.ext hrest) ?_
    exact facesStep_lab false ds rf.1 (fun e he => hcol e (by simp [he]))
      (by rw [hext.program, hf.program, hr]) hp

/-- **The contents of the faces of the entrance with forms, with labels.** -/
theorem entranceWithForms_faces_lab (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
    (hM : MkBox Cat pl mk (entranceWithForms C x wt ops B banks)) :
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
      LabIs Cat K ((entranceWithForms C x wt ops B banks).exprLegs K) pl mk none₀ (entranceWithForms C x wt ops B banks)
        f.2.2 (faceContentItems x d))
      (entranceWithForms C x wt ops B banks).faces (faceStarts x) := by
  have hcol : ∀ d ∈ faceStarts x, ∀ e ∈ faceWalk x d, icol x e = false := fun d hd =>
    icol_faceWalk x d (start_props hd).1
  have hp : PreL Cat K ((entranceWithForms C x wt ops B banks).exprLegs K) pl mk
      (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1 :=
    ⟨⟨fun i _ => rfl, hcov⟩, hM⟩
  exact facesStep_lab (Cat := Cat) (K := K) (none₀ := none₀) C x wt ops B banks hC hs hD true (faceStarts x) _ hcol rfl hp

end Instance

end SymPlGH.Paper.Section14Record
