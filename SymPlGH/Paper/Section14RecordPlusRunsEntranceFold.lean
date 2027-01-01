module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSteps
public import SymPlGH.Paper.Section14RecordEntranceFormsSoundFaces

/-!
# The strands of the contents of the faces of the entrance

Every sector of the entrance with forms is written with its items and an anchored state, or (at the first corner of a
vertex of half-degree at least two) as the cup of its incidence leg (`sectorStep_is`); every pair of sectors and every
face content is written with its items and an anchored state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (L : ℕ → Option (List Item × List Item))

/-- **The records before the final one**: the items `L` agree with theirs and every node is covered by the
catalogue. -/
def PreF (r : Record) : Prop := Agree K L r ∧ ∀ e ∈ r.exprs, Cat.NodeCovered r.program K e

variable {Cat K L}

theorem PreF.of_extends {r r' : Record} (h : Extends r r') (hp : PreF Cat K L r') : PreF Cat K L r := by
  refine ⟨hp.1.of_extends h, fun e he => ?_⟩
  obtain ⟨es, rfl⟩ := h
  have := hp.2 e (by rw [Record.pushExprs_exprs]; exact List.mem_append_left _ he)
  rwa [Record.pushExprs_program] at this

theorem boxStep_isC (banks : List ℕ) (base₀ : ℕ) (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) (hp : PreF Cat K L (boxStep banks base₀ R Lo tag t g r).1) :
    NodeIs Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) := by
  have hmem : ENode.fixed t [] g ∈ (boxStep banks base₀ R Lo tag t g r).1.exprs := by
    show ENode.fixed t [] g ∈ (r.pushExprs _).exprs
    rw [Record.pushExprs_exprs]; simp
  have hc := hp.2 _ hmem
  simp only [PlusCatalogue.NodeCovered] at hc
  rw [show (boxStep banks base₀ R Lo tag t g r).1.program = r.program from Record.pushExprs_program _ _] at hc
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
  exact boxStep_is banks base₀ R Lo tag t g r k hk hg

/-! ## The sectors -/

/-- **The items of a sector after its incidence leg**, as its content writes them. -/
def secTail (m o k : ℕ) : List Item :=
  if m = 1 then [Item.node o false]
  else if k = 0 then [Item.node (keepDual m o k) true]
  else if k + 1 < m then [Item.node (o + m + k) false, Item.node (o + k + 1) false]
  else [Item.node (o + 2 * m - 1) false, Item.node o false]

/-- **A sector written as an anchored state or as the cup of its incidence leg.** -/
def SecIs (r : Record) (i m o k : ℕ) : Prop :=
  (m ≠ 1 ∧ k = 0 ∧ CupIs Cat K L r i (keepDual m o k)) ∨
    ((m = 1 ∨ k ≠ 0) ∧ NodeIs Cat K L r i (Item.node (keepDual m o k) false :: secTail m o k))

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem sectorStep_is (hC : EntranceClassWires C) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hkm : k < halfDegree x v) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1) :
    SecIs (Cat := Cat) (K := K) (L := L)
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2.node
      (halfDegree x v) (siteOffset x v) k := by
  have hkd := keepDual_lt (C := C) (wt := wt) v hkm
  set s := shoreSide v with hs
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
  have hnps : nodesPerSite m = 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1) := rfl
  have hlen : (entranceAt C x wt).program.length ≤ r.program.length := by
    rw [hr]; simp [entranceBase]
  have wc : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + j) = [(C.classWire s m j, false)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt j (by omega))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + (m + j)) = [(C.classWire s m j, true)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt (m + j) (by omega))]; exact efWord_classDual C x wt v j h1 h2
  have wo : r.program.word o = [(C.readoutWire (wt v), true)] := by
    rw [hr, baseWord_lt (by simpa using lt 0 (by omega))]; exact efWord_readout C x wt v
  have wi : r.program.word (keepDual m o k) = [(C.classWire s 1 1, true)] := by
    rw [hr, baseWord_lt hkd]; exact efWord_keepDual C x wt hC v k hkm
  unfold sectorStep at hp ⊢
  split_ifs at hp ⊢ with h1 h0 h2
  · -- a vertex of half-degree one: the box of the weight
    right
    refine ⟨Or.inl h1, ?_⟩
    have hk0 : k = 0 := by omega
    have hg : ∀ q ∈ [o + 2, o], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show o + 2 = o + (m + 1) by omega, wcd 1 le_rfl (by omega)]; rfl
      · rw [wo]; rfl
    have := boxStep_isC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v))
      (C.wbox (wt v)) [o + 2, o] r hg hp
    rw [show secTail m o k = [Item.node o false] by simp [secTail, h1],
      show keepDual m o k = o + 2 by simp [keepDual, hk0, h1]]
    exact this
  · -- the first corner: the cup of the incidence leg
    left
    refine ⟨h1, h0, ?_⟩
    exact cupStep_is _ r (by omega) (by rw [wi]; rfl)
  · -- a middle corner: the split box, rotated
    right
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
    have hb := boxStep_isC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1))
      (B.sTag s m (k + 1)) (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r hg (hp.of_extends hext)
    have := rotStep_is ops (o + m + (k + 1)) hb hp.1
    rw [show secTail m o k = [Item.node (o + m + k) false, Item.node (o + k + 1) false] by simp [secTail, h1, h0, h2]]
    simpa using this
  · -- the last corner: the split box, rotated, closed against the box of the weight
    right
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
    have h1' := boxStep_isC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m)
      (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r hg hpb
    have h2' := rotStep_is ops (o + 2 * m) h1' hpa.1
    have h3' := boxStep_isC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v))
      (C.wbox (wt v)) [o + 2 * m, o] a.1 hg' hpbb
    have h4' := juxtStep_is banks (bankBase C x wt) ops a.2 (rf := bb) (h2'.ext hbb.1.1) h3'
    have hjp : j.1.program = r.program := hj.1.1.program.trans (hbb.1.1.program.trans hap)
    have h5' := closeStep_is 2 (o + m) (rf := j)
      (c1 := [Item.node (keepDual m o k) false, Item.node (o + 2 * m - 1) false])
      (d1 := [Item.node (o + m) false, Item.node (o + 2 * m) false]) (d2 := [Item.node o false])
      (by simpa using h4') hp.1 rfl (by rw [hjp]; exact lt_of_lt_of_le (lt m (by omega)) hlen)
      (by
        rw [hjp]
        simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wc m (by omega) le_rfl, show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]
        rfl)
    rw [show secTail m o k = [Item.node (o + 2 * m - 1) false, Item.node o false] by simp [secTail, h1, h0, h2]]
    simpa using h5'

theorem length_secTail {m o k : ℕ} (hk : k < m) : (secTail m o k).length = (sectorItems o m k).length := by
  unfold secTail sectorItems
  by_cases h1 : m = 1
  · subst h1; have : k = 0 := by omega
    subst this; simp
  · by_cases h0 : k = 0
    · subst h0; simp [h1, show ¬ (0 + 1 = m) by omega, show 0 + 1 < m by omega]
    · by_cases h2 : k + 1 < m
      · simp [h1, h0, h2, show 1 ≤ k by omega, show ¬ (k + 1 = m) by omega]
      · simp [h1, h0, h2, show 1 ≤ k by omega, show k + 1 = m by omega]

/-- The items of the sector of an unshaded dart after its incidence leg. -/
def dartTail (d : Fin (board D x).dartCount) : List Item :=
  secTail (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d)

theorem length_dartTail (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    (dartTail x d).length = (dartItems x d).length :=
  length_secTail (ef_sectorIndex_lt x d hd)

theorem dartStep_is (hC : EntranceClassWires C) (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (dartStep C x wt ops B banks d r).1) :
    SecIs (Cat := Cat) (K := K) (L := L) (dartStep C x wt ops B banks d r).1 (dartStep C x wt ops B banks d r).2.node
      (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) :=
  sectorStep_is C x wt ops B banks hC (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd) r hr hp

/-- **The juxtaposition of a state with a sector, closed on the wire `W_{s,1}` of the sector.** -/
theorem closeSector_is (f₁ : BVForm) {rf : Record × BVForm} {l₀ : List Item} {q m o k : ℕ} (i : ℕ)
    (h₁ : NodeIs Cat K L rf.1 f₁.node (l₀ ++ [Item.node q false])) (h₂ : SecIs (Cat := Cat) (K := K) (L := L) rf.1 rf.2.node m o k)
    (hA : Agree K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1) (hi : i = l₀.length)
    (hq : q < rf.1.program.length)
    (hw : itemsWord rf.1.program [Item.node q false, Item.node (keepDual m o k) false] =
      rf.1.program.word q ++ WordNode.dualWord (rf.1.program.word q)) :
    NodeIs Cat K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1
      (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).2.node (l₀ ++ secTail m o k) := by
  have hjp : (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program = rf.1.program :=
    (juxtStep_eq banks (bankBase C x wt) ops f₁ rf).1 ▸ Record.pushExprs_program _ _
  rcases h₂ with ⟨h1, h0, hc⟩ | ⟨h1, hn⟩
  · have hj := juxtCup_is banks (bankBase C x wt) ops f₁ h₁ hc
    have := closeCup_is i q hj hA hi (by rw [hjp]; exact hq) (by rw [hjp]; exact hw)
    rwa [show secTail m o k = [Item.node (keepDual m o k) true] by simp [secTail, h1, h0]]
  · have hj := juxtStep_is banks (bankBase C x wt) ops f₁ h₁ hn
    exact closeStep_is i q (c1 := l₀) (d1 := [Item.node q false, Item.node (keepDual m o k) false])
      (d2 := secTail m o k) (by simpa using hj) hA hi (by rw [hjp]; exact hq) (by rw [hjp]; exact hw)

theorem word_dartKeep (hC : EntranceClassWires C) (d : Fin (board D x).dartCount) (hd : icol x d = false) {r : Record}
    (hr : r.program = (entranceBase C x wt K banks).program) :
    r.program.word (dartKeep x d) = [(C.classWire (shoreSide (dartSite x d)) 1 1, false)] ∧
    r.program.word (dartKeepDual x d) = [(C.classWire (shoreSide (dartSite x d)) 1 1, true)] ∧
    dartKeep x d < (entranceAt C x wt).program.length ∧ dartKeepDual x d < (entranceAt C x wt).program.length := by
  have hk := ef_sectorIndex_lt x d hd
  have h1 := keepNode_lt (C := C) (wt := wt) (dartSite x d) hk
  have h2 := keepDual_lt (C := C) (wt := wt) (dartSite x d) hk
  refine ⟨?_, ?_, h1, h2⟩
  · unfold dartKeep; rw [hr, baseWord_lt h1]; exact efWord_keepNode C x wt hC (dartSite x d) _ hk
  · unfold dartKeepDual; rw [hr, baseWord_lt h2]; exact efWord_keepDual C x wt hC (dartSite x d) _ hk

/-- **A pair of sectors** is written with its items, those of the sector of the right shore after its incidence leg
followed by those of the sector of the left shore, and an anchored state. -/
theorem pairStep_is (hC : EntranceClassWires C) (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false)
    (hL : icol x dL = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (pairStep C x wt ops B banks dR dL r).1) :
    NodeIs Cat K L (pairStep C x wt ops B banks dR dL r).1 (pairStep C x wt ops B banks dR dL r).2.node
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
  -- the box of the edge, rotated
  have h0 := boxStep_isC (Cat := Cat) (L := L) banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox
    [dartKeep x dR, dartKeep x dL] r (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [wR]; rfl
      · rw [wL]; rfl) hpe0
  have h1 := rotStep_is ops (dartKeepDual x dR) h0 hpe.1
  -- the sector of the right shore, closed
  have h2 := dartStep_is C x wt ops B banks hC dR hR e.1 (by rw [pe]; exact hr) hpsR
  have h3 := closeSector_is C x wt ops banks (l₀ := [Item.node (dartKeep x dL) false]) e.2 1
    (by simpa using h1.ext hsR.1) h2 hpc₁.1 rfl (by rw [psR]; omega)
    (by rw [psR]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wR]; simp only [dartKeepDual] at wRd; rw [wRd]; rfl)
  -- rotated
  have h4 := rotStep_is ops (dartKeepDual x dL) h3 hpr₁.1
  -- the sector of the left shore, closed
  have h5 := dartStep_is C x wt ops B banks hC dL hL r₁.1 (by rw [pr₁]; exact hr) hpsL
  have h6 := closeSector_is C x wt ops banks (l₀ := dartTail x dR) r₁.2 (dartItems x dR).length
    (h4.ext hsL.1) h5 hp.1 (length_dartTail x dR hR).symm (by rw [psL]; omega)
    (by rw [psL]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wL]; simp only [dartKeepDual] at wLd; rw [wLd]; rfl)
  exact h6

/-- The items of the pairs of a list of darts, taken two at a time. -/
def pairsItems : List (Fin (board D x).dartCount) → List Item
  | dR :: dL :: l => dartTail x dR ++ dartTail x dL ++ pairsItems l
  | _ => []

/-- **The items of the content of a face.** -/
def faceContentItems (d : Fin (board D x).dartCount) : List Item :=
  match (faceWalk x d).reverse with
  | dR :: dL :: l => pairsItems x (dR :: dL :: l)
  | _ => []

theorem pairsRest_spec_ext : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    Extends rf.1 (pairsRest C x wt ops B banks l rf).1
  | dR :: dL :: l, rf => by
    have hps := pairStep_val C x wt K ops B banks dR dL rf.1
    have hj : Extends (pairStep C x wt ops B banks dR dL rf.1).1
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).1 :=
      ⟨_, (juxtStep_eq banks (bankBase C x wt) ops rf.2 _).1⟩
    exact hps.1.1.trans (hj.trans (pairsRest_spec_ext l _))
  | [], rf => Extends.refl _
  | [_], rf => Extends.refl _

theorem pairsRest_is (hC : EntranceClassWires C) :
    ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) (acc : List Item), (∀ d ∈ l, icol x d = false) →
      rf.1.program = (entranceBase C x wt K banks).program → NodeIs Cat K L rf.1 rf.2.node acc →
      PreF Cat K L (pairsRest C x wt ops B banks l rf).1 →
      NodeIs Cat K L (pairsRest C x wt ops B banks l rf).1 (pairsRest C x wt ops B banks l rf).2.node
        (acc ++ pairsItems x l)
  | dR :: dL :: l, rf, acc, hcol, hr, hn, hp => by
    have hps := pairStep_val C x wt K ops B banks dR dL rf.1
    have hj := juxtStep_ok K banks (bankBase C x wt) ops rf.2
      (⟨Extends.refl _, hps.1.2⟩ : StepOK (pairStep C x wt ops B banks dR dL rf.1).1 (pairStep C x wt ops B banks dR dL rf.1))
      (lt_of_lt_of_le hn.1 hps.1.1.length_le)
    have hrest := pairsRest_spec_ext C x wt ops B banks l
      (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1))
    simp only [pairsRest] at hp ⊢
    have hpj := hp.of_extends hrest
    have hpp := hpj.of_extends hj.1.1
    have hpair := pairStep_is C x wt ops B banks hC dR dL (hcol dR (by simp)) (hcol dL (by simp)) rf.1 hr hpp
    have h1 := juxtStep_is banks (bankBase C x wt) ops rf.2 (hn.ext hps.1.1) hpair
    have h2 := pairsRest_is hC l _ (acc ++ (dartTail x dR ++ dartTail x dL)) (fun d hd => hcol d (by simp [hd]))
      (by rw [hj.1.1.program, hps.1.1.program, hr]) h1 hp
    simpa [pairsItems, List.append_assoc] using h2
  | [], rf, acc, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn
  | [_], rf, acc, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn

theorem faceStep_is (hC : EntranceClassWires C) (d : Fin (board D x).dartCount)
    (hcol : ∀ e ∈ faceWalk x d, icol x e = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (faceStep C x wt ops B banks d r).1) :
    NodeIs Cat K L (faceStep C x wt ops B banks d r).1 (faceStep C x wt ops B banks d r).2.node (faceContentItems x d) := by
  unfold faceStep faceContentItems at *
  cases h : (faceWalk x d).reverse with
  | nil =>
    simp only [h] at hp ⊢
    exact boxStep_isC (Cat := Cat) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp
  | cons dR l =>
    cases l with
    | nil =>
      simp only [h] at hp ⊢
      exact boxStep_isC (Cat := Cat) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp
    | cons dL l =>
      simp only [h] at hp ⊢
      have hcol' : ∀ e ∈ dR :: dL :: l, icol x e = false := fun e he =>
        hcol e (List.mem_reverse.mp (by rw [h]; exact he))
      have hps := pairStep_val C x wt K ops B banks dR dL r
      have hpp := hp.of_extends (pairsRest_spec_ext C x wt ops B banks l _)
      have h1 := pairStep_is C x wt ops B banks hC dR dL (hcol' dR (by simp)) (hcol' dL (by simp)) r hr hpp
      have h2 := pairsRest_is C x wt ops B banks hC l _ _ (fun e he => hcol' e (by simp [he]))
        (by rw [hps.1.1.program, hr]) h1 hp
      simpa [pairsItems] using h2

theorem scalarsStep_is : ∀ (cs : List ℕ) (rf : Record × BVForm) (items : List Item),
    NodeIs Cat K L rf.1 rf.2.node items → NodeIs Cat K L (scalarsStep cs rf).1 (scalarsStep cs rf).2.node items
  | [], rf, items, h => h
  | c :: cs, rf, items, h => by
    have := scalarsStep_is cs (scalarStep c rf) items (scalarStep_is c h)
    simpa [scalarsStep] using this

theorem scalarsStep_ext : ∀ (cs : List ℕ) (rf : Record × BVForm), Extends rf.1 (scalarsStep cs rf).1
  | [], rf => Extends.refl _
  | c :: cs, rf => by
    have := scalarsStep_ext cs (scalarStep c rf)
    exact Extends.trans (⟨_, rfl⟩ : Extends rf.1 (scalarStep c rf).1) (by simpa [scalarsStep] using this)

theorem facesStep_ext : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    Extends r (facesStep C x wt ops B banks first ds r).1
  | _, [], r => Extends.refl _
  | first, d :: ds, r => by
    simp only [facesStep]
    have hf := (faceStep_val C x wt K ops B banks d r).1.1
    split_ifs
    · exact (hf.trans (scalarsStep_ext _ _)).trans (facesStep_ext false ds _)
    · exact hf.trans (facesStep_ext false ds _)

/-- **The contents of the faces written face after face**: each is written with the items of its face and an
anchored state. -/
theorem facesStep_is (hC : EntranceClassWires C) : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (∀ d ∈ ds, ∀ e ∈ faceWalk x d, icol x e = false) → r.program = (entranceBase C x wt K banks).program →
    PreF Cat K L (facesStep C x wt ops B banks first ds r).1 →
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
      NodeIs Cat K L (facesStep C x wt ops B banks first ds r).1 f.2.2 (faceContentItems x d))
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
    have h1 := faceStep_is C x wt ops B banks hC d (hcol d (by simp)) r hr hpf
    have h2 : NodeIs Cat K L rf.1 rf.2.node (faceContentItems x d) := by
      rw [hrf]; split_ifs
      · exact scalarsStep_is _ _ _ h1
      · exact h1
    refine .cons (h2.ext hrest) ?_
    exact facesStep_is hC false ds rf.1 (fun e he => hcol e (by simp [he]))
      (by rw [hext.program, hf.program, hr]) hp

/-- **The contents of the faces of the entrance with forms are anchored states** with the items of their faces. -/
theorem entranceWithForms_faces_is (hC : EntranceClassWires C)
    (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) :
    List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
      NodeIs Cat K ((entranceWithForms C x wt ops B banks).exprLegs K) (entranceWithForms C x wt ops B banks) f.2.2
        (faceContentItems x d))
      (entranceWithForms C x wt ops B banks).faces (faceStarts x) := by
  have hcol : ∀ d ∈ faceStarts x, ∀ e ∈ faceWalk x d, icol x e = false := fun d hd =>
    icol_faceWalk x d (start_props hd).1
  have hp : PreF Cat K ((entranceWithForms C x wt ops B banks).exprLegs K)
      (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1 :=
    ⟨fun i _ => rfl, hcov⟩
  exact facesStep_is (Cat := Cat) (K := K) C x wt ops B banks hC true (faceStarts x) _ hcol rfl hp

end Instance

end SymPlGH.Paper.Section14Record
