module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold

/-!
# The codes of the markers of the contents of the faces of the entrance

Every sector, every pair of sectors and every face content of the entrance with forms carries markers of distinct
codes, each the code of a leg of a box that its own steps write (`MIs`); the contents of the faces, written face after
face, carry the codes of boxes of disjoint stretches of nodes (`entranceWithForms_faces_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}

variable (Cat K L) in
/-- **A node with its items whose expansion carries the codes of boxes written from the node `lo` on.** -/
def MIs (r : Record) (i : ℕ) (items : List Item) (lo : ℕ) : Prop :=
  NodeIs Cat K L r i items ∧ lo ≤ i ∧ MarkIs Cat K L r i lo

theorem MIs.ext {r r' : Record} (h : Extends r r') {i : ℕ} {items : List Item} {lo : ℕ}
    (hn : MIs Cat K L r i items lo) : MIs Cat K L r' i items lo :=
  ⟨hn.1.ext h, hn.2.1, hn.2.2.ext h hn.1.1⟩

theorem MIs.ex {r : Record} {i : ℕ} {items : List Item} {lo : ℕ} (hn : MIs Cat K L r i items lo) :
    ∃ x, EL Cat K L r i = some x := by
  obtain ⟨-, -, -, x, hx, -⟩ := hn.1; exact ⟨x, hx⟩

theorem rotStep_node {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (p : ℕ) (rf : Record × BVForm) :
    (rotStep ops p 1 rf).2.node = rf.1.exprs.length + 4 := rfl

theorem closeStep_node (i p : ℕ) (rf : Record × BVForm) : (closeStep i p rf).2.node = rf.1.exprs.length + 1 := rfl

theorem boxStep_mC (banks : List ℕ) (base₀ : ℕ) (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hg : ∀ q ∈ g, (r.program.word q).length = 1) (hp : PreF Cat K L (boxStep banks base₀ R Lo tag t g r).1) :
    MIs Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node
      (g.map (Item.node · false)) r.exprs.length := by
  have hmem : ENode.fixed t [] g ∈ (boxStep banks base₀ R Lo tag t g r).1.exprs := by
    show ENode.fixed t [] g ∈ (r.pushExprs _).exprs
    rw [Record.pushExprs_exprs]; simp
  have hc := hp.2 _ hmem
  simp only [PlusCatalogue.NodeCovered] at hc
  rw [show (boxStep banks base₀ R Lo tag t g r).1.program = r.program from Record.pushExprs_program _ _] at hc
  refine ⟨boxStep_isC banks base₀ R Lo tag t g r hg hp, ?_, boxStep_mark banks base₀ R Lo tag t g r hc⟩
  show r.exprs.length ≤ r.exprs.length + 1
  omega

variable (Cat K L) in
/-- **A sector with the codes of its boxes.** -/
def SecM (r : Record) (i m o k lo : ℕ) : Prop :=
  SecIs (Cat := Cat) (K := K) (L := L) r i m o k ∧ lo ≤ i ∧ MarkIs Cat K L r i lo

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (hC : EntranceClassWires C)
include hC

theorem sectorStep_m (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hkm : k < halfDegree x v) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1) :
    SecM Cat K L
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2.node
      (halfDegree x v) (siteOffset x v) k r.exprs.length := by
  have hsec := sectorStep_is C x wt ops B banks hC v k hkm r hr hp
  refine ⟨hsec, ?_⟩
  have hkd := keepDual_lt (C := C) (wt := wt) v hkm
  set s := shoreSide v with hs'
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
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
  · have hg : ∀ q ∈ [o + 2, o], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show o + 2 = o + (m + 1) by omega, wcd 1 le_rfl (by omega)]; rfl
      · rw [wo]; rfl
    exact (boxStep_mC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v))
      (C.wbox (wt v)) [o + 2, o] r hg hp).2
  · refine ⟨?_, cupStep_mark _ r⟩
    show r.exprs.length ≤ r.exprs.length + 1
    omega
  · set b0 := boxStep banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1))
      (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r
    have hb0 : StepOK b0.1 b0 := ⟨Extends.refl _, (boxStep_ok K banks _ _ _ _ _ _ r).1.2⟩
    have hrot := rotStep_ok K ops (o + m + (k + 1)) 1 hb0
    have hext := hrot.1.1
    have hg : ∀ q ∈ [o + k + 1, keepDual m o k, o + m + k], (r.program.word q).length = 1 := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [show o + k + 1 = o + (k + 1) by omega, wc (k + 1) (by omega) (by omega)]; rfl
      · rw [wi]; rfl
      · rw [show o + m + k = o + (m + k) by omega, wcd k (by omega) (by omega)]; rfl
    have hb := boxStep_mC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.sR s m (k + 1))
      (B.sL s m (k + 1)) (B.sTag s m (k + 1)) (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r hg
      (hp.of_extends hext)
    refine ⟨?_, rotStep_mark ops (o + m + (k + 1)) hb.1 hb.2.2 hp.1⟩
    rw [rotStep_node]
    exact le_trans (boxStep_ok K banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1))
      (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r).1.1.length_le (Nat.le_add_right _ _)
  · have hkm' : k + 1 = m := by omega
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
    have h1' := boxStep_mC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.sR s m m)
      (B.sL s m m) (B.sTag s m m) (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r hg hpb
    have h2n := rotStep_is ops (o + 2 * m) h1'.1 hpa.1
    have h2m := rotStep_mark ops (o + 2 * m) h1'.1 h1'.2.2 hpa.1
    have h2lo : r.exprs.length ≤ a.2.node := by
      rw [rotStep_node]; exact le_trans hbox.1.1.length_le (Nat.le_add_right _ _)
    have h3' := boxStep_mC (Cat := Cat) (L := L) banks (bankBase C x wt) (B.wR (wt v))
      (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v)) [o + 2 * m, o] a.1 hg' hpbb
    have h2' : MIs Cat K L a.1 a.2.node _ r.exprs.length := ⟨h2n, h2lo, h2m⟩
    have h2e := h2'.ext hbb.1.1
    have h4n := juxtStep_is banks (bankBase C x wt) ops a.2 (rf := bb) h2e.1 h3'.1
    have h4m := juxtStep_mark banks (bankBase C x wt) ops a.2 (rf := bb) h2e.1.1 h3'.1.1 h2e.ex h3'.ex h2e.2.2 h3'.2.2
      h2lo h3'.2.1 h2'.1.1
    have h5m := closeStep_mark 2 (o + m) (rf := j)
      (c1 := [Item.node (keepDual m o k) false, Item.node (o + 2 * m - 1) false])
      (d1 := [Item.node (o + m) false, Item.node (o + 2 * m) false]) (d2 := [Item.node o false])
      (by simpa using h4n) h4m hp.1 rfl
      (by
        rw [hj.1.1.program.trans (hbb.1.1.program.trans hap)]
        simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wc m (by omega) le_rfl, show o + 2 * m = o + (m + m) by omega, wcd m (by omega) le_rfl]
        rfl)
    refine ⟨?_, h5m⟩
    rw [closeStep_node]
    exact le_trans (le_trans (le_trans (le_trans hbox.1.1.length_le ha.1.1.length_le) hbb.1.1.length_le)
      hj.1.1.length_le) (Nat.le_add_right _ _)

theorem dartStep_m (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (dartStep C x wt ops B banks d r).1) :
    SecM Cat K L (dartStep C x wt ops B banks d r).1 (dartStep C x wt ops B banks d r).2.node
      (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d) r.exprs.length :=
  sectorStep_m C x wt ops B banks hC (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd) r hr hp

omit hC in
theorem closeSector_m (f₁ : BVForm) {rf : Record × BVForm} {l₀ : List Item} {q m o k lo₁ lo₂ : ℕ} (i : ℕ)
    (h₁ : MIs Cat K L rf.1 f₁.node (l₀ ++ [Item.node q false]) lo₁)
    (h₂ : SecM Cat K L rf.1 rf.2.node m o k lo₂) (h12 : f₁.node < lo₂)
    (hA : Agree K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1) (hi : i = l₀.length)
    (hq : q < rf.1.program.length)
    (hw : itemsWord rf.1.program [Item.node q false, Item.node (keepDual m o k) false] =
      rf.1.program.word q ++ WordNode.dualWord (rf.1.program.word q)) :
    MIs Cat K L (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).1
      (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).2.node (l₀ ++ secTail m o k) lo₁ := by
  have hjp : (juxtStep banks (bankBase C x wt) ops f₁ rf).1.program = rf.1.program :=
    (juxtStep_eq banks (bankBase C x wt) ops f₁ rf).1 ▸ Record.pushExprs_program _ _
  have hn := closeSector_is C x wt ops banks f₁ i h₁.1 h₂.1 hA hi hq hw
  refine ⟨hn, ?_, ?_⟩
  · have e2 : (closeStep i q (juxtStep banks (bankBase C x wt) ops f₁ rf)).2.node =
        (juxtStep banks (bankBase C x wt) ops f₁ rf).1.exprs.length + 1 := rfl
    have := (juxtStep_eq banks (bankBase C x wt) ops f₁ rf).1
    rw [e2, this, Record.pushExprs_length]
    have := h₁.2.1; have := h₁.1.1; omega
  · rcases h₂ with ⟨⟨h1, h0, hc⟩ | ⟨h1, hn2⟩, hlo2, hm2⟩
    · have hj := juxtCup_is banks (bankBase C x wt) ops f₁ h₁.1 hc
      have hjm := juxtCup_mark banks (bankBase C x wt) ops f₁ (rf := rf) h₁.1.1 h₁.ex h₁.2.2 hc
      exact closeCup_mark i q hj hjm hA hi (by rw [hjp]; exact hw)
    · have hjn := juxtStep_is banks (bankBase C x wt) ops f₁ h₁.1 hn2
      have hjm := juxtStep_mark banks (bankBase C x wt) ops f₁ (rf := rf) h₁.1.1 hn2.1
        h₁.ex (by obtain ⟨-, -, -, y, hy, -⟩ := hn2; exact ⟨y, hy⟩) h₁.2.2 hm2 h₁.2.1 hlo2 h12
      exact closeStep_mark i q (c1 := l₀) (d1 := [Item.node q false, Item.node (keepDual m o k) false])
        (d2 := secTail m o k) (by simpa using hjn) hjm hA hi (by rw [hjp]; exact hw)

theorem pairStep_m (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false)
    (hL : icol x dL = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (pairStep C x wt ops B banks dR dL r).1) :
    MIs Cat K L (pairStep C x wt ops B banks dR dL r).1 (pairStep C x wt ops B banks dR dL r).2.node
      (dartTail x dR ++ dartTail x dL) r.exprs.length := by
  obtain ⟨wR, wRd, ltR, ltRd⟩ := word_dartKeep C x wt (banks := banks) hC dR hR hr
  obtain ⟨wL, wLd, ltL, ltLd⟩ := word_dartKeep C x wt (banks := banks) hC dL hL hr
  have hlen : (entranceAt C x wt).program.length ≤ r.program.length := by rw [hr]; simp [entranceBase]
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
  have h0 := boxStep_mC (Cat := Cat) (L := L) banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox
    [dartKeep x dR, dartKeep x dL] r (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [wR]; rfl
      · rw [wL]; rfl) hpe0
  have h1 : MIs Cat K L e.1 e.2.node _ r.exprs.length :=
    ⟨rotStep_is ops (dartKeepDual x dR) h0.1 hpe.1, by rw [rotStep_node]; exact le_trans he0.1.1.length_le (Nat.le_add_right _ _),
      rotStep_mark ops (dartKeepDual x dR) h0.1 h0.2.2 hpe.1⟩
  have h2 := dartStep_m C x wt ops B banks hC dR hR e.1 (by rw [pe]; exact hr) hpsR
  have h3 := closeSector_m C x wt ops banks (l₀ := [Item.node (dartKeep x dL) false]) e.2 1
    (by simpa using h1.ext hsR.1) h2 h1.1.1 hpc₁.1 rfl (by rw [psR]; omega)
    (by rw [psR]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wR]; simp only [dartKeepDual] at wRd; rw [wRd]; rfl)
  have h4 : MIs Cat K L r₁.1 r₁.2.node _ r.exprs.length :=
    ⟨rotStep_is ops (dartKeepDual x dL) h3.1 hpr₁.1, by
      rw [rotStep_node]
      exact le_trans (le_trans (le_trans (le_trans (le_trans he0.1.1.length_le he.1.1.length_le) hsR.1.length_le)
        hj₁.1.1.length_le) hc₁.1.1.length_le) (Nat.le_add_right _ _),
      rotStep_mark ops (dartKeepDual x dL) h3.1 h3.2.2 hpr₁.1⟩
  have h5 := dartStep_m C x wt ops B banks hC dL hL r₁.1 (by rw [pr₁]; exact hr) hpsL
  have h6 := closeSector_m C x wt ops banks (l₀ := dartTail x dR) r₁.2 (dartItems x dR).length
    (h4.ext hsL.1) h5 h4.1.1 hp.1 (length_dartTail x dR hR).symm (by rw [psL]; omega)
    (by rw [psL]; simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word]
        rw [wL]; simp only [dartKeepDual] at wLd; rw [wLd]; rfl)
  exact h6

theorem pairsRest_m :
    ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) (acc : List Item) (lo : ℕ),
      (∀ d ∈ l, icol x d = false) →
      rf.1.program = (entranceBase C x wt K banks).program → MIs Cat K L rf.1 rf.2.node acc lo →
      PreF Cat K L (pairsRest C x wt ops B banks l rf).1 →
      MIs Cat K L (pairsRest C x wt ops B banks l rf).1 (pairsRest C x wt ops B banks l rf).2.node
        (acc ++ pairsItems x l) lo
  | dR :: dL :: l, rf, acc, lo, hcol, hr, hn, hp => by
    have hps := pairStep_val C x wt K ops B banks dR dL rf.1
    have hj := juxtStep_ok K banks (bankBase C x wt) ops rf.2
      (⟨Extends.refl _, hps.1.2⟩ : StepOK (pairStep C x wt ops B banks dR dL rf.1).1 (pairStep C x wt ops B banks dR dL rf.1))
      (lt_of_lt_of_le hn.1.1 hps.1.1.length_le)
    have hrest := pairsRest_spec_ext C x wt ops B banks l
      (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1))
    simp only [pairsRest] at hp ⊢
    have hpj := hp.of_extends hrest
    have hpp := hpj.of_extends hj.1.1
    have hpair := pairStep_m C x wt ops B banks hC dR dL (hcol dR (by simp)) (hcol dL (by simp)) rf.1 hr hpp
    have hne := hn.ext hps.1.1
    have h1 : MIs Cat K L (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).1
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).2.node
        (acc ++ (dartTail x dR ++ dartTail x dL)) lo := by
      refine ⟨juxtStep_is banks (bankBase C x wt) ops rf.2 hne.1 hpair.1, ?_,
        juxtStep_mark banks (bankBase C x wt) ops rf.2 hne.1.1 hpair.1.1 hne.ex hpair.ex hne.2.2 hpair.2.2 hne.2.1
          hpair.2.1 hn.1.1⟩
      obtain ⟨e1, e2⟩ := juxtStep_eq banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)
      rw [e2]; have := hne.2.1; have := hne.1.1; have := hps.1.1.length_le; omega
    have h2 := pairsRest_m l _ (acc ++ (dartTail x dR ++ dartTail x dL)) lo (fun d hd => hcol d (by simp [hd]))
      (by rw [hj.1.1.program, hps.1.1.program, hr]) h1 hp
    simpa [pairsItems, List.append_assoc] using h2
  | [], rf, acc, lo, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn
  | [_], rf, acc, lo, _, _, hn, _ => by simpa [pairsRest, pairsItems] using hn

theorem faceStep_m (d : Fin (board D x).dartCount)
    (hcol : ∀ e ∈ faceWalk x d, icol x e = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hp : PreF Cat K L (faceStep C x wt ops B banks d r).1) :
    MIs Cat K L (faceStep C x wt ops B banks d r).1 (faceStep C x wt ops B banks d r).2.node
      (faceContentItems x d) r.exprs.length := by
  unfold faceStep faceContentItems at *
  cases h : (faceWalk x d).reverse with
  | nil =>
    simp only [h] at hp ⊢
    exact boxStep_mC (Cat := Cat) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp
  | cons dR l =>
    cases l with
    | nil =>
      simp only [h] at hp ⊢
      exact boxStep_mC (Cat := Cat) (L := L) banks _ none none 0 C.edgeBox [] r (by simp) hp
    | cons dL l =>
      simp only [h] at hp ⊢
      have hcol' : ∀ e ∈ dR :: dL :: l, icol x e = false := fun e he =>
        hcol e (List.mem_reverse.mp (by rw [h]; exact he))
      have hps := pairStep_val C x wt K ops B banks dR dL r
      have hpp := hp.of_extends (pairsRest_spec_ext C x wt ops B banks l _)
      have h1 := pairStep_m C x wt ops B banks hC dR dL (hcol' dR (by simp)) (hcol' dL (by simp)) r hr hpp
      have h2 := pairsRest_m C x wt ops B banks hC l _ _ _ (fun e he => hcol' e (by simp [he]))
        (by rw [hps.1.1.program, hr]) h1 hp
      simpa [pairsItems] using h2

omit hC in
theorem scalarsStep_m : ∀ (cs : List ℕ) (rf : Record × BVForm) (items : List Item) (lo : ℕ),
    MIs Cat K L rf.1 rf.2.node items lo → MIs Cat K L (scalarsStep cs rf).1 (scalarsStep cs rf).2.node items lo
  | [], rf, items, lo, h => h
  | c :: cs, rf, items, lo, h => by
    have h' : MIs Cat K L (scalarStep c rf).1 (scalarStep c rf).2.node items lo := by
      refine ⟨scalarStep_is c h.1, ?_, scalarStep_mark c h.1.1 h.2.2⟩
      show lo ≤ rf.1.exprs.length + 1
      have := h.1.1; have := h.2.1; omega
    have := scalarsStep_m cs (scalarStep c rf) items lo h'
    simpa [scalarsStep] using this

omit hC in
/-- **A chain of nodes with the codes of boxes of successive stretches.** -/
def MChain (r : Record) : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, i :: is => MarkIs Cat K L r i lo ∧ lo ≤ i ∧ MChain r (i + 1) is

omit hC in
theorem MarkIs.congr {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) {i lo : ℕ}
    (h : MarkIs Cat K L r i lo) : MarkIs Cat K L r' i lo := by
  intro c hc
  unfold EL at hc
  rw [hp, he] at hc
  have := h c hc
  unfold CodesIn at this ⊢
  rw [hp, he]
  exact this

omit hC in
theorem MChain.congr {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) :
    ∀ (lo : ℕ) (is : List ℕ), MChain (Cat := Cat) (K := K) (L := L) r lo is →
      MChain (Cat := Cat) (K := K) (L := L) r' lo is
  | _, [], _ => trivial
  | lo, i :: is, ⟨hm, hl, hc⟩ => ⟨hm.congr hp he, hl, MChain.congr hp he (i + 1) is hc⟩

omit hC in
theorem MChain.ext {r r' : Record} (h : Extends r r') :
    ∀ (lo : ℕ) (is : List ℕ), (∀ i ∈ is, i < r.exprs.length) → MChain (Cat := Cat) (K := K) (L := L) r lo is →
      MChain (Cat := Cat) (K := K) (L := L) r' lo is
  | _, [], _, _ => trivial
  | lo, i :: is, hb, ⟨hm, hl, hc⟩ =>
    ⟨hm.ext h (hb i (by simp)), hl, MChain.ext h (i + 1) is (fun j hj => hb j (by simp [hj])) hc⟩

omit hC in
theorem MChain.lower {r : Record} :
    ∀ {lo lo' : ℕ} (is : List ℕ), lo' ≤ lo → MChain (Cat := Cat) (K := K) (L := L) r lo is →
      MChain (Cat := Cat) (K := K) (L := L) r lo' is
  | _, _, [], _, _ => trivial
  | _, _, i :: is, hle, ⟨hm, hl, hc⟩ => ⟨hm.lower hle, by omega, hc⟩

theorem facesStep_m : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    (∀ d ∈ ds, ∀ e ∈ faceWalk x d, icol x e = false) → r.program = (entranceBase C x wt K banks).program →
    PreF Cat K L (facesStep C x wt ops B banks first ds r).1 →
    MChain (Cat := Cat) (K := K) (L := L) (facesStep C x wt ops B banks first ds r).1 r.exprs.length
      ((facesStep C x wt ops B banks first ds r).2.1.map fun f => f.2.2) ∧
    ∀ f ∈ (facesStep C x wt ops B banks first ds r).2.1, f.2.2 < (facesStep C x wt ops B banks first ds r).1.exprs.length
  | _, [], r, _, _, _ => by simp [facesStep, MChain]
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
    have h1 := faceStep_m C x wt ops B banks hC d (hcol d (by simp)) r hr hpf
    have h2 : MIs Cat K L rf.1 rf.2.node (faceContentItems x d) r.exprs.length := by
      rw [hrf]; split_ifs
      · exact scalarsStep_m _ _ _ _ h1
      · exact h1
    obtain ⟨ih1, ih2⟩ := facesStep_m false ds rf.1 (fun e he => hcol e (by simp [he]))
      (by rw [hext.program, hf.program, hr]) hp
    have h2e := h2.ext hrest
    refine ⟨⟨h2e.2.2, h2e.2.1, MChain.lower (lo := rf.1.exprs.length) (lo' := rf.2.node + 1) _ h2.1.1 ih1⟩, ?_⟩
    intro f hf'
    rcases List.mem_cons.mp hf' with rfl | hf'
    · exact h2e.1.1
    · exact ih2 f hf'

/-- **The codes of the contents of the faces of the entrance with forms**, face after face. -/
theorem entranceWithForms_faces_codes (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) :
    MChain (Cat := Cat) (K := K) (L := (entranceWithForms C x wt ops B banks).exprLegs K)
      (entranceWithForms C x wt ops B banks) 0
      ((entranceWithForms C x wt ops B banks).faces.map fun f => f.2.2) ∧
    ∀ f ∈ (entranceWithForms C x wt ops B banks).faces, f.2.2 < (entranceWithForms C x wt ops B banks).exprs.length := by
  have hcol : ∀ d ∈ faceStarts x, ∀ e ∈ faceWalk x d, icol x e = false := fun d hd =>
    icol_faceWalk x d (start_props hd).1
  have hp : PreF Cat K ((entranceWithForms C x wt ops B banks).exprLegs K)
      (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1 :=
    ⟨fun i _ => rfl, hcov⟩
  have h := facesStep_m (Cat := Cat) (K := K) C x wt ops B banks hC true (faceStarts x) _ hcol rfl hp
  have h0 : (entranceBase C x wt K banks).exprs.length = 0 := rfl
  rw [h0] at h
  have h1 := MChain.congr (r := (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).1)
    (r' := entranceWithForms C x wt ops B banks) rfl rfl 0 _ h.1
  exact ⟨h1, h.2⟩

end Instance

end SymPlGH.Paper.Section14Record
