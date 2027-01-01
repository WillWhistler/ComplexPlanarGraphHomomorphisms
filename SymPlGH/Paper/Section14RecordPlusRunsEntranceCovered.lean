module

public import SymPlGH.Paper.Section14RecordEntranceFormsSoundPairs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordEntranceFormsFaces

/-!
# The entrance is covered by the catalogue (Lemma 14.21, Lemma 14.23)

The contents of the faces of the record of `D₀` with forms are written by six steps over one program, the program of
`D₀` with a leaf for each bank wire: a box with its completed map (`boxStep`), the cup of the incidence wire
(`cupStep`), a closing (`closeStep`), a fixed scalar (`scalarStep`), a rotation across the string of a node
(`rotStep`), and a juxtaposition with the gathering map of the kit (`juxtStep`). Each keeps every node covered by the
catalogue (`Record.Covered`) when the catalogue holds the boxes of the entrance and their completed maps at their
strings (`EntranceBoxCovered`), the transports of the rotations (`PlusCatalogue.RotCovered`) and the gathering maps
(`PlusCatalogue.GatherCovered`), and the forms have bank wires. So the entrance is covered
(`entranceWithForms_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-! ## The steps -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ) {ws : WordProgram}

/-- **A record over the program `ws` whose nodes are all covered.** -/
def CovAt (Cat : PlusCatalogue Pd) (K : RecordKit) (ws : WordProgram) (r : Record) : Prop :=
  r.program = ws ∧ ∀ e ∈ r.exprs, Cat.NodeCovered ws K e

/-- **A form with bank wires.** -/
def SidesBank (bank : Bool → ℕ → Prop) (f : BVForm) : Prop := OptBank bank true f.right ∧ OptBank bank false f.left

theorem CovAt.push {r : Record} (h : CovAt Cat K ws r) {es : List ENode} (hes : ∀ e ∈ es, Cat.NodeCovered ws K e) :
    CovAt Cat K ws (r.pushExprs es) := by
  refine ⟨(Record.pushExprs_program r es).trans h.1, fun e he => ?_⟩
  rw [Record.pushExprs_exprs, List.mem_append] at he
  rcases he with he | he
  · exact h.2 e he
  · exact hes e he

theorem CovAt.pushOne {r : Record} (h : CovAt Cat K ws r) {e : ENode} (he : Cat.NodeCovered ws K e) :
    CovAt Cat K ws (r.pushExpr e) := by
  have := h.push (es := [e]) (by simpa using he)
  simpa [Record.pushExprs] using this

variable (hbw : ∀ s b, bank s b → b ∈ banks → ws.word (bankNode banks base₀ b) = [K.wire b])
include hbw

/-- **A box with its completed map keeps the nodes covered.** -/
theorem boxStep_cov {R L : Option ℕ} {tag t : ℕ} {g : List ℕ} {r : Record} (h : CovAt Cat K ws r)
    (hR : OptBank bank true R) (hL : OptBank bank false L) (hm : ∀ b ∈ R.toList ++ L.toList, b ∈ banks)
    (hmap : (Cat.fixed tag (K.baseWordOf R L) (legWord ws g)).isSome)
    (hbox : (Cat.fixed t [] (legWord ws g)).isSome) :
    CovAt Cat K ws (boxStep banks base₀ R L tag t g r).1 ∧ SidesBank bank (boxStep banks base₀ R L tag t g r).2 := by
  refine ⟨h.push fun e he => ?_, hR, hL⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · show (Cat.fixed tag (legWord ws (bankNodes banks base₀ R L)) (legWord ws g)).isSome
    rw [legWord_bankNodes banks base₀ hbw hR hL hm]; exact hmap
  · exact hbox

omit hbw in
/-- **The cup of a node keeps the nodes covered.** -/
theorem cupStep_cov {p : ℕ} {r : Record} (h : CovAt Cat K ws r) (hp : p < ws.length) :
    CovAt Cat K ws (cupStep p r).1 ∧ SidesBank bank (cupStep p r).2 := by
  refine ⟨h.push fun e he => ?_, fun b hb => by simp [cupStep] at hb, fun b hb => by simp [cupStep] at hb⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact hp

omit hbw in
/-- **A closing keeps the nodes covered.** -/
theorem closeStep_cov {i p : ℕ} {rf : Record × BVForm} (h : CovAt Cat K ws rf.1) (hs : SidesBank bank rf.2)
    (hp : p < ws.length) : CovAt Cat K ws (closeStep i p rf).1 ∧ SidesBank bank (closeStep i p rf).2 := by
  refine ⟨h.push fun e he => ?_, hs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact hp

omit hbw in
/-- **A fixed scalar keeps the nodes covered.** -/
theorem scalarStep_cov {c : ℕ} {rf : Record × BVForm} (h : CovAt Cat K ws rf.1) (hs : SidesBank bank rf.2) :
    CovAt Cat K ws (scalarStep c rf).1 ∧ SidesBank bank (scalarStep c rf).2 := by
  refine ⟨h.push fun e he => ?_, hs⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> trivial

omit hbw in
theorem scalarsStep_cov : ∀ (cs : List ℕ) {rf : Record × BVForm}, CovAt Cat K ws rf.1 → SidesBank bank rf.2 →
    CovAt Cat K ws (scalarsStep cs rf).1 ∧ SidesBank bank (scalarsStep cs rf).2
  | [], _, h, hs => ⟨h, hs⟩
  | c :: cs, rf, h, hs => by
    have h' := scalarStep_cov (c := c) h hs
    exact scalarsStep_cov cs h'.1 h'.2

omit hbw in
/-- **A rotation across the string of a node of the program keeps the nodes covered.** -/
theorem rotStep_cov (hrc : Cat.RotCovered K ops) {p k : ℕ} {rf : Record × BVForm} (h : CovAt Cat K ws rf.1)
    (hs : SidesBank bank rf.2) (hp : p < ws.length) (hon : MagicBlocks.OnWord letters (ws.word p)) :
    CovAt Cat K ws (rotStep ops p k rf).1 ∧ SidesBank bank (rotStep ops p k rf).2 := by
  refine ⟨h.push fun e he => ?_, ?_⟩
  · simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [h.1] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact rotSideNode_covered ops hrc hp hon true _ hs.1
    · exact rotSideNode_covered ops hrc hp hon false _ hs.2
    · exact hrc.1
    · trivial
    · trivial
  · show OptBank bank true (rf.2.right.map _) ∧ OptBank bank false (rf.2.left.map _)
    rw [h.1]
    exact ⟨optBank_rotWire ops hon hs.1, optBank_rotWire ops hon hs.2⟩

/-- **A juxtaposition with the gathering map keeps the nodes covered.** -/
theorem juxtStep_cov (hgc : Cat.GatherCovered K ops) {f₁ : BVForm} {rf : Record × BVForm} (h : CovAt Cat K ws rf.1)
    (h₁ : SidesBank bank f₁) (h₂ : SidesBank bank rf.2)
    (hm : ∀ b ∈ f₁.right.toList ++ f₁.left.toList ++ rf.2.right.toList ++ rf.2.left.toList ++
      (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left).toList ++
      (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left).toList, b ∈ banks) :
    CovAt Cat K ws (juxtStep banks base₀ ops f₁ rf).1 ∧ SidesBank bank (juxtStep banks base₀ ops f₁ rf).2 := by
  have bR := ops.gather_bankR _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2
  have bL := ops.gather_bankL _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2
  have hm₁ : ∀ b ∈ f₁.right.toList ++ f₁.left.toList, b ∈ banks := fun b hb => hm b (by
    simp only [List.mem_append] at hb ⊢; tauto)
  have hm₂ : ∀ b ∈ rf.2.right.toList ++ rf.2.left.toList, b ∈ banks := fun b hb => hm b (by
    simp only [List.mem_append] at hb ⊢; tauto)
  have hmg : ∀ b ∈ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left).toList ++
      (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left).toList, b ∈ banks := fun b hb => hm b (by
    simp only [List.mem_append] at hb ⊢; tauto)
  refine ⟨(h.pushOne ?_).push fun e he => ?_, bR, bL⟩
  · show (Cat.fixed _ (legWord ws (bankNodes banks base₀ _ _))
      (legWord ws (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left))).isSome
    have e : legWord ws (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left) =
        legWord ws (bankNodes banks base₀ f₁.right f₁.left) ++ legWord ws (bankNodes banks base₀ rf.2.right rf.2.left) := by
      simp [legWord]
    rw [e, legWord_bankNodes banks base₀ hbw bR bL hmg,
      legWord_bankNodes banks base₀ hbw h₁.1 h₁.2 hm₁, legWord_bankNodes banks base₀ hbw h₂.1 h₂.2 hm₂]
    exact hgc _ _ _ _ h₁.1 h₁.2 h₂.1 h₂.2
  · simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> trivial

end Steps

/-! ## The boxes of the entrance in the catalogue -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The catalogue holds the boxes of the entrance and their completed maps at their strings**: the box `w_f` of the
weight of a vertex, the split box of a corner `i ≥ 2` and the box of an edge, and the completed map of each from the
base vectors of its bank wires. -/
structure EntranceBoxCovered (Cat : PlusCatalogue Pd) (C : EntranceCodes) (x : Input D)
    (wt : PublicExteriorSite (seedGraph x) → ℕ) (K : RecordKit) (B : EntranceBoxData) : Prop where
  wbox : ∀ v : PublicExteriorSite (seedGraph x),
    (Cat.fixed (C.wbox (wt v)) [] (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v)))).isSome ∧
    (Cat.fixed (B.wTag (wt v)) (K.baseWordOf (B.wR (wt v)) (B.wL (wt v)))
      (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v)))).isSome
  split : ∀ (v : PublicExteriorSite (seedGraph x)) (i : ℕ), 2 ≤ i → i ≤ halfDegree x v →
    (Cat.fixed (C.split (shoreSide v) i) [] (splitWord C (shoreSide v) (halfDegree x v) i)).isSome ∧
    (Cat.fixed (B.sTag (shoreSide v) (halfDegree x v) i)
      (K.baseWordOf (B.sR (shoreSide v) (halfDegree x v) i) (B.sL (shoreSide v) (halfDegree x v) i))
      (splitWord C (shoreSide v) (halfDegree x v) i)).isSome
  edge : (Cat.fixed C.edgeBox [] (edgeWord C)).isSome ∧
    (Cat.fixed B.eTag (K.baseWordOf B.eR B.eL) (edgeWord C)).isSome

variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData} {banks : List ℕ}

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

variable (hcw : EntranceClassWires C)
  (hon : ∀ p < (entranceAt C x wt).program.length, MagicBlocks.OnWord letters ((entranceAt C x wt).program.word p))
  (hbf : EntranceBoxForms C x wt K Kt bank Gen B) (hbc : EntranceBoxCovered Cat C x wt K B)
  (hrc : Cat.RotCovered K ops) (hgc : Cat.GatherCovered K ops)
include hcw hon hbf hbc hrc hgc

/-- **The sector of a corner keeps the nodes covered.** -/
theorem sectorStep_cov (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hkm : k < halfDegree x v) (r : Record)
    (hr : CovAt Cat K (entranceBase C x wt K banks).program r)
    (hcov : ∀ b ∈ (sectorW C x wt ops B (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).1, b ∈ banks) :
    CovAt Cat K (entranceBase C x wt K banks).program
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1 ∧
    SidesBank bank (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2 := by
  set ws := (entranceBase C x wt K banks).program with hws
  have hbw : ∀ s b, bank s b → b ∈ banks → ws.word (bankNode banks (bankBase C x wt) b) = [K.wire b] :=
    fun _ _ _ hm => baseWord_bank hm
  have hkd := keepDual_lt (C := C) (wt := wt) v hkm
  set s := shoreSide v with hs
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
  have ltw : ∀ j, j < nodesPerSite m → o + j < ws.length := fun j hj => by
    have := lt j hj; rw [hws, show (entranceBase C x wt K banks).program = (entranceAt C x wt).program ++ _ from rfl,
      List.length_append]; omega
  have hnps : nodesPerSite m = 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1) := rfl
  have wc : ∀ j, 1 ≤ j → j ≤ m → ws.word (o + j) = [(C.classWire s m j, false)] := fun j h1 h2 => by
    rw [baseWord_lt (lt j (by omega))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → ws.word (o + (m + j)) = [(C.classWire s m j, true)] := fun j h1 h2 => by
    rw [baseWord_lt (lt (m + j) (by omega))]; exact efWord_classDual C x wt v j h1 h2
  have wo : ws.word o = [(C.readoutWire (wt v), true)] := by
    rw [baseWord_lt (by simpa using lt 0 (by omega))]; exact efWord_readout C x wt v
  have wi : ws.word (keepDual m o k) = [(C.classWire s 1 1, true)] := by
    rw [baseWord_lt hkd]; exact efWord_keepDual C x wt hcw v k hkm
  have onw : ∀ p < (entranceAt C x wt).program.length, MagicBlocks.OnWord letters (ws.word p) :=
    fun p hp => by rw [baseWord_lt hp]; exact hon p hp
  unfold sectorStep
  split_ifs with h1 h0 h2
  · -- a vertex of half-degree one: the box `w_f`
    obtain ⟨bR, bL, -, -⟩ := hbf.wbox v
    have e2 : o + 2 = o + (m + 1) := by omega
    have hW : legWord ws [o + 2, o] = wboxWord C s m (C.readoutWire (wt v)) := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e2, wcd 1 le_rfl (by omega), wo]
      simp [wboxWord, h1]
    exact boxStep_cov banks _ hbw hr bR bL (fun b hb => hcov b (by unfold sectorW; rw [if_pos h1]; exact hb))
      (by rw [hW]; exact (hbc.wbox v).2) (by rw [hW]; exact (hbc.wbox v).1)
  · -- the first sector: the cup of the incidence wire
    exact cupStep_cov hr (by
      rw [hws, show (entranceBase C x wt K banks).program = (entranceAt C x wt).program ++ _ from rfl,
        List.length_append]; omega)
  · -- a middle sector: a split box rotated by one letter
    obtain ⟨bR, bL, -, -⟩ := hbf.split v (k + 1) (by omega) (by omega)
    have e1 : o + k + 1 = o + (k + 1) := by omega
    have e3 : o + m + k = o + (m + k) := by omega
    have hW : legWord ws [o + k + 1, keepDual m o k, o + m + k] = splitWord C s m (k + 1) := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e1, e3, wc (k + 1) (by omega) (by omega), wi, wcd k (by omega) (by omega)]
      simp [splitWord, incLetter]
    have hb := boxStep_cov banks (bankBase C x wt) hbw (tag := B.sTag s m (k + 1)) (t := C.split s (k + 1))
      (g := [o + k + 1, keepDual m o k, o + m + k]) hr bR bL (fun b hb => hcov b (by
        unfold sectorW; rw [if_neg h1, if_neg h0, if_pos h2]; exact List.mem_append_left _ hb))
      (by rw [hW]; exact (hbc.split v (k + 1) (by omega) (by omega)).2)
      (by rw [hW]; exact (hbc.split v (k + 1) (by omega) (by omega)).1)
    have e4 : o + m + (k + 1) = o + (m + (k + 1)) := by omega
    exact rotStep_cov ops hrc hb.1 hb.2 (by rw [e4]; exact ltw _ (by omega))
      (by rw [e4]; exact onw _ (lt _ (by omega)))
  · -- the last sector: a split box rotated by one letter, beside the box `w_f`, closed
    have hm2 : 2 ≤ m := by omega
    obtain ⟨bR, bL, -, -⟩ := hbf.split v m hm2 le_rfl
    obtain ⟨wR, wL, -, -⟩ := hbf.wbox v
    have e3 : o + 2 * m - 1 = o + (m + (m - 1)) := by omega
    have hW : legWord ws [o + m, keepDual m o k, o + 2 * m - 1] = splitWord C s m m := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e3, wc m (by omega) le_rfl, wi, wcd (m - 1) (by omega) (by omega)]
      simp [splitWord, incLetter]
    have hcv : ∀ b ∈ wiresOf (B.sR s m m, B.sL s m m) ++ wiresOf (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m))
        ++ wiresOf (B.wR (wt v), B.wL (wt v)) ++ wiresOf (gatherW ops (rotW C x wt ops (o + 2 * m) (B.sR s m m)
          (B.sL s m m)).1 (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).2 (B.wR (wt v)) (B.wL (wt v))),
        b ∈ banks := fun b hb => hcov b (by unfold sectorW; rw [if_neg h1, if_neg h0, if_neg h2]; exact hb)
    have hb := boxStep_cov banks (bankBase C x wt) hbw (tag := B.sTag s m m) (t := C.split s m)
      (g := [o + m, keepDual m o k, o + 2 * m - 1]) hr bR bL (fun b hb => hcv b (by
        simp only [wiresOf, List.mem_append] at hb ⊢; tauto))
      (by rw [hW]; exact (hbc.split v m hm2 le_rfl).2) (by rw [hW]; exact (hbc.split v m hm2 le_rfl).1)
    have e4 : o + 2 * m = o + (m + m) := by omega
    have ha := rotStep_cov ops hrc (p := o + 2 * m) (k := 1) hb.1 hb.2 (by rw [e4]; exact ltw _ (by omega))
      (by rw [e4]; exact onw _ (lt _ (by omega)))
    set a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r) with ha_def
    have hW' : legWord ws [o + 2 * m, o] = wboxWord C s m (C.readoutWire (wt v)) := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e4, wcd m (by omega) le_rfl, wo]
      rfl
    have hb' := boxStep_cov banks (bankBase C x wt) hbw (tag := B.wTag (wt v)) (t := C.wbox (wt v))
      (g := [o + 2 * m, o]) ha.1 wR wL (fun b hb => hcv b (by
        simp only [wiresOf, List.mem_append] at hb ⊢; tauto))
      (by rw [hW']; exact (hbc.wbox v).2) (by rw [hW']; exact (hbc.wbox v).1)
    set b := boxStep banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1 with hb_def
    have haR : (a.2.right, a.2.left) = rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m) := by
      show ((B.sR s m m).map _, (B.sL s m m).map _) = _
      rw [(boxStep_ok K banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r).1.1.program, hr.1,
        baseWord_lt (by have := lt (m + m) (by omega); omega)]; rfl
    replace haR := Prod.ext_iff.mp haR
    dsimp only at haR
    have hmm : ∀ b' ∈ a.2.right.toList ++ a.2.left.toList ++ (B.wR (wt v)).toList ++ (B.wL (wt v)).toList ++
        (ops.gatherR a.2.right a.2.left (B.wR (wt v)) (B.wL (wt v))).toList ++
        (ops.gatherL a.2.right a.2.left (B.wR (wt v)) (B.wL (wt v))).toList, b' ∈ banks := by
      intro b' hb'
      rw [haR.1, haR.2] at hb'
      have h' : b' ∈ (wiresOf (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)) ++
          wiresOf (B.wR (wt v), B.wL (wt v))) ++ wiresOf (gatherW ops (rotW C x wt ops (o + 2 * m) (B.sR s m m)
          (B.sL s m m)).1 (rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m)).2 (B.wR (wt v)) (B.wL (wt v))) := by
        simpa only [wiresOf, gatherW, List.append_assoc] using hb'
      apply hcv b'
      rw [List.mem_append] at h' ⊢
      rcases h' with h' | h'
      · rw [List.mem_append] at h' ⊢
        rcases h' with h' | h'
        · exact Or.inl (Or.inl (List.mem_append_right _ h'))
        · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    have hj := juxtStep_cov ops banks (bankBase C x wt) hbw hgc (f₁ := a.2) (rf := b) hb'.1 ha.2 hb'.2 hmm
    exact closeStep_cov hj.1 hj.2 (ltw m (by omega))

omit hcw hon hbf hbc hrc hgc in
theorem CovAt.agrees {r : Record} (hr : CovAt Cat K (entranceBase C x wt K banks).program r) :
    ProgramAgrees C x wt r := fun p hp => by rw [hr.1]; exact baseWord_lt hp

theorem dartStep_cov (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record)
    (hr : CovAt Cat K (entranceBase C x wt K banks).program r) (hcov : ∀ b ∈ (dartW C x wt ops B d).1, b ∈ banks) :
    CovAt Cat K (entranceBase C x wt K banks).program (dartStep C x wt ops B banks d r).1 ∧
      SidesBank bank (dartStep C x wt ops B banks d r).2 :=
  sectorStep_cov hcw hon hbf hbc hrc hgc (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd) r hr hcov

/-- **A pair of sectors keeps the nodes covered.** -/
theorem pairStep_cov (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false)
    (shR : shoreSide (ihost x dR) = true) (shL : shoreSide (ihost x dL) = false) (r : Record)
    (hr : CovAt Cat K (entranceBase C x wt K banks).program r)
    (hcov : ∀ b ∈ (pairBankW C x wt ops B dR dL).1, b ∈ banks) :
    CovAt Cat K (entranceBase C x wt K banks).program (pairStep C x wt ops B banks dR dL r).1 ∧
      SidesBank bank (pairStep C x wt ops B banks dR dL r).2 := by
  set ws := (entranceBase C x wt K banks).program with hws
  have hbw : ∀ s b, bank s b → b ∈ banks → ws.word (bankNode banks (bankBase C x wt) b) = [K.wire b] :=
    fun _ _ _ hm => baseWord_bank hm
  have hlen : ∀ p, p < (entranceAt C x wt).program.length → p < ws.length := fun p hp => by
    rw [hws, show (entranceBase C x wt K banks).program = (entranceAt C x wt).program ++ _ from rfl,
      List.length_append]; omega
  have onw : ∀ p < (entranceAt C x wt).program.length, MagicBlocks.OnWord letters (ws.word p) :=
    fun p hp => by rw [baseWord_lt hp]; exact hon p hp
  have cov := fun b h => hcov b (mem_pairBankW C x wt ops B dR dL b h)
  have hTb := keepNode_lt (C := C) (wt := wt) (dartSite x dR) (ef_sectorIndex_lt x dR hR)
  have hFb := keepNode_lt (C := C) (wt := wt) (dartSite x dL) (ef_sectorIndex_lt x dL hL)
  have hdTb := keepDual_lt (C := C) (wt := wt) (dartSite x dR) (ef_sectorIndex_lt x dR hR)
  have hdFb := keepDual_lt (C := C) (wt := wt) (dartSite x dL) (ef_sectorIndex_lt x dL hL)
  have wT : ws.word (dartKeep x dR) = [(C.classWire true 1 1, false)] := by
    rw [baseWord_lt (i := dartKeep x dR) hTb]
    have := efWord_keepNode C x wt hcw (dartSite x dR) (sectorIndex x dR) (ef_sectorIndex_lt x dR hR)
    rw [show shoreSide (dartSite x dR) = true from shR] at this
    exact this
  have wF : ws.word (dartKeep x dL) = [(C.classWire false 1 1, false)] := by
    rw [baseWord_lt (i := dartKeep x dL) hFb]
    have := efWord_keepNode C x wt hcw (dartSite x dL) (sectorIndex x dL) (ef_sectorIndex_lt x dL hL)
    rw [show shoreSide (dartSite x dL) = false from shL] at this
    exact this
  -- the box of the edge, rotated across the dual of its right wire
  obtain ⟨eR, eL, -, -⟩ := hbf.edge
  have hW : legWord ws [dartKeep x dR, dartKeep x dL] = edgeWord C := by
    simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [wT, wF]; rfl
  have hb := boxStep_cov banks (bankBase C x wt) hbw (tag := B.eTag) (t := C.edgeBox)
    (g := [dartKeep x dR, dartKeep x dL]) hr eR eL (fun b hb => cov b (Or.inl hb))
    (by rw [hW]; exact hbc.edge.2) (by rw [hW]; exact hbc.edge.1)
  have he := rotStep_cov ops hrc (p := dartKeepDual x dR) (k := 1) hb.1 hb.2 (hlen _ hdTb) (onw _ hdTb)
  set e := rotStep ops (dartKeepDual x dR) 1
    (boxStep banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r) with he_def
  have keR : (e.2.right, e.2.left) = rotW C x wt ops (dartKeepDual x dR) B.eR B.eL := by
    show (Option.map _ B.eR, Option.map _ B.eL) = _
    rw [(boxStep_ok K banks (bankBase C x wt) B.eR B.eL B.eTag C.edgeBox [dartKeep x dR, dartKeep x dL] r).1.1.program,
      hr.1, baseWord_lt (i := dartKeepDual x dR) hdTb]; rfl
  replace keR := Prod.ext_iff.mp keR
  dsimp only at keR
  -- the right sector beside it, closed at the right wire
  have hsR := dartStep_cov hcw hon hbf hbc hrc hgc dR hR e.1 he.1 (fun b hb => cov b (Or.inr (Or.inr (Or.inl hb))))
  have ksR := Prod.ext_iff.mp (dartStep_sides C x wt ops B banks dR hR e.1 he.1.agrees)
  dsimp only at ksR
  set sR := dartStep C x wt ops B banks dR e.1 with hsR_def
  have hmm₁ : ∀ b ∈ e.2.right.toList ++ e.2.left.toList ++ sR.2.right.toList ++ sR.2.left.toList ++
      (ops.gatherR e.2.right e.2.left sR.2.right sR.2.left).toList ++
      (ops.gatherL e.2.right e.2.left sR.2.right sR.2.left).toList, b ∈ banks := fun b hb => cov b (by
    rw [keR.1, keR.2, ksR.1, ksR.2] at hb
    simp only [List.mem_append] at hb
    rcases hb with ((((h | h) | h) | h) | h) | h
    · exact Or.inr (Or.inl (List.mem_append_left _ h))
    · exact Or.inr (Or.inl (List.mem_append_right _ h))
    · exact Or.inr (Or.inr (Or.inl (dartW_sides_mem C x wt ops B dR b (List.mem_append_left _ h))))
    · exact Or.inr (Or.inr (Or.inl (dartW_sides_mem C x wt ops B dR b (List.mem_append_right _ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_right _ h)))))
  have hj₁ := juxtStep_cov ops banks (bankBase C x wt) hbw hgc (f₁ := e.2) (rf := sR) hsR.1 he.2 hsR.2 hmm₁
  set J₁ := juxtStep banks (bankBase C x wt) ops e.2 sR with hJ₁_def
  have hc₁ := closeStep_cov (i := 1) (p := dartKeep x dR) hj₁.1 hj₁.2 (hlen _ hTb)
  set c₁ := closeStep 1 (dartKeep x dR) J₁ with hc₁_def
  -- rotated across the dual of the left wire
  have hr₁ := rotStep_cov ops hrc (p := dartKeepDual x dL) (k := 1) hc₁.1 hc₁.2 (hlen _ hdFb) (onw _ hdFb)
  set r₁ := rotStep ops (dartKeepDual x dL) 1 c₁ with hr₁_def
  have kr₁ : (r₁.2.right, r₁.2.left) = rotW C x wt ops (dartKeepDual x dL)
      (ops.gatherR e.2.right e.2.left sR.2.right sR.2.left) (ops.gatherL e.2.right e.2.left sR.2.right sR.2.left) := by
    show (Option.map _ _, Option.map _ _) = _
    rw [hc₁.1.1, baseWord_lt (i := dartKeepDual x dL) hdFb]; rfl
  replace kr₁ := Prod.ext_iff.mp kr₁
  dsimp only at kr₁
  rw [keR.1, keR.2, ksR.1, ksR.2] at kr₁
  -- the left sector beside it, closed at the left wire
  have hsL := dartStep_cov hcw hon hbf hbc hrc hgc dL hL r₁.1 hr₁.1
    (fun b hb => cov b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))))
  have ksL := Prod.ext_iff.mp (dartStep_sides C x wt ops B banks dL hL r₁.1 hr₁.1.agrees)
  dsimp only at ksL
  set sL := dartStep C x wt ops B banks dL r₁.1 with hsL_def
  have hmm₂ : ∀ b ∈ r₁.2.right.toList ++ r₁.2.left.toList ++ sL.2.right.toList ++ sL.2.left.toList ++
      (ops.gatherR r₁.2.right r₁.2.left sL.2.right sL.2.left).toList ++
      (ops.gatherL r₁.2.right r₁.2.left sL.2.right sL.2.left).toList, b ∈ banks := fun b hb => cov b (by
    rw [kr₁.1, kr₁.2, ksL.1, ksL.2] at hb
    simp only [List.mem_append] at hb
    rcases hb with ((((h | h) | h) | h) | h) | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_right _ h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dartW_sides_mem C x wt ops B dL b (List.mem_append_left _ h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dartW_sides_mem C x wt ops B dL b (List.mem_append_right _ h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_left _ h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_append_right _ h)))))))
  have hj₂ := juxtStep_cov ops banks (bankBase C x wt) hbw hgc (f₁ := r₁.2) (rf := sL) hsL.1 hr₁.2 hsL.2 hmm₂
  exact closeStep_cov hj₂.1 hj₂.2 (hlen _ hFb)

/-- **The further pairs of a face keep the nodes covered.** -/
theorem pairsRest_cov : ∀ (l : List (Fin (board D x).dartCount)), RLPairs x l → (∀ d ∈ l, icol x d = false) →
    ∀ rf : Record × BVForm, CovAt Cat K (entranceBase C x wt K banks).program rf.1 → SidesBank bank rf.2 →
    (∀ b ∈ (pairsRestW C x wt ops B l (rf.2.right, rf.2.left)).1, b ∈ banks) →
    (∀ b ∈ wiresOf (rf.2.right, rf.2.left), b ∈ banks) →
    CovAt Cat K (entranceBase C x wt K banks).program (pairsRest C x wt ops B banks l rf).1 ∧
      SidesBank bank (pairsRest C x wt ops B banks l rf).2
  | [], _, _, _, hp, h, _, _ => ⟨hp, h⟩
  | [_], hl, _, _, _, _, _, _ => by simp [RLPairs] at hl
  | dR :: dL :: l, hl, hc, rf, hp, h, hcov, hrf => by
    obtain ⟨shR, shL, hl'⟩ := hl
    have hcR := hc dR (by simp)
    have hc_l := hc dL (by simp)
    simp only [pairsRestW, List.mem_append] at hcov
    have hP := pairStep_cov hcw hon hbf hbc hrc hgc dR dL hcR hc_l shR shL rf.1 hp (fun b hb => hcov b (Or.inl (Or.inl hb)))
    have ksP' := Prod.ext_iff.mp (pairStep_sides C x wt ops B banks dR dL hcR hc_l rf.1 hp.agrees)
    dsimp only at ksP'
    have hJ := juxtStep_cov ops banks (bankBase C x wt) (fun _ _ _ hm => baseWord_bank hm) hgc (f₁ := rf.2)
      (rf := pairStep C x wt ops B banks dR dL rf.1) hP.1 h hP.2 (fun b hb => by
        rw [ksP'.1, ksP'.2] at hb
        simp only [List.mem_append] at hb
        rcases hb with ((((h | h) | h) | h) | h) | h
        · exact hrf b (List.mem_append_left _ h)
        · exact hrf b (List.mem_append_right _ h)
        · exact hcov b (Or.inl (Or.inl (pairBankW_sides_mem C x wt ops B dR dL b (List.mem_append_left _ h))))
        · exact hcov b (Or.inl (Or.inl (pairBankW_sides_mem C x wt ops B dR dL b (List.mem_append_right _ h))))
        · exact hcov b (Or.inl (Or.inr (List.mem_append_left _ h)))
        · exact hcov b (Or.inl (Or.inr (List.mem_append_right _ h))))
    have kJ : ((juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).2.right,
        (juxtStep banks (bankBase C x wt) ops rf.2 (pairStep C x wt ops B banks dR dL rf.1)).2.left) =
        gatherW ops rf.2.right rf.2.left (pairBankW C x wt ops B dR dL).2.1 (pairBankW C x wt ops B dR dL).2.2 := by
      show (ops.gatherR _ _ _ _, ops.gatherL _ _ _ _) = _
      rw [ksP'.1, ksP'.2]; rfl
    rw [pairsRest]
    exact pairsRest_cov l hl' (fun d hd => hc d (by simp [hd])) _ hJ.1 hJ.2
      (fun b hb => hcov b (Or.inr (by rw [kJ] at hb; exact hb)))
      (fun b hb => hcov b (Or.inl (Or.inr (by rw [kJ] at hb; exact hb))))

/-- **The content of a face keeps the nodes covered.** -/
theorem faceStep_cov (d : Fin (board D x).dartCount) (hd : d ∈ faceStarts x) (r : Record)
    (hr : CovAt Cat K (entranceBase C x wt K banks).program r) (hcov : ∀ b ∈ (faceW C x wt ops B d).1, b ∈ banks) :
    CovAt Cat K (entranceBase C x wt K banks).program (faceStep C x wt ops B banks d r).1 ∧
      SidesBank bank (faceStep C x wt ops B banks d r).2 := by
  obtain ⟨hc, hs⟩ := start_props hd
  have hrl := rlPairs_reverse x d hs
  have hcol : ∀ e ∈ (faceWalk x d).reverse, icol x e = false :=
    fun e he => icol_faceWalk x d hc e (List.mem_reverse.mp he)
  have hne := faceWalk_ne_nil d
  unfold faceStep
  split
  next dR dL l heq =>
    rw [heq] at hrl hcol
    unfold faceW at hcov
    rw [heq] at hcov
    simp only [List.mem_append] at hcov
    obtain ⟨shR, shL, hl⟩ := hrl
    have hP := pairStep_cov hcw hon hbf hbc hrc hgc dR dL (hcol dR (by simp)) (hcol dL (by simp)) shR shL r hr
      (fun b hb => hcov b (Or.inl hb))
    have ksP := pairStep_sides C x wt ops B banks dR dL (hcol dR (by simp)) (hcol dL (by simp)) r hr.agrees
    exact pairsRest_cov hcw hon hbf hbc hrc hgc l hl (fun e he => hcol e (by simp [he])) _ hP.1 hP.2
      (fun b hb => hcov b (Or.inr (by rw [ksP] at hb; exact hb)))
      (fun b hb => hcov b (Or.inl (pairBankW_sides_mem C x wt ops B dR dL b (by rw [ksP] at hb; exact hb))))
  next hno =>
    exfalso
    rcases hw : (faceWalk x d).reverse with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact hne (List.reverse_eq_nil_iff.mp hw)
    · rw [hw] at hrl; simp [RLPairs] at hrl
    · exact hno a b l hw

/-- **The faces keep the nodes covered.** -/
theorem facesStep_cov : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    CovAt Cat K (entranceBase C x wt K banks).program r → (∀ d ∈ ds, d ∈ faceStarts x) →
    (∀ b ∈ facesW C x wt ops B ds, b ∈ banks) →
    CovAt Cat K (entranceBase C x wt K banks).program (facesStep C x wt ops B banks first ds r).1
  | _, [], _, hr, _, _ => hr
  | first, d :: ds, r, hr, hds, hcov => by
    simp only [facesW, List.mem_append] at hcov
    have hface := faceStep_cov hcw hon hbf hbc hrc hgc d (hds d (by simp)) r hr (fun b hb => hcov b (Or.inl hb))
    simp only [facesStep]
    have hrf : CovAt Cat K (entranceBase C x wt K banks).program (if first = true then
        scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r).1 := by
      split
      · exact (scalarsStep_cov _ hface.1 hface.2).1
      · exact hface.1
    exact facesStep_cov false ds _ hrf (fun d' hd' => hds d' (by simp [hd'])) (fun b hb => hcov b (Or.inr hb))

/-- **The record of `D₀` with forms is covered by the catalogue** (Lemma 14.21, Lemma 14.23). -/
theorem entranceWithForms_covered (hcov : ∀ b ∈ entranceBanks C x wt ops B, b ∈ banks) :
    Record.Covered Cat K (entranceWithForms C x wt ops B banks) := by
  have h := facesStep_cov hcw hon hbf hbc hrc hgc true (faceStarts x) (entranceBase C x wt K banks)
    ⟨rfl, fun e he => by simp [entranceBase] at he⟩ (fun _ hd => hd) hcov
  intro e he
  have hp : (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program :=
    entranceWithForms_program C x wt K ops B banks
  show Cat.NodeCovered (entranceWithForms C x wt ops B banks).program K e
  rw [hp]
  exact h.2 e he

end Instance

end SymPlGH.Paper.Section14Record
