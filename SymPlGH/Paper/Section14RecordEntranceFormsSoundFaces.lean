module

public import SymPlGH.Paper.Section14RecordEntranceFormsSoundRotate
public import SymPlGH.Paper.Section14RecordEntranceFormsBanks


/-!
# The base-vector forms of the record of `D₀` are sound (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

At the kit, every box of the entrance has the form of its completed map on the base vectors of the wires of `B`
(`EntranceBoxForms`). Then every sector, pair of sectors and face of the record `entranceWithForms` is written with a
good form (`sectorStep_good`, `pairStep_good`, `faceStep_good`): each rotation is across the dual of the rotated
letter and each closing closes a wire against its dual. So the forms of the record are sound, their nodes and maps
have their items, their wires are bank wires and their maps are generated (`entranceWithForms_forms`).

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Kit

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The forms of the boxes of the entrance at the kit** (proof of Lemma 14.23, `Boxes`): for the box `w_f` of the
weight of a vertex, the split box of the corner `i ≥ 2` of a vertex and the box of an edge, the wires of `B` lie in
the banks of their sides, the completed map of the box gives the box on their base vectors, and it is generated. -/
structure EntranceBoxForms (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
    (K : RecordKit) (Kt : OpenKit) (bank : Bool → ℕ → Prop) (Gen : NVal → Prop) (B : EntranceBoxData) : Prop where
  wbox : ∀ v : PublicExteriorSite (seedGraph x), OptBank bank true (B.wR (wt v)) ∧ OptBank bank false (B.wL (wt v)) ∧
    FormOf K.A.dim Kt (K.fixedVal (C.wbox (wt v)) [] (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v))))
      (K.baseOf (B.wR (wt v)) (B.wL (wt v)))
      (K.fixedVal (B.wTag (wt v)) (K.baseWordOf (B.wR (wt v)) (B.wL (wt v)))
        (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v)))) ∧
    Gen (K.fixedVal (B.wTag (wt v)) (K.baseWordOf (B.wR (wt v)) (B.wL (wt v)))
      (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v))))
  split : ∀ (v : PublicExteriorSite (seedGraph x)) (i : ℕ), 2 ≤ i → i ≤ halfDegree x v →
    OptBank bank true (B.sR (shoreSide v) (halfDegree x v) i) ∧
    OptBank bank false (B.sL (shoreSide v) (halfDegree x v) i) ∧
    FormOf K.A.dim Kt (K.fixedVal (C.split (shoreSide v) i) [] (splitWord C (shoreSide v) (halfDegree x v) i))
      (K.baseOf (B.sR (shoreSide v) (halfDegree x v) i) (B.sL (shoreSide v) (halfDegree x v) i))
      (K.fixedVal (B.sTag (shoreSide v) (halfDegree x v) i)
        (K.baseWordOf (B.sR (shoreSide v) (halfDegree x v) i) (B.sL (shoreSide v) (halfDegree x v) i))
        (splitWord C (shoreSide v) (halfDegree x v) i)) ∧
    Gen (K.fixedVal (B.sTag (shoreSide v) (halfDegree x v) i)
      (K.baseWordOf (B.sR (shoreSide v) (halfDegree x v) i) (B.sL (shoreSide v) (halfDegree x v) i))
      (splitWord C (shoreSide v) (halfDegree x v) i))
  edge : OptBank bank true B.eR ∧ OptBank bank false B.eL ∧
    FormOf K.A.dim Kt (K.fixedVal C.edgeBox [] (edgeWord C)) (K.baseOf B.eR B.eL)
      (K.fixedVal B.eTag (K.baseWordOf B.eR B.eL) (edgeWord C)) ∧
    Gen (K.fixedVal B.eTag (K.baseWordOf B.eR B.eL) (edgeWord C))

/-- **The kit of the forms of the entrance**: the dimensions of the record kit are those of the open kit, the
passages have their laws on the listed letters, the generated maps are closed under the operations of the form
rules, the transports are read in the orientation of their items, the bank wires are listed letters and bank wires
of the record kit, the generated maps are maps of the system of the record kit, the program of
`D₀` writes words of listed letters, the class wire of the second corner of every vertex is `W_{s,1}`, and the
boxes have their forms. -/
structure EntranceFormsKit (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
    {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) : Prop where
  dim : K.A.dim = Kt.dim
  pass : PassLaws Kt letters
  closure : MapClosure K.A.dim letters Gen
  rotInv : ops.rotInv = true
  bankLetters : ∀ s b, bank s b → (K.wire b).1 ∈ letters
  bankKit : ∀ s b, bank s b → K.bank s (K.wire b)
  genKit : ∀ A : NVal, Gen A → K.gen A.src A.tgt A.f
  onWord : ∀ p < (entranceAt C x wt).program.length, MagicBlocks.OnWord letters ((entranceAt C x wt).program.word p)
  classWires : EntranceClassWires C
  boxes : EntranceBoxForms C x wt K Kt bank Gen B

end Kit

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData} {banks : List ℕ}

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts


/-! ## The program with the bank leaves -/

theorem baseWord_lt {i : ℕ} (hi : i < (entranceAt C x wt).program.length) : (entranceBase C x wt K banks).program.word i = (entranceAt C x wt).program.word i :=
  WordProgram.word_append _ _ hi

theorem baseWord_bank {b : ℕ} (hb : b ∈ banks) : (entranceBase C x wt K banks).program.word (bankNode banks (bankBase C x wt) b) = [K.wire b] := by
  have hi : banks.idxOf b < banks.length := List.idxOf_lt_length_of_mem hb
  have he : (entranceBase C x wt K banks).program = (entranceAt C x wt).program ++ banks.map fun b => .letter (K.wire b).1 (K.wire b).2 := rfl
  have hl : bankNode banks (bankBase C x wt) b < (entranceBase C x wt K banks).program.length := by
    rw [he]; simp [bankNode, bankBase]; omega
  have hg : (entranceBase C x wt K banks).program[bankNode banks (bankBase C x wt) b] = .letter (K.wire b).1 (K.wire b).2 := by
    simp only [he, bankNode, bankBase]
    rw [List.getElem_append_right (by omega)]
    simp [List.getElem_idxOf hi]
  rw [word_letter _ _ hl _ _ hg]

theorem bankWords {r : Record} (hr : r.program = (entranceBase C x wt K banks).program) :
    ∀ s b, bank s b → b ∈ banks → r.program.word (bankNode banks (bankBase C x wt) b) = [K.wire b] :=
  fun _ _ _ hm => by rw [hr]; exact baseWord_bank hm

variable (hk : EntranceFormsKit C x wt ops B)
include hk

theorem onWord_base {r : Record} (hr : r.program = (entranceBase C x wt K banks).program) {p : ℕ} (hp : p < (entranceAt C x wt).program.length) :
    MagicBlocks.OnWord letters (r.program.word p) := by
  rw [hr, baseWord_lt hp]; exact hk.onWord p hp

omit hk in
theorem boxTgt (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) (base₀ : ℕ) :
    (nodeValue K (boxStep banks base₀ R L tag t g r).1 (boxStep banks base₀ R L tag t g r).2.node).tgt =
      legWord r.program g := by
  rw [(boxStep_ok K banks base₀ R L tag t g r).2]; rfl

omit hk in
theorem siteNode_lt (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < nodesPerSite (halfDegree x v)) :
    siteOffset x v + j < (entranceAt C x wt).program.length :=
  (efWord_of_get C x wt _ _ (efProgram_node C x wt v j hj)).1

omit hk in
theorem keepNode_lt (v : PublicExteriorSite (seedGraph x)) {k : ℕ} (hk : k < halfDegree x v) :
    keepNode (halfDegree x v) (siteOffset x v) k < (entranceAt C x wt).program.length := by
  unfold keepNode
  split_ifs
  · exact siteNode_lt v (by unfold nodesPerSite; omega)
  · rw [Nat.add_assoc]; exact siteNode_lt v (by unfold nodesPerSite; omega)

omit hk in
theorem keepDual_lt (v : PublicExteriorSite (seedGraph x)) {k : ℕ} (hk : k < halfDegree x v) :
    keepDual (halfDegree x v) (siteOffset x v) k < (entranceAt C x wt).program.length := by
  unfold keepDual
  split_ifs
  · exact siteNode_lt v (by unfold nodesPerSite; omega)
  · rw [Nat.add_assoc]; exact siteNode_lt v (by unfold nodesPerSite; omega)
  · rw [show siteOffset x v + 3 * halfDegree x v - 1 + k = siteOffset x v + (3 * halfDegree x v - 1 + k) by omega]
    exact siteNode_lt v (by unfold nodesPerSite; omega)

/-! ## The sectors -/

/-- **The sector of a corner** is written with a good form, and its node has the incidence letter followed by one
letter for each item of its dart. -/
theorem sectorStep_good (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hkm : k < halfDegree x v) (r : Record)
    (hr : r.program = (entranceBase C x wt K banks).program) (hw : r.WellTyped K)
    (hcov : ∀ b ∈ (sectorW C x wt ops B (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).1, b ∈ banks) :
    (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1.GoodForm K Kt bank Gen
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2 ∧
    ∃ T, (nodeValue K (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1
      (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).2.node).tgt =
        incLetter C (shoreSide v) :: T ∧ T.length = (sectorItems (siteOffset x v) (halfDegree x v) k).length := by
  have hbw := bankWords (bank := bank) hr
  have hkd := keepDual_lt (C := C) (wt := wt) v hkm
  set s := shoreSide v with hs
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have lt : ∀ j, j < nodesPerSite m → o + j < (entranceAt C x wt).program.length := fun j hj => siteNode_lt v hj
  have hnps : nodesPerSite m = 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1) := rfl
  have wc : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + j) = [(C.classWire s m j, false)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt j (by omega))]; exact efWord_class C x wt v j h1 h2
  have wcd : ∀ j, 1 ≤ j → j ≤ m → r.program.word (o + (m + j)) = [(C.classWire s m j, true)] := fun j h1 h2 => by
    rw [hr, baseWord_lt (lt (m + j) (by omega))]; exact efWord_classDual C x wt v j h1 h2
  have wo : r.program.word o = [(C.readoutWire (wt v), true)] := by
    rw [hr, baseWord_lt (by simpa using lt 0 (by omega))]; exact efWord_readout C x wt v
  have wi : r.program.word (keepDual m o k) = [(C.classWire s 1 1, true)] := by
    rw [hr, baseWord_lt hkd]; exact efWord_keepDual C x wt hk.classWires v k hkm
  have hdim := hk.dim
  have PL := hk.pass
  have M := hk.closure
  unfold sectorStep
  split_ifs with h1 h0 h2
  · -- a vertex of half-degree one: the box `w_f`
    obtain ⟨bR, bL, hf, hg⟩ := hk.boxes.wbox v
    have e2 : o + 2 = o + (m + 1) := by omega
    have hW : legWord r.program [o + 2, o] = wboxWord C s m (C.readoutWire (wt v)) := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e2, wcd 1 le_rfl (by omega), wo]
      simp [wboxWord, h1]
    have hm : ∀ b ∈ (B.wR (wt v)).toList ++ (B.wL (wt v)).toList, b ∈ banks := fun b hb => hcov b (by
      unfold sectorW; rw [if_pos h1]; exact hb)
    refine ⟨boxStep_good ops banks _ _ _ [o + 2, o] r hbw bR bL hm ?_ (by rw [hW]; exact hf) (by rw [hW]; exact hg) hw,
      [(C.readoutWire (wt v), true)], ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [e2, wcd 1 le_rfl (by omega)]; rfl
      · rw [wo]; rfl
    · rw [boxTgt, hW]; simp [wboxWord, incLetter, h1]
    · rw [efLength_sectorItems]; split_ifs <;> (try simp) <;> omega
  · -- the first sector: the cup of the incidence wire
    refine ⟨cupStep_good PL M _ r (by rw [wi]; rfl) (onWord_base hk hr hkd) hw, [(C.classWire s 1 1, false)], ?_, ?_⟩
    · rw [(cupStep_ok K _ r).2, wi]; rfl
    · rw [efLength_sectorItems]; split_ifs <;> (try simp) <;> omega
  · -- a middle sector: a split box rotated by one letter
    obtain ⟨bR, bL, hf, hg⟩ := hk.boxes.split v (k + 1) (by omega) (by omega)
    have e1 : o + k + 1 = o + (k + 1) := by omega
    have e3 : o + m + k = o + (m + k) := by omega
    have hW : legWord r.program [o + k + 1, keepDual m o k, o + m + k] = splitWord C s m (k + 1) := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e1, e3, wc (k + 1) (by omega) (by omega), wi, wcd k (by omega) (by omega)]
      simp [splitWord, incLetter]
    have hb := boxStep_good ops banks (bankBase C x wt) (B.sTag s m (k + 1)) (C.split s (k + 1))
      [o + k + 1, keepDual m o k, o + m + k] r hbw bR bL (fun b hb => hcov b (by
        unfold sectorW; rw [if_neg h1, if_neg h0, if_pos h2]; exact List.mem_append_left _ hb)) (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [e1, wc (k + 1) (by omega) (by omega)]; rfl
        · rw [wi]; rfl
        · rw [e3, wcd k (by omega) (by omega)]; rfl) (by rw [hW]; exact hf) (by rw [hW]; exact hg) hw
    have hbok := boxStep_ok K banks (bankBase C x wt) (B.sR s m (k + 1)) (B.sL s m (k + 1)) (B.sTag s m (k + 1))
      (C.split s (k + 1)) [o + k + 1, keepDual m o k, o + m + k] r
    have e4 : o + m + (k + 1) = o + (m + (k + 1)) := by omega
    refine ⟨rotStep_good ops hdim PL M hk.rotInv hk.bankLetters hb _ (a := (C.classWire s m (k + 1), false))
      (R := [incLetter C s, (C.classWire s m k, true)]) ?_ ?_ ?_,
      [(C.classWire s m k, true), (C.classWire s m (k + 1), false)], ?_, ?_⟩
    · rw [hbok.1.1.program, e4, wcd (k + 1) (by omega) (by omega)]; rfl
    · rw [hbok.1.1.program]; exact onWord_base hk hr (by have := lt (m + (k + 1)) (by omega); omega)
    · rw [boxTgt, hW]; rfl
    · rw [(rotStep_ok K ops _ 1 hbok.1).2]
      show (nodeValue K _ _).tgt.drop 1 ++ (nodeValue K _ _).tgt.take 1 = _
      rw [boxTgt, hW]; rfl
    · rw [efLength_sectorItems]; split_ifs <;> simp <;> omega
  · -- the last sector: a split box rotated by one letter, beside the box `w_f`, closed
    have hkm' : k + 1 = m := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨bR, bL, hf, hg⟩ := hk.boxes.split v m hm2 le_rfl
    obtain ⟨wR, wL, wf, wg⟩ := hk.boxes.wbox v
    have e3 : o + 2 * m - 1 = o + (m + (m - 1)) := by omega
    have hW : legWord r.program [o + m, keepDual m o k, o + 2 * m - 1] = splitWord C s m m := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e3, wc m (by omega) le_rfl, wi, wcd (m - 1) (by omega) (by omega)]
      simp [splitWord, incLetter]
    have hb := boxStep_good ops banks (bankBase C x wt) (B.sTag s m m) (C.split s m)
      [o + m, keepDual m o k, o + 2 * m - 1] r hbw bR bL (fun b hb => hcov b (by
        unfold sectorW; rw [if_neg h1, if_neg h0, if_neg h2]; simp only [wiresOf, List.mem_append] at hb ⊢; tauto))
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [wc m (by omega) le_rfl]; rfl
        · rw [wi]; rfl
        · rw [e3, wcd (m - 1) (by omega) (by omega)]; rfl) (by rw [hW]; exact hf) (by rw [hW]; exact hg) hw
    have hbok := boxStep_ok K banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
      [o + m, keepDual m o k, o + 2 * m - 1] r
    have e4 : o + 2 * m = o + (m + m) := by omega
    have ha := rotStep_good ops hdim PL M hk.rotInv hk.bankLetters hb (o + 2 * m)
      (a := (C.classWire s m m, false)) (R := [incLetter C s, (C.classWire s m (m - 1), true)])
      (by rw [hbok.1.1.program, e4, wcd m (by omega) le_rfl]; rfl)
      (by rw [hbok.1.1.program]; exact onWord_base hk hr (by have := lt (m + m) (by omega); omega))
      (by rw [boxTgt, hW]; rfl)
    set a := rotStep ops (o + 2 * m) 1
      (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r) with ha_def
    have haok := rotStep_ok K ops (o + 2 * m) 1 hbok.1
    have hap : a.1.program = r.program := haok.1.1.program
    have hW' : legWord a.1.program [o + 2 * m, o] = wboxWord C s m (C.readoutWire (wt v)) := by
      simp only [hap, legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e4, wcd m (by omega) le_rfl, wo]
      rfl
    have hb' := boxStep_good ops banks (bankBase C x wt) (B.wTag (wt v)) (C.wbox (wt v)) [o + 2 * m, o] a.1
      (by rw [hap]; exact hbw) wR wL (fun b hb => hcov b (by
        unfold sectorW; rw [if_neg h1, if_neg h0, if_neg h2]; simp only [wiresOf, List.mem_append] at hb ⊢; tauto))
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [hap]
        rcases hq with rfl | rfl
        · rw [e4, wcd m (by omega) le_rfl]; rfl
        · rw [wo]; rfl) (by rw [hW']; exact wf) (by rw [hW']; exact wg) ha.typed
    set b := boxStep banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1 with hb_def
    have hbbok := boxStep_ok K banks (bankBase C x wt) (B.wR (wt v)) (B.wL (wt v)) (B.wTag (wt v)) (C.wbox (wt v))
      [o + 2 * m, o] a.1
    have hbbp : b.1.program = r.program := hbbok.1.1.program.trans hap
    have haR : (a.2.right, a.2.left) = rotW C x wt ops (o + 2 * m) (B.sR s m m) (B.sL s m m) := by
      show ((B.sR s m m).map _, (B.sL s m m).map _) = _
      rw [hbok.1.1.program, hr, baseWord_lt (by have := lt (m + m) (by omega); omega)]; rfl
    replace haR := Prod.ext_iff.mp haR
    dsimp only at haR
    have hj := juxtStep_good ops banks (bankBase C x wt) hdim M (f₁ := a.2) (rf := b)
      (by rw [hbbp]; exact hbw) (fun b' hb' => hcov b' (by
        show b' ∈ (sectorW C x wt ops B s (wt v) m o k).1
        unfold sectorW; rw [if_neg h1, if_neg h0, if_neg h2]
        change b' ∈ a.2.right.toList ++ a.2.left.toList ++ (B.wR (wt v)).toList ++ (B.wL (wt v)).toList ++
          (ops.gatherR a.2.right a.2.left (B.wR (wt v)) (B.wL (wt v))).toList ++
          (ops.gatherL a.2.right a.2.left (B.wR (wt v)) (B.wL (wt v))).toList at hb'
        rw [haR.1, haR.2] at hb'
        simp only [wiresOf, gatherW, List.mem_append] at hb' ⊢; tauto))
      (ha.ext hbbok.1.1 hb'.typed) hb'
    have hjok := juxtStep_ok K banks (bankBase C x wt) ops a.2 (r := b.1) (rf := b) ⟨Extends.refl _, hbbok.1.2⟩
      (lt_of_lt_of_le haok.1.2 hbbok.1.1.length_le)
    have hjp : (juxtStep banks (bankBase C x wt) ops a.2 b).1.program = r.program := hjok.1.1.program.trans hbbp
    have tBox : (nodeValue K (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m) (B.sTag s m m) (C.split s m)
        [o + m, keepDual m o k, o + 2 * m - 1] r).1 (boxStep banks (bankBase C x wt) (B.sR s m m) (B.sL s m m)
          (B.sTag s m m) (C.split s m) [o + m, keepDual m o k, o + 2 * m - 1] r).2.node).tgt =
        splitWord C s m m := by rw [boxTgt, hW]
    have tA : (nodeValue K a.1 a.2.node).tgt =
        [incLetter C s, (C.classWire s m (m - 1), true), (C.classWire s m m, false)] := by
      rw [haok.2]
      show (nodeValue K _ _).tgt.drop 1 ++ (nodeValue K _ _).tgt.take 1 = _
      rw [tBox]
      simp [splitWord]
    have tB : (nodeValue K b.1 b.2.node).tgt = wboxWord C s m (C.readoutWire (wt v)) := by
      rw [boxTgt, hW']
    have tJ : (nodeValue K (juxtStep banks (bankBase C x wt) ops a.2 b).1
        (juxtStep banks (bankBase C x wt) ops a.2 b).2.node).tgt =
        [incLetter C s, (C.classWire s m (m - 1), true)] ++ (([(C.classWire s m m, false)] ++
          [(C.classWire s m m, true)]) ++ [(C.readoutWire (wt v), true)]) := by
      rw [hjok.2]
      show (nodeValue K b.1 a.2.node).tgt ++ (nodeValue K b.1 b.2.node).tgt = _
      rw [hbbok.1.1.value K haok.1.2, tA, tB]
      simp [wboxWord]
    have hc := closeStep_good hdim PL M hj (o + m) (Y₁ := [incLetter C s, (C.classWire s m (m - 1), true)])
      (Y₂ := [(C.readoutWire (wt v), true)]) (by rw [hjp]; exact onWord_base hk hr (lt m (by omega))) (by
        rw [tJ, hjp, wc m (by omega) le_rfl]
        simp [WordNode.dualWord])
    refine ⟨hc, [(C.classWire s m (m - 1), true), (C.readoutWire (wt v), true)], ?_, ?_⟩
    · rw [(closeStep_ok K 2 (o + m) (r := (juxtStep banks (bankBase C x wt) ops a.2 b).1)
        (rf := juxtStep banks (bankBase C x wt) ops a.2 b) ⟨Extends.refl _, hjok.1.2⟩).2]
      show (nodeValue K _ _).tgt.take 2 ++ (nodeValue K _ _).tgt.drop (2 + 2 * _) = _
      rw [tJ, hjp, wc m (by omega) le_rfl]
      rfl
    · rw [efLength_sectorItems]; split_ifs <;> simp <;> omega

theorem dartStep_good (d : Fin (board D x).dartCount) (hd : icol x d = false) (r : Record) (hr : r.program = (entranceBase C x wt K banks).program)
    (hw : r.WellTyped K) (hcov : ∀ b ∈ (dartW C x wt ops B d).1, b ∈ banks) :
    (dartStep C x wt ops B banks d r).1.GoodForm K Kt bank Gen (dartStep C x wt ops B banks d r).2 ∧
    ∃ T, (nodeValue K (dartStep C x wt ops B banks d r).1 (dartStep C x wt ops B banks d r).2.node).tgt =
        incLetter C (shoreSide (ihost x d)) :: T ∧ T.length = (dartItems x d).length :=
  sectorStep_good hk (dartSite x d) (sectorIndex x d) (ef_sectorIndex_lt x d hd) r hr hw hcov

end Instance

end SymPlGH.Paper.Section14Record
