module

public import SymPlGH.Paper.Section14RecordEntranceRunInvNodes
public import SymPlGH.Paper.Section14RecordEntranceRunInvForms
public import SymPlGH.Paper.Section14RecordRotSidesFaces

/-!
# The sides of the maps of the rotations at the entrance (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

Every step that writes the contents of the faces of `D₀` with their forms keeps the program and the sides of the maps
of the rotations: the boxes, the cups, the closings, the fixed scalars and the juxtapositions write no map of a
rotation, and each rotation turns by one letter across a node of the program of `D₀`, whose string has one letter.
So the record of `D₀` with forms has sides for the maps of its rotations (`entranceWithForms_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-- **A record on the program `ws` whose maps of rotations read sides of rotations.** -/
def EntRotSides (ws : WordProgram) (r : Record) : Prop := r.program = ws ∧ r.RotSides

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ) {ws : WordProgram}

theorem EntRotSides.plain {r : Record} (h : EntRotSides ws r) {es : List ENode}
    (hes : ∀ e ∈ es, ∀ tR tL j k, e ≠ .rotMap tR tL j k) : EntRotSides ws (r.pushExprs es) :=
  ⟨by rw [Record.pushExprs_program]; exact h.1, pushExprs_rotSides_plain h.2 es hes⟩

theorem boxStep_entRot (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) {r : Record} (h : EntRotSides ws r) :
    EntRotSides ws (boxStep banks base₀ R L tag t g r).1 :=
  h.plain (by simp)

theorem cupStep_entRot (p : ℕ) {r : Record} (h : EntRotSides ws r) : EntRotSides ws (cupStep p r).1 :=
  h.plain (by simp)

theorem closeStep_entRot (i p : ℕ) {rf : Record × BVForm} (h : EntRotSides ws rf.1) :
    EntRotSides ws (closeStep i p rf).1 :=
  h.plain (by simp)

theorem scalarStep_entRot (c : ℕ) {rf : Record × BVForm} (h : EntRotSides ws rf.1) :
    EntRotSides ws (scalarStep c rf).1 :=
  h.plain (by simp)

theorem scalarsStep_entRot : ∀ (cs : List ℕ) {rf : Record × BVForm}, EntRotSides ws rf.1 →
    EntRotSides ws (scalarsStep cs rf).1
  | [], _, h => h
  | c :: cs, rf, h => by
    show EntRotSides ws (scalarsStep cs (scalarStep c rf)).1
    exact scalarsStep_entRot cs (scalarStep_entRot c h)

theorem juxtStep_entRot (f₁ : BVForm) {rf : Record × BVForm} (h : EntRotSides ws rf.1) :
    EntRotSides ws (juxtStep banks base₀ ops f₁ rf).1 := by
  have h₁ : EntRotSides ws (rf.1.pushExprs [.fixedMap (ops.gatherTag f₁.right f₁.left rf.2.right rf.2.left)
      (bankNodes banks base₀ (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left)
        (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left))
      (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ rf.2.right rf.2.left)]) :=
    h.plain (by simp)
  exact h₁.plain (by simp [juxtNodes])

/-- **A rotation by one letter across a node of the program whose string has one letter** keeps the sides of the
maps of the rotations. -/
theorem rotStep_entRot (hinv : ops.rotInv = true) {p : ℕ} (hp : p < ws.length) (h1 : (ws.word p).length = 1)
    {rf : Record × BVForm} (h : EntRotSides ws rf.1) : EntRotSides ws (rotStep ops p 1 rf).1 := by
  obtain ⟨hw, hs⟩ := h
  refine ⟨by show (rf.1.pushExprs _).program = ws; rw [Record.pushExprs_program]; exact hw, ?_⟩
  exact rotateNodes_rotSides ops hinv hs rf.2 p 1 (by rw [hw]; exact hp) (by rw [hw]; exact h1)

end Steps

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)
variable {ws : WordProgram} (hinv : ops.rotInv = true)
  (hone : ∀ p < (entranceAt C x wt).program.length, p < ws.length ∧ (ws.word p).length = 1)

include hinv hone

theorem sectorStep_entRot (v : PublicExteriorSite (seedGraph x)) (k : ℕ) {r : Record} (hr : EntRotSides ws r) :
    EntRotSides ws (sectorStep C x wt ops B banks (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k r).1 := by
  have hs := site_lt' C x wt v
  have hm1 := halfDegree_pos x v
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  unfold nodesPerSite at hs
  unfold sectorStep
  split_ifs with h1 h0 h2
  · exact boxStep_entRot _ _ _ _ _ _ _ hr
  · exact cupStep_entRot _ hr
  · have hq := hone (o + m + (k + 1)) (by omega)
    exact rotStep_entRot ops hinv hq.1 hq.2 (boxStep_entRot _ _ _ _ _ _ _ hr)
  · have hq := hone (o + 2 * m) (by omega)
    have ha := rotStep_entRot ops hinv hq.1 hq.2 (rf := boxStep banks (bankBase C x wt) (B.sR (shoreSide v) m m)
      (B.sL (shoreSide v) m m) (B.sTag (shoreSide v) m m) (C.split (shoreSide v) m) [o + m, keepDual m o k,
        o + 2 * m - 1] r) (boxStep_entRot _ _ _ _ _ _ _ hr)
    exact closeStep_entRot 2 (o + m) (juxtStep_entRot ops banks _ _ (boxStep_entRot _ _ _ _ _ _ _ ha))

theorem dartStep_entRot (d : Fin (board D x).dartCount) {r : Record} (hr : EntRotSides ws r) :
    EntRotSides ws (dartStep C x wt ops B banks d r).1 :=
  sectorStep_entRot C x wt ops B banks hinv hone (dartSite x d) (sectorIndex x d) hr

theorem pairStep_entRot (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false)
    {r : Record} (hr : EntRotSides ws r) : EntRotSides ws (pairStep C x wt ops B banks dR dL r).1 := by
  have qR := hone _ (dartKeepDual_lt' C x wt dR hR)
  have qL := hone _ (dartKeepDual_lt' C x wt dL hL)
  unfold pairStep
  exact closeStep_entRot _ _ (juxtStep_entRot ops banks _ _
    (dartStep_entRot C x wt ops B banks hinv hone dL (rotStep_entRot ops hinv qL.1 qL.2
      (closeStep_entRot _ _ (juxtStep_entRot ops banks _ _ (dartStep_entRot C x wt ops B banks hinv hone dR
        (rotStep_entRot ops hinv qR.1 qR.2 (boxStep_entRot _ _ _ _ _ _ _ hr))))))))

theorem pairsRest_entRot : ∀ (l : List (Fin (board D x).dartCount)), (∀ d ∈ l, icol x d = false) →
    ∀ {rf : Record × BVForm}, EntRotSides ws rf.1 → EntRotSides ws (pairsRest C x wt ops B banks l rf).1
  | dR :: dL :: l, hl, rf, h => by
    rw [pairsRest]
    exact pairsRest_entRot l (fun d hd => hl d (by simp [hd])) (juxtStep_entRot ops banks (bankBase C x wt) _
      (pairStep_entRot C x wt ops B banks hinv hone dR dL (hl dR (by simp)) (hl dL (by simp)) h))
  | [], _, _, h => h
  | [_], _, _, h => h

theorem faceStep_entRot (d : Fin (board D x).dartCount) (hd : icol x d = false) {r : Record}
    (hr : EntRotSides ws r) : EntRotSides ws (faceStep C x wt ops B banks d r).1 := by
  have hcol : ∀ e ∈ (faceWalk x d).reverse, icol x e = false :=
    fun e he => icol_faceWalk x d hd e (List.mem_reverse.mp he)
  unfold faceStep
  split
  next dR dL l heq =>
    rw [heq] at hcol
    exact pairsRest_entRot C x wt ops B banks hinv hone l (fun e he => hcol e (by simp [he]))
      (pairStep_entRot C x wt ops B banks hinv hone dR dL (hcol dR (by simp)) (hcol dL (by simp)) hr)
  next => exact boxStep_entRot _ _ _ _ _ _ _ hr

theorem facesStep_entRot : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) {r : Record},
    (∀ d ∈ ds, icol x d = false) → EntRotSides ws r →
    EntRotSides ws (facesStep C x wt ops B banks first ds r).1
  | _, [], _, _, hr => hr
  | first, d :: ds, r, hds, hr => by
    have hface := faceStep_entRot C x wt ops B banks hinv hone d (hds d (by simp)) hr
    simp only [facesStep]
    apply facesStep_entRot false ds (fun d' hd' => hds d' (by simp [hd']))
    split
    · exact scalarsStep_entRot _ hface
    · exact hface

end Instance

section Entrance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The record of `D₀` with forms has sides for the maps of its rotations** (Lemma 14.21, proof of Lemma 14.23,
`Boxes`): each map of a rotation reads, at its two sides, the identity of the one-letter string of a node of the
program, or the inverse map of the kit of that string past a bank wire. -/
theorem entranceWithForms_rotSides (hinv : ops.rotInv = true) :
    (entranceWithForms C x wt ops B banks).RotSides := by
  classical
  have hP : ProgramOfLeaves (entranceBase C x wt K banks).program := by
    have h := entranceWithForms_programOfLeaves C x wt K ops B banks
    rw [entranceWithForms_program C x wt K ops B banks] at h
    exact h
  have hone : ∀ p < (entranceAt C x wt).program.length,
      p < (entranceBase C x wt K banks).program.length ∧
        ((entranceBase C x wt K banks).program.word p).length = 1 := by
    intro p hp
    have hl : p < (entranceBase C x wt K banks).program.length := by
      simp only [entranceBase, List.length_append]; omega
    exact ⟨hl, length_word_of_leaves _ hP p hl⟩
  have h := facesStep_entRot C x wt ops B banks hinv hone true (faceStarts x)
    (r := entranceBase C x wt K banks)
    (fun d hd => by
      simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hd
      exact hd.2.1)
    ⟨rfl, fun i _ _ _ _ hi => by simp [entranceBase] at hi⟩
  exact Record.rotSides_congr rfl rfl h.2

end Entrance

end SymPlGH.Paper.Section14Record
