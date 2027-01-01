module

public import SymPlGH.Decision.Even.Open.StateWBVac
public import SymPlGH.Decision.Even.Open.StateVisitPlan
public import SymPlGH.Decision.Even.Open.StateVisitStep

/-!
# The host visit of the deleted `Q` of a white bigon

A step of the unshaded bigon (proof of Theorem 14.10), on the open
state. After the vacuum step the stack on the stem of the deleted `Q` (at `left⁻¹ (right d)`) visits the other leaves
of the black face `F₁` of `right d` (`WBAt.visitTerm`). The first visit is that of the root corner `d`, entering at the
first sides of the stack: the root tree of the vertex of `d` gains the root strip of the visit, the stack leaves the
deleted `Q`, the corner of the disk at the vertex of `φ d` becomes empty, and the corner of the disk at the vertex of
`d` reads the first sides of the stack before its own. The disk keeps its map, read with the two blocks of its reading
exchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **Substitutions away from the first child** of a COPY vertex keep it. -/
theorem CTree.substMany_copy_cons (t : CTree) : ∀ (σ : List (ℕ × CTree)) (cs : CForest),
    (∀ p ∈ σ, p.1 ∉ t.leaves) → ∃ cs', (CTree.copy (.cons t cs)).substMany σ = .copy (.cons t cs')
  | [], cs, _ => ⟨cs, rfl⟩
  | p :: σ, cs, h => by
      have ht : t.substAt p.1 p.2 = t := CTree.substAt_of_not_mem _ _ t (h p List.mem_cons_self)
      obtain ⟨cs', e⟩ := CTree.substMany_copy_cons t σ (cs.substAt p.1 p.2)
        (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨cs', ?_⟩
      show ((CTree.copy (.cons t cs)).substAt p.1 p.2).substMany σ = _
      simp only [CTree.substAt, CForest.substAt, ht]
      exact e

variable {D : Type} [Fintype D] [DecidableEq D]

section VisitDefs

/-- **The plan of the host visit of the deleted `Q`** of a cleared white bigon: the record of `φ d` split from the
others, its tree with the stack `psQ` taken off, and the host data `OState.visitChoice`. -/
def OState.wbVisitPlan (s : OState D) (d : D) (dsy : List D) (psQ : StripStack) (resty : List CTree) :
    VisitPlan D :=
  ⟨(listSplit s.verts (s.wbRecQ d dsy psQ resty)).1, (listSplit s.verts (s.wbRecQ d dsy psQ resty)).2, facePerm s.S d, (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy), (.copy (CForest.ofList (.leaf (s.cname (s.S.left⁻¹ (s.S.right d))) :: resty)) : CTree),
    s.S.left⁻¹ (s.S.right d), psQ, (s.visitChoice (listSplit s.verts (s.wbRecQ d dsy psQ resty)).1 (listSplit s.verts (s.wbRecQ d dsy psQ resty)).2 (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy) (.copy (CForest.ofList (.leaf (s.cname (s.S.left⁻¹ (s.S.right d))) :: resty)) : CTree) (s.S.left⁻¹ (s.S.right d)) psQ).1, (s.visitChoice (listSplit s.verts (s.wbRecQ d dsy psQ resty)).1 (listSplit s.verts (s.wbRecQ d dsy psQ resty)).2 (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy) (.copy (CForest.ofList (.leaf (s.cname (s.S.left⁻¹ (s.S.right d))) :: resty)) : CTree) (s.S.left⁻¹ (s.S.right d)) psQ).2.1, (s.visitChoice (listSplit s.verts (s.wbRecQ d dsy psQ resty)).1 (listSplit s.verts (s.wbRecQ d dsy psQ resty)).2 (facePerm s.S d) (s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy) (.copy (CForest.ofList (.leaf (s.cname (s.S.left⁻¹ (s.S.right d))) :: resty)) : CTree) (s.S.left⁻¹ (s.S.right d)) psQ).2.2⟩

/-- **The state after the host visit of the deleted `Q`** of a cleared white bigon (`OState.visitHost`). -/
def OState.visitNext (s : OState D) (d : D) (dsy : List D) (psQ : StripStack) (resty : List CTree) : OState D :=
  (s.hostFrom (s.S.left (s.S.left⁻¹ (s.S.right d)))).visitHost (s.wbVisitPlan d dsy psQ resty)

/-- **The map of the disk after the host visit**, from the map `D₅` of the disk before it. -/
def OState.visitDisk (s : OState D) (d : D) (dsy : List D) (psQ : StripStack) (resty : List CTree)
    (D₅ : List ℕ → ℂ) : List ℕ → ℂ :=
  (s.hostFrom (s.S.left (s.S.left⁻¹ (s.S.right d)))).visInner (s.wbVisitPlan d dsy psQ resty) [facePerm s.S d, d]
    ((⟨[facePerm s.S d, d], D₅⟩ : WRec D).rotate s.deco 0).R

end VisitDefs

section Visit

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {s : OState D} {d : D}

/-- **The host visit of the deleted `Q` of a white bigon**: the stack on its stem
visits the other leaves of the face `F₁` of `right d`; the root tree of the vertex of `d` gains the root strip of the
visit of `d`, entering at the first sides of the stack; the deleted `Q` is bare; the corners of the disk read the
first sides of the stack and then those of the stack of the deleted `P`, and nothing at the vertex of `φ d`; the map
of the disk is read with the two blocks of its reading exchanged; the invariant, the value, the marks, the map, the
names of the corners and the number of black faces are kept. -/
theorem WBAt.visitNext_spec (laws : KitLaws Kt letters decs) (hs : OpenInv Kt letters decs PM s) (h : WBAt s d)
    {dsx dsy : List D} {psx psQ : StripStack} {restx resty : List CTree} {D₅ : List ℕ → ℂ}
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (fr₁ : s.fringes (s.S.right d) = []) (fr₂ : s.fringes (s.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm s.S d, d], D₅⟩ : WRec D) ∈ s.whites) :
    ∃ (s' : OState D) (ys : List ℕ) (Tr Ty : CForest) (Fx F₂ : List D) (D₆ : List ℕ → ℂ),
      s' = s.visitNext d dsy psQ resty ∧ D₆ = s.visitDisk d dsy psQ resty D₅ ∧
      OpenInv Kt letters decs PM s' ∧ (∀ m₁ m₂, s.value Kt m₁ m₂ = s'.value Kt m₁ m₂) ∧ s'.base = s.base ∧
      s'.cname = s.cname ∧ s'.blacks.length = s.blacks.length ∧
      (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .strip (stackWord psQ) (stackFirst psQ) ys
        (.copy (.cons (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d))))) Tr))⟩ : VRec D) ∈ s'.verts ∧
      (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy,
        .copy (.cons (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) Ty)⟩ : VRec D) ∈ s'.verts ∧
      (s.S.right d :: Fx) ∈ s'.blacks ∧ F₂ ∈ s'.blacks ∧ s.S.right (facePerm s.S d) ∈ F₂ ∧
      s'.fringes (s.S.right d) = [] ∧ s'.fringes (s.S.left⁻¹ d) = [] ∧
      (⟨[facePerm s.S d, d], D₆⟩ : WRec D) ∈ s'.whites ∧
      s'.seg (s.S.left⁻¹ d) = (stackFirst psQ ++ stackFirst psx).map Sum.inl ∧ s'.seg (s.S.right d) = [] ∧
      ∀ l : List ℕ, l.length = (stackFirst psQ).length + (stackFirst psx).length →
        D₆ l = D₅ (l.drop (stackFirst psQ).length ++ l.take (stackFirst psQ).length) := by
  have inv := hs.inv
  obtain ⟨sx, sy, -⟩ := h.clear_reading inv hw hx hy fr₁ fr₂
  set kb := s.S.left⁻¹ (s.S.right d) with hkbdef
  set kz := s.S.left⁻¹ (s.S.left⁻¹ d) with hkzdef
  have hkb₁ : s.S.left kb = s.S.right d := left_left_inv s _
  have hdkb : d ≠ kb := by
    intro e
    have := congrArg s.C.shore e
    rw [h.shoreL, h.shore_kb] at this
    exact absurd this (by decide)
  -- the black faces `F₁` of `right d` and `F₂` of `right (φ d)`
  have hcol₁ : s.C.faceColour (s.S.right d) = true := by rw [s.C.colourAcrossEdge, h.white]; rfl
  have hcol₂ : s.C.faceColour (s.S.right (facePerm s.S d)) = true := by
    rw [s.C.colourAcrossEdge, h.white_phi]; rfl
  obtain ⟨L, hL, hdL⟩ := inv.mem_blacks_of_colour hcol₁
  obtain ⟨F₂, hF₂, heF₂⟩ := inv.mem_blacks_of_colour hcol₂
  -- the record of `φ d` without its stack
  have hpp := listSplit_spec hy
  set pre := (listSplit s.verts (⟨facePerm s.S d, s.S.right d :: kb :: dsy, .copy (CForest.ofList
    (stackOn psQ (.leaf (s.cname kb)) :: resty))⟩ : VRec D)).1 with hpre
  set post := (listSplit s.verts (⟨facePerm s.S d, s.S.right d :: kb :: dsy, .copy (CForest.ofList
    (stackOn psQ (.leaf (s.cname kb)) :: resty))⟩ : VRec D)).2 with hpost
  have hk' : s.cname kb ∉ (CForest.ofList resty).leaves := by
    have hnd := inv.leaves_nodup
    rw [hpp, List.flatMap_append, List.flatMap_cons] at hnd
    have h' := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
    simp only [CTree.leaves, CForest.ofList, CForest.leaves, leaves_stackOn, List.singleton_append] at h'
    exact (List.nodup_cons.mp h').1
  set T₀ : CTree := .copy (CForest.ofList (.leaf (s.cname kb) :: resty)) with hT₀
  have hT : T₀.substAt (s.cname kb) (stackOn psQ (.leaf (s.cname kb))) =
      .copy (CForest.ofList (stackOn psQ (.leaf (s.cname kb)) :: resty)) := by
    simp only [hT₀, CForest.ofList, CTree.substAt, CForest.substAt, CForest.substAt_of_not_mem _ _ _ hk']
    simp
  have hverts : s.verts = pre ++ ⟨facePerm s.S d, s.S.right d :: kb :: dsy,
      T₀.substAt (s.cname kb) (stackOn psQ (.leaf (s.cname kb)))⟩ :: post := by
    rw [hT]; exact hpp
  have hne' : ∃ e ∈ L, s.fringes e ≠ [] ∨ s.S.right e ≠ kb :=
    ⟨s.S.right d, hdL, .inr (by rw [s.C.pairInvolutive]; exact hdkb)⟩
  have dat := inv.visitChoice_spec hs.supply hverts (by simp) h.black_kb h.shore_kb hL (by rw [hkb₁]; exact hdL) hne'
  set L' := (s.visitChoice pre post (facePerm s.S d) (s.S.right d :: kb :: dsy) T₀ kb psQ).1 with hL'def
  set fsd := (s.visitChoice pre post (facePerm s.S d) (s.S.right d :: kb :: dsy) T₀ kb psQ).2.1 with hfsd
  set csd := (s.visitChoice pre post (facePerm s.S d) (s.S.right d :: kb :: dsy) T₀ kb psQ).2.2 with hcsd
  set s₁ := s.hostFrom (s.S.left kb) with hs₁
  set pl : VisitPlan D := ⟨pre, post, facePerm s.S d, s.S.right d :: kb :: dsy, T₀, kb, psQ, L', fsd, csd⟩ with hpl
  have inv₁ : StateInv Kt letters decs PM s₁ := inv.hostFrom _
  -- the host `L'`, the face of `right d`, listed from `right d`
  have cyc' : IsCycleList (facePerm s.S) L' := (inv₁.records.blackCycle L' dat.host).1
  have hblk' : ∀ x ∈ L', s.C.faceColour x = true := (inv₁.records.blackCycle L' dat.host).2
  have hφkb : facePerm s.S (s.S.right kb) = s.S.right d := by
    show s.S.left (s.S.right (s.S.right kb)) = _
    rw [s.C.pairInvolutive, hkb₁]
  have hmemL' : ∀ x, x ∈ L' ↔ (facePerm s.S).SameCycle (s.S.right d) x := by
    intro x
    have hr : s.S.right kb ∈ L' := List.mem_of_getLast? dat.last
    rw [cyc'.mem_iff hr x]
    have hs' : (facePerm s.S).SameCycle (s.S.right d) (s.S.right kb) :=
      Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact hφkb⟩
    exact ⟨fun h' => hs'.trans h', fun h' => hs'.symm.trans h'⟩
  obtain ⟨L'', hL''⟩ : ∃ L'', L' = s.S.right d :: L'' := by
    rcases L' with _ | ⟨x, L''⟩
    · exact absurd cyc'.ne_nil (by simp)
    · refine ⟨L'', ?_⟩
      have hl := dat.last
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl
      have hl' : (x :: L'').getLast (List.cons_ne_nil _ _) = s.S.right kb := hl
      have := cyc'.apply_getLast
      rw [hl', hφkb] at this
      rw [this]
  -- the visited corners at the bigon
  have hcs : ∀ x, (csd x).isSome = true ↔ s.S.left x ∈ L' ∧ x ≠ kb := dat.csd_some
  have hld : (facePerm s.S).SameCycle (s.S.right d) (s.S.left d) := ⟨1, by
    rw [zpow_one]; show s.S.left (s.S.right (s.S.right d)) = _; rw [s.C.pairInvolutive]⟩
  obtain ⟨⟨xs, ys⟩, hxy⟩ := Option.isSome_iff_exists.mp ((hcs d).mpr ⟨(hmemL' _).mpr hld, hdkb⟩)
  have hF : ¬ (facePerm s.S).SameCycle (s.S.right d) (s.S.right (facePerm s.S d)) := h.faces_ne
  have hkz : csd kz = none := by
    cases hc : csd kz with
    | none => rfl
    | some _ =>
        exfalso
        have h₁ := ((hcs kz).mp (by rw [hc]; rfl)).1
        rw [hmemL', hkzdef, left_left_inv, ← h.right_phi] at h₁
        exact hF h₁
  have he : csd (facePerm s.S d) = none := by
    cases hc : csd (facePerm s.S d) with
    | none => rfl
    | some _ =>
        exfalso
        have h₁ := ((hcs _).mp (by rw [hc]; rfl)).1
        rw [hmemL'] at h₁
        have h₂ : (facePerm s.S).SameCycle (s.S.right (facePerm s.S d)) (s.S.left (facePerm s.S d)) := ⟨1, by
          rw [zpow_one]; show s.S.left (s.S.right (s.S.right _)) = _; rw [s.C.pairInvolutive]⟩
        exact hF (h₁.trans h₂.symm)
  have hkbn : csd kb = none := by
    cases hc : csd kb with
    | none => rfl
    | some _ => exact absurd rfl ((hcs kb).mp (by rw [hc]; rfl)).2
  -- the first visit is that of `d`, entering at the first sides of the stack
  have hxs : xs = stackFirst psQ := by
    have hfirst := dat.first
    have hvl : s₁.visitList L' fsd csd = (HLeaf.corner (s.cname d) (s.C.shore d), (xs, ys)) ::
        (L''.flatMap (s₁.visitGroup fsd csd)) := by
      show L'.flatMap (s₁.visitGroup fsd csd) = _
      rw [hL'', List.flatMap_cons]
      have hg : s₁.visitGroup fsd csd (s.S.right d) = [(HLeaf.corner (s.cname d) (s.C.shore d), (xs, ys))] := by
        show (fringeLeaves (s.fringes (s.S.right d))).zip (fsd (s.S.right d)) ++
          ((csd (s.S.right (s.S.right d))).map fun xy =>
            (HLeaf.corner (s.cname (s.S.right (s.S.right d))) (s.C.shore (s.S.right (s.S.right d))), xy)).toList = _
        rw [fr₁, s.C.pairInvolutive, hxy]
        rfl
      rw [hg]
      rfl
    rw [hvl] at hfirst
    simpa using hfirst
  subst hxs
  -- the state after the visit
  have hm₁ : s₁.MarksOnce := hs.marks.hostFrom _
  have hr₁ : s₁.RootsFirst := hs.roots.hostFrom _
  have hold : MagicBlocks.OnWord letters (stackWord psQ) := onWord_stackWord (dat.stack_ok inv₁).1
  have hkzkb : kz ≠ kb := by
    intro e
    have := congrArg s.C.shore e
    rw [h.shore_kz, h.shore_kb] at this
    exact absurd this (by decide)
  have hekb : facePerm s.S d ≠ kb := by
    intro e
    apply h.left_left_phi_ne
    conv_lhs => rw [e]
    rw [hkbdef, left_left_inv, WBAt.right_eq s d, left_left_inv]
  -- the trees after the visit
  have hvis : ∀ x', (csd x').isSome = true → s.black x' = true := fun x' hx' =>
    hblk' _ ((hcs x').mp hx').1
  have hkeys : ∀ (t : CTree) (y₀ : D), t.leaves = [s.cname y₀] → s.black y₀ = true → csd y₀ = none →
      ∀ ds' : List D, ∀ p ∈ s₁.leafVisits (stackWord psQ) csd ds', p.1 ∉ t.leaves := by
    intro t y₀ ht hb₀ hn₀ ds' p hp
    obtain ⟨x', -, xy, hc, rfl⟩ := mem_leafVisits s₁ _ csd hp
    rw [ht, List.mem_singleton]
    intro e
    have := inv.cname_inj x' y₀ (hvis x' (by rw [hc]; rfl)) hb₀ e
    rw [this, hn₀] at hc
    exact absurd hc (by simp)
  obtain ⟨Tr, eTr⟩ := CTree.substMany_copy_cons (stackOn psx (.leaf (s.cname kz)))
    (s₁.leafVisits (stackWord psQ) csd (s.S.left⁻¹ d :: kz :: dsx)) (CForest.ofList restx)
    (hkeys _ kz (by rw [leaves_stackOn]; rfl) h.black_kz hkz _)
  obtain ⟨Ty, eTy⟩ := CTree.substMany_copy_cons (.leaf (s.cname kb))
    (s₁.leafVisits (stackWord psQ) csd (s.S.right d :: kb :: dsy)) (CForest.ofList resty)
    (hkeys _ kb rfl h.black_kb hkbn _)
  -- the black faces
  obtain ⟨Fx, hFx⟩ := rotate_turnTo (x := s.S.left kb) (L := L) (by rw [hkb₁]; exact hdL)
  have hF₁ : (s.S.right d :: Fx) ∈ (s₁.visitHost pl).blacks := by
    have hmem : (s.S.left kb :: Fx) ∈ (s₁.visitHost pl).blacks := by
      rw [← hFx]
      exact List.mem_map_of_mem (f := fun L => L.rotate (turnTo (s.S.left kb) L)) hL
    rw [hkb₁] at hmem
    exact hmem
  have hF₂' : F₂ ∈ (s₁.visitHost pl).blacks := by
    have h0 : turnTo (s.S.left kb) F₂ = 0 := by
      unfold turnTo
      refine ite_eq_right fun hm => ?_
      rw [hkb₁] at hm
      exact hF ((inv.records.blackCycle F₂ hF₂).1.sameCycle_of_mem hm heF₂)
    have hm := List.mem_map_of_mem (f := fun L => L.rotate (turnTo (s.S.left kb) L)) hF₂
    simp only [h0, List.rotate_zero] at hm
    exact hm
  -- the corners of the disk after the visit
  have sx₁ : s₁.seg (s.S.left⁻¹ d) = (stackFirst psx).map Sum.inl := sx
  have sy₁ : s₁.seg (s.S.right d) = (stackFirst psQ).map Sum.inl := sy
  have hsegA : (s₁.visitHost pl).seg (s.S.left⁻¹ d) = (stackFirst psQ ++ stackFirst psx).map Sum.inl := by
    show s₁.visX csd (s.S.left⁻¹ d) ++ s₁.visCore kb psQ (s.S.left⁻¹ d) ++ s₁.visY csd (s.S.left⁻¹ d) = _
    have h₁ : s₁.visX csd (s.S.left⁻¹ d) = (stackFirst psQ).map Sum.inl := by
      unfold OState.visX
      rw [show s₁.S.left (s.S.left⁻¹ d) = d from left_left_inv s d, hxy]
      rfl
    have h₂ : s₁.visY csd (s.S.left⁻¹ d) = [] := by
      unfold OState.visY
      rw [show s₁.S.left⁻¹ (s.S.left⁻¹ d) = kz from rfl, hkz]
      rfl
    have h₃ : s₁.visCore kb psQ (s.S.left⁻¹ d) = s₁.seg (s.S.left⁻¹ d) := by
      unfold OState.visCore OState.visX OState.visY stackVisit
      rw [show s₁.S.left (s.S.left⁻¹ d) = d from left_left_inv s d, show s₁.S.left⁻¹ (s.S.left⁻¹ d) = kz from rfl,
        ite_eq_right hdkb, ite_eq_right hkzkb]
      simp
    rw [h₁, h₂, h₃, sx₁]
    simp
  have hXB : s₁.visX csd (s.S.right d) = [] := by
    unfold OState.visX
    rw [show s₁.S.left (s.S.right d) = facePerm s.S d from rfl, he]
    rfl
  have hYB : s₁.visY csd (s.S.right d) = [] := by
    unfold OState.visY
    rw [show s₁.S.left⁻¹ (s.S.right d) = kb from rfl, hkbn]
    rfl
  have hCB : s₁.visCore kb psQ (s.S.right d) = [] := by
    unfold OState.visCore OState.visX OState.visY stackVisit
    rw [show s₁.S.left (s.S.right d) = facePerm s.S d from rfl, show s₁.S.left⁻¹ (s.S.right d) = kb from rfl,
      ite_eq_right hekb, ite_eq_left rfl, sy₁]
    simp
  have hYsB : s₁.visY (stackVisit kb psQ) (s.S.right d) = (stackFirst psQ).map Sum.inl := by
    unfold OState.visY stackVisit
    rw [show s₁.S.left⁻¹ (s.S.right d) = kb from rfl, ite_eq_left rfl]
    rfl
  have hsegB : (s₁.visitHost pl).seg (s.S.right d) = [] := by
    show s₁.visX csd (s.S.right d) ++ s₁.visCore kb psQ (s.S.right d) ++ s₁.visY csd (s.S.right d) = []
    rw [hXB, hYB, hCB]
    rfl
  -- the disk after the visit
  have hw₁ : ((⟨[facePerm s.S d, d], D₅⟩ : WRec D).rotate s.deco 0) ∈ s₁.whites :=
    List.mem_map_of_mem (f := fun w => w.rotate s.deco 0) hw
  set R₁ := ((⟨[facePerm s.S d, d], D₅⟩ : WRec D).rotate s.deco 0).R with hR₁
  have hw₁' : (⟨[facePerm s.S d, d], R₁⟩ : WRec D) ∈ s₁.whites := hw₁
  have hR₁v : ∀ l, R₁ l = D₅ l := by
    intro l
    show D₅ (l.drop (itemLegs (s.deco.tailBlock ([facePerm s.S d, d].take 0) ([facePerm s.S d, d].drop 0))).length ++
      l.take (itemLegs (s.deco.tailBlock ([facePerm s.S d, d].take 0) ([facePerm s.S d, d].drop 0))).length) = _
    have e₀ : s.deco.tailBlock ([facePerm s.S d, d].take 0) ([facePerm s.S d, d].drop 0) = [] := rfl
    rw [e₀]
    show D₅ (l.drop 0 ++ l.take 0) = D₅ l
    simp
  refine ⟨s₁.visitHost pl, ys, Tr, Ty, Fx, F₂, s₁.visInner pl [facePerm s.S d, d] R₁, rfl, rfl,
    ⟨StateInv.visitHost inv₁ dat, VisitData.marks_once inv₁ dat hm₁, OState.visitHost_rootsFirst pl hr₁, hs.supply⟩,
    fun m₁ m₂ => ?_, rfl, rfl, ?_, ?_, ?_, hF₁, hF₂', ?_, ?_, ?_, ?_, hsegA, hsegB, ?_⟩
  · rw [← OState.value_hostFrom (st := s) (x := s.S.left kb) (Kt := Kt) m₁ m₂]
    exact OState.value_visitHost inv₁ dat laws.mate laws.hadamard laws.q_ne (laws.magic false) (laws.magic true)
      (laws.cube _ hold) m₁ m₂
  · show (s.blacks.map fun L => L.rotate (turnTo (s.S.left kb) L)).length = _
    rw [List.length_map]
  · have hxb : (⟨d, s.S.left⁻¹ d :: kz :: dsx, .copy (CForest.ofList
        (stackOn psx (.leaf (s.cname kz)) :: restx))⟩ : VRec D) ∈ pl.bare := by
      have hx' := hx
      rw [hpp] at hx'
      exact mem_split_of_mem (mem_of_mem_split hx' fun e => h.phi_ne (congrArg VRec.root e).symm)
    have hm := List.mem_map_of_mem (f := fun v => (⟨v.root, v.ds, s₁.visTree (stackWord psQ) csd v⟩ : VRec D)) hxb
    have et : s₁.visTree (stackWord psQ) csd ⟨d, s.S.left⁻¹ d :: kz :: dsx, .copy (CForest.ofList
        (stackOn psx (.leaf (s.cname kz)) :: restx))⟩ = .strip (stackWord psQ) (stackFirst psQ) ys
          (.copy (.cons (stackOn psx (.leaf (s.cname kz))) Tr)) := by
      show rootVisit (stackWord psQ) (csd d) ((CTree.copy (.cons (stackOn psx (.leaf (s.cname kz)))
        (CForest.ofList restx))).substMany (s₁.leafVisits (stackWord psQ) csd (s.S.left⁻¹ d :: kz :: dsx))) = _
      rw [hxy, eTr]
      rfl
    simp only [et] at hm
    exact hm
  · have hyb : (⟨facePerm s.S d, s.S.right d :: kb :: dsy, T₀⟩ : VRec D) ∈ pl.bare :=
      List.mem_append_right _ List.mem_cons_self
    have hm := List.mem_map_of_mem (f := fun v => (⟨v.root, v.ds, s₁.visTree (stackWord psQ) csd v⟩ : VRec D)) hyb
    have et : s₁.visTree (stackWord psQ) csd ⟨facePerm s.S d, s.S.right d :: kb :: dsy, T₀⟩ =
        .copy (.cons (.leaf (s.cname kb)) Ty) := by
      show rootVisit (stackWord psQ) (csd (facePerm s.S d)) ((CTree.copy (.cons (.leaf (s.cname kb))
        (CForest.ofList resty))).substMany (s₁.leafVisits (stackWord psQ) csd (s.S.right d :: kb :: dsy))) = _
      rw [he, eTy]
      rfl
    simp only [et] at hm
    exact hm
  · exact heF₂
  · show replayFringes _ (s.fringes (s.S.right d)) _ = []
    rw [fr₁]
    rfl
  · show replayFringes _ (s.fringes (s.S.left⁻¹ d)) _ = []
    rw [fr₂]
    rfl
  · exact List.mem_map_of_mem (f := fun w => (⟨w.ds, s₁.visInner pl w.ds w.R⟩ : WRec D)) hw₁'
  · intro l hl
    -- no cups in the disk
    have hjd : s₁.junction fsd csd (s.S.right d) = [(stackFirst psQ, [], [])] := by
      unfold OState.junction
      rw [show s₁.S.left⁻¹ (s.S.right d) = kb from rfl, hkbn, show s₁.S.right (s.S.right d) = d from
        s.C.pairInvolutive d, hxy, show s₁.fringes (s.S.right d) = [] from fr₁]
      rfl
    have hcd : s₁.visCupsAt L' fsd csd d = [] := by
      unfold OState.visCupsAt
      rw [ite_eq_left (show s₁.S.right d ∈ L' by rw [hL'']; exact List.mem_cons_self)]
      rw [show s₁.S.right d = s.S.right d from rfl, hjd]
      rfl
    have hce : s₁.visCupsAt L' fsd csd (facePerm s.S d) = [] := by
      unfold OState.visCupsAt
      refine ite_eq_right fun hm => ?_
      rw [hmemL'] at hm
      exact hF hm
    have hcups : s₁.visFaceCups L' fsd csd [facePerm s.S d, d] = [] := by
      show chainCups (fun w _ => s₁.visCupsAt L' fsd csd w) d [facePerm s.S d, d] = []
      simp only [chainCups, hcd, hce, List.append_nil]
    -- the reading of the disk after the visit
    have hread : itemLegs ((s₁.visit₁ pl).deco.reading [facePerm s.S d, d]) = stackFirst psQ ++ stackFirst psx := by
      rw [Deco.reading_pair]
      have e₁ : (s₁.visit₁ pl).deco.right (facePerm s.S d) = s.S.left⁻¹ d := h.right_phi
      have e₂ : (s₁.visit₁ pl).deco.right d = s.S.right d := rfl
      have f₁ : (s₁.visit₁ pl).deco.fringeLegs (s.S.right d) = [] := by
        show (replayFringes _ (s.fringes (s.S.right d)) _).flatMap _ = []
        rw [fr₁]
        rfl
      have f₂ : (s₁.visit₁ pl).deco.fringeLegs (s.S.left⁻¹ d) = [] := by
        show (replayFringes _ (s.fringes (s.S.left⁻¹ d)) _).flatMap _ = []
        rw [fr₂]
        rfl
      have g₁ : (s₁.visit₁ pl).deco.seg (s.S.left⁻¹ d) = (stackFirst psQ ++ stackFirst psx).map Sum.inl := hsegA
      have g₂ : (s₁.visit₁ pl).deco.seg (s.S.right d) = [] := hsegB
      rw [e₁, e₂, f₁, f₂, g₁, g₂]
      simp only [List.map_nil, List.nil_append, List.append_nil]
      exact itemLegs_map_inl _
    have hK : (itemLegs (s₁.visCore kb psQ (s.S.right d) ++ s₁.visY (stackVisit kb psQ) (s.S.right d))).length =
        (stackFirst psQ).length := by
      rw [hCB, hYsB, List.nil_append, itemLegs_map_inl]
    have hm0 : (itemLegs (s₁.visCore kb psQ (s.S.right d) ++ s₁.visY csd (s.S.right d))).length = 0 := by
      rw [hCB, hYB]
      rfl
    show insertCupsAt (s₁.visFaceCups L' fsd csd [facePerm s.S d, d]) _
      (fun l' => R₁ (l'.drop (itemLegs (s₁.visCore kb psQ (s.S.right d) ++
          s₁.visY (stackVisit kb psQ) (s.S.right d))).length ++
        l'.take (itemLegs (s₁.visCore kb psQ (s.S.right d) ++ s₁.visY (stackVisit kb psQ) (s.S.right d))).length))
      (l.drop ((itemLegs ((s₁.visit₁ pl).deco.reading [facePerm s.S d, d])).length -
          (itemLegs (s₁.visCore kb psQ (s.S.right d) ++ s₁.visY csd (s.S.right d))).length) ++
        l.take ((itemLegs ((s₁.visit₁ pl).deco.reading [facePerm s.S d, d])).length -
          (itemLegs (s₁.visCore kb psQ (s.S.right d) ++ s₁.visY csd (s.S.right d))).length)) = _
    rw [hcups, hK, hm0, hread, Nat.sub_zero, List.length_append, ← hl, List.drop_length, List.take_length,
      List.nil_append]
    exact hR₁v _

/-- **The host visit of the deleted `Q` of a white bigon**: the stack on its stem
visits the other leaves of the face `F₁` of `right d`; the root tree of the vertex of `d` gains the root strip of the
visit of `d`, entering at the first sides of the stack; the deleted `Q` is bare; the corners of the disk read the
first sides of the stack and then those of the stack of the deleted `P`, and nothing at the vertex of `φ d`; the map
of the disk is read with the two blocks of its reading exchanged; the invariant, the value, the marks, the map, the
names of the corners and the number of black faces are kept. -/
theorem WBAt.visitTerm (laws : KitLaws Kt letters decs) (hs : OpenInv Kt letters decs PM s) (h : WBAt s d)
    {dsx dsy : List D} {psx psQ : StripStack} {restx resty : List CTree} {D₅ : List ℕ → ℂ}
    (hx : (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
      (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ s.verts)
    (hy : (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy, .copy (CForest.ofList
      (stackOn psQ (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) :: resty))⟩ : VRec D) ∈ s.verts)
    (fr₁ : s.fringes (s.S.right d) = []) (fr₂ : s.fringes (s.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm s.S d, d], D₅⟩ : WRec D) ∈ s.whites) :
    ∃ (s' : OState D) (ys : List ℕ) (Tr Ty : CForest) (Fx F₂ : List D) (D₆ : List ℕ → ℂ),
      OpenInv Kt letters decs PM s' ∧ (∀ m₁ m₂, s.value Kt m₁ m₂ = s'.value Kt m₁ m₂) ∧ s'.base = s.base ∧
      s'.cname = s.cname ∧ s'.blacks.length = s.blacks.length ∧
      (⟨d, s.S.left⁻¹ d :: s.S.left⁻¹ (s.S.left⁻¹ d) :: dsx, .strip (stackWord psQ) (stackFirst psQ) ys
        (.copy (.cons (stackOn psx (.leaf (s.cname (s.S.left⁻¹ (s.S.left⁻¹ d))))) Tr))⟩ : VRec D) ∈ s'.verts ∧
      (⟨facePerm s.S d, s.S.right d :: s.S.left⁻¹ (s.S.right d) :: dsy,
        .copy (.cons (.leaf (s.cname (s.S.left⁻¹ (s.S.right d)))) Ty)⟩ : VRec D) ∈ s'.verts ∧
      (s.S.right d :: Fx) ∈ s'.blacks ∧ F₂ ∈ s'.blacks ∧ s.S.right (facePerm s.S d) ∈ F₂ ∧
      s'.fringes (s.S.right d) = [] ∧ s'.fringes (s.S.left⁻¹ d) = [] ∧
      (⟨[facePerm s.S d, d], D₆⟩ : WRec D) ∈ s'.whites ∧
      s'.seg (s.S.left⁻¹ d) = (stackFirst psQ ++ stackFirst psx).map Sum.inl ∧ s'.seg (s.S.right d) = [] ∧
      ∀ l : List ℕ, l.length = (stackFirst psQ).length + (stackFirst psx).length →
        D₆ l = D₅ (l.drop (stackFirst psQ).length ++ l.take (stackFirst psQ).length) :=
  let ⟨s', ys, Tr, Ty, Fx, F₂, D₆, _, _, h'⟩ := h.visitNext_spec laws hs hx hy fr₁ fr₂ hw
  ⟨s', ys, Tr, Ty, Fx, F₂, D₆, h'⟩

end Visit

end SymPlGH.Decision.Even.Open
