module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDenotes
public import SymPlGH.Paper.Section14RecordCleanLeglessDenotes
public import SymPlGH.Paper.Section14RecordMoveCleanLegless
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsValue

/-!
# The unshaded bigon on records: a host visit with the empty stack (Theorem 14.10, `The diagram`)

When the word of the stack carried across `F₁` is empty, every side of the visit is empty: the visit puts strips through the empty
word with no legs, which cleaning removes, and joins nothing. A record describing the state before such a visit, with
the same naming, describes the state after it (`DenotesE.of_emptyVisit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Trees -/

mutual
theorem CTree.clean_substAt_of_clean {k : ℕ} {S : CTree} (hS : S.clean = .leaf k) :
    ∀ T : CTree, (T.substAt k S).clean = T.clean
  | .copy cs => by
    simp only [CTree.substAt, CTree.clean]
    rw [CForest.clean_substAt_of_clean hS cs]
  | .strip W a b c => by
    simp only [CTree.substAt, CTree.clean]
    rw [CTree.clean_substAt_of_clean hS c]
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substAt]
    split
    · rename_i h; subst h; rw [hS]; rfl
    · rfl
theorem CForest.clean_substAt_of_clean {k : ℕ} {S : CTree} (hS : S.clean = .leaf k) :
    ∀ cs : CForest, (cs.substAt k S).clean = cs.clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substAt, CForest.clean]
    rw [CTree.clean_substAt_of_clean hS t, CForest.clean_substAt_of_clean hS rest]
end

theorem CTree.clean_substMany_of_clean : ∀ (σ : List (ℕ × CTree)), (∀ p ∈ σ, p.2.clean = .leaf p.1) →
    ∀ T : CTree, (T.substMany σ).clean = T.clean
  | [], _, _ => rfl
  | p :: σ, h, T => by
    show ((T.substAt p.1 p.2).substMany σ).clean = _
    rw [CTree.clean_substMany_of_clean σ (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      CTree.clean_substAt_of_clean (h p List.mem_cons_self)]

theorem dualWord_nil' : WordNode.dualWord ([] : Word) = [] :=
  List.length_eq_zero_iff.mp (by rw [length_dualWord']; rfl)

/-! ## Lists of empty sides -/

theorem replayFringes_empty : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    (∀ xy ∈ xys, xy = ([], [])) →
    List.Forall₂ (fun f g : Bool × CTree => g.1 = f.1 ∧ g.2.clean = f.2.clean ∧ g.2.legs = f.2.legs) fs
      (replayFringes [] fs xys)
  | [], _, _ => .nil
  | f :: fs, [], _ => List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩
  | f :: fs, xy :: xys, h => by
    have hxy := h xy List.mem_cons_self
    subst hxy
    refine .cons ⟨rfl, CTree.clean_strip_nil _, by simp [CTree.legs]⟩
      (replayFringes_empty fs xys fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem visitLegs_empty : ∀ l : List (List ℕ × List ℕ), (∀ v ∈ l, v = ([], [])) → visitLegs l = []
  | [], _ => rfl
  | [_], _ => rfl
  | v :: v' :: vs, h => by
    have h₁ := h v List.mem_cons_self
    have h₂ := h v' (List.mem_cons_of_mem _ List.mem_cons_self)
    subst h₁ h₂
    simp only [visitLegs, List.append_nil, List.nil_append]
    exact visitLegs_empty (([], []) :: vs) fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem visitGapCups_empty {D : Type} : ∀ l : List (D × (List ℕ × List ℕ)), (∀ x ∈ l, x.2 = ([], [])) →
    ∀ c ∈ visitGapCups l, c.2 = ([], [])
  | [], _, _, hc => by simp [visitGapCups] at hc
  | [_], _, _, hc => by simp [visitGapCups] at hc
  | a :: b :: l, h, c, hc => by
    simp only [visitGapCups, List.mem_cons] at hc
    rcases hc with rfl | hc
    · have ha := h a List.mem_cons_self
      have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
      simp [ha, hb]
    · exact visitGapCups_empty (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx)) c hc

theorem joinsVal_empty (cs : List (List ℕ × List ℕ)) (h : ∀ c ∈ cs, c = ([], [])) (ℓ : ℕ → ℕ) :
    joinsVal cs ℓ = 1 := by
  unfold joinsVal
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rw [h c hc]
  simp [joinVal]

/-- **A stack with the empty word and no legs cleans away**: on a leaf it cleans to the leaf. -/
theorem stackOn_leaf_clean_nil (k : ℕ) : ∀ ps : StripStack, SymPlGH.Decision.Even.Open.stackWord ps = [] →
    stackFirst ps = [] → stackSecond ps = [] →
      (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k)).clean = .leaf k
  | [], _, _, _ => rfl
  | (W, a, b) :: ps, hW, hA, hB => by
    rw [SymPlGH.Decision.Even.Open.stackWord_cons, List.append_eq_nil_iff] at hW
    rw [stackFirst_cons, List.append_eq_nil_iff] at hA
    rw [stackSecond_cons, List.append_eq_nil_iff] at hB
    obtain ⟨hW₁, hW₂⟩ := hW
    obtain ⟨hA₁, hA₂⟩ := hA
    obtain ⟨hB₁, hB₂⟩ := hB
    simp only at hW₂ hA₁ hB₂
    subst hW₂ hA₁ hB₂
    show (CTree.strip [] [] [] (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k))).clean = _
    rw [CTree.clean_strip_nil]
    exact stackOn_leaf_clean_nil k ps hW₁ hA₂ hB₁

/-! ## The visit -/

variable {D : Type} [Fintype D] [DecidableEq D]

section Empty

variable {dim : ℕ → ℕ} {t t' : OState D} {pl : VisitPlan D} (vf : VisitFacts dim t t' pl)
  (hps : SymPlGH.Decision.Even.Open.stackWord pl.ps = [])
include vf hps

theorem emptyVisit_csd {x : D} {xy : List ℕ × List ℕ} (h : pl.csd x = some xy) : xy = ([], []) := by
  obtain ⟨h₁, h₂⟩ := csd_len vf h
  rw [hps] at h₁ h₂
  exact Prod.ext (List.length_eq_zero_iff.mp h₁) (List.length_eq_zero_iff.mp h₂)

theorem emptyVisit_fsd (e : D) : ∀ xy ∈ pl.fsd e, xy = ([], []) := by
  intro xy hxy
  by_cases he : e ∈ pl.L
  · obtain ⟨h₁, h₂⟩ := fsd_len' vf he hxy
    rw [hps] at h₁ h₂
    exact Prod.ext (List.length_eq_zero_iff.mp h₁) (List.length_eq_zero_iff.mp h₂)
  · rw [vf.fsd_off e he] at hxy; exact absurd hxy List.not_mem_nil

theorem emptyVisit_tagged : ∀ x ∈ hostTagged t.S pl.L pl.fsd pl.csd, x.2 = ([], []) := by
  intro x hx
  unfold hostTagged at hx
  obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_append.mp hy with hy | hy
  · exact emptyVisit_fsd vf hps e y hy
  · exact emptyVisit_csd vf hps (Option.mem_toList.mp hy)

/-- **The sides of the stack are empty**, from the lengths of the outer sides of the visit. -/
theorem emptyVisit_ends : stackFirst pl.ps = [] ∧ stackSecond pl.ps = [] := by
  have hf : firstSide (hostTagged t.S pl.L pl.fsd pl.csd) = [] := by
    unfold firstSide
    cases hh : (hostTagged t.S pl.L pl.fsd pl.csd).head? with
    | none => rfl
    | some x =>
      have := emptyVisit_tagged vf hps x (List.mem_of_head? hh)
      simp [this]
  have hl : lastSide (hostTagged t.S pl.L pl.fsd pl.csd) = [] := by
    unfold lastSide
    cases hh : (hostTagged t.S pl.L pl.fsd pl.csd).getLast? with
    | none => rfl
    | some x =>
      have := emptyVisit_tagged vf hps x (List.mem_of_getLast? hh)
      simp [this]
  obtain ⟨-, -, h₁, h₂⟩ := vf.ends
  rw [hf] at h₁
  rw [hl] at h₂
  exact ⟨List.length_eq_zero_iff.mp h₁.symm, List.length_eq_zero_iff.mp h₂.symm⟩

theorem emptyVisit_ren (n : ℕ) : visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd) n = n := by
  obtain ⟨hA, hB⟩ := emptyVisit_ends vf hps
  unfold visitRen renameLegs
  rw [hA, hB]
  simp

theorem emptyVisit_joins (Lw : List D) (ℓ : ℕ → ℕ) :
    joinsVal (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd) Lw) ℓ = 1 := by
  refine joinsVal_empty _ (fun c hc => ?_) ℓ
  unfold faceGapCups at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact visitGapCups_empty _ (emptyVisit_tagged vf hps) c' (List.mem_filter.mp hc').1

theorem emptyVisit_legs : t'.legs.Perm t.legs := by
  have h := vf.legs
  have hv : visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd)) = [] := by
    refine visitLegs_empty _ fun v hv => ?_
    obtain ⟨h', hh, rfl⟩ := List.mem_map.mp hv
    obtain ⟨s₁, s₂⟩ := vf.sides h' hh
    rw [hps] at s₁ s₂
    simp only [dualWord_nil', List.map_eq_nil_iff] at s₁ s₂
    rw [s₁, s₂]
    rfl
  rw [hv, List.append_nil] at h
  have hm : t.legs.map (visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd)) = t.legs := by
    conv_rhs => rw [← List.map_id t.legs]
    exact List.map_congr_left fun n _ => emptyVisit_ren vf hps n
  rw [hm] at h
  exact h

theorem emptyVisit_fringes (e : D) :
    List.Forall₂ (fun f g : Bool × CTree => g.1 = f.1 ∧ g.2.clean = f.2.clean ∧ g.2.legs = f.2.legs) (t.fringes e)
      (t'.fringes e) := by
  rw [vf.fringes e, hps]
  exact replayFringes_empty _ _ (emptyVisit_fsd vf hps e)

theorem emptyVisit_fringeLegs (e : D) : t'.deco.fringeLegs e = t.deco.fringeLegs e := by
  have key : ∀ (A B : List (Bool × CTree)),
      List.Forall₂ (fun f g : Bool × CTree => g.1 = f.1 ∧ g.2.clean = f.2.clean ∧ g.2.legs = f.2.legs) A B →
      B.flatMap (fun f => f.2.legs) = A.flatMap (fun f => f.2.legs) := by
    intro A B h
    induction h with
    | nil => rfl
    | cons hfg _ ih => simp only [List.flatMap_cons, hfg.2.2, ih]
  exact key _ _ (emptyVisit_fringes vf hps e)

theorem emptyVisit_seg (u : D) (hu : t.black u = false) : t'.seg u = t.seg u := by
  rw [vf.seg u hu]
  have hX : ∀ (csd : D → Option (List ℕ × List ℕ)), (∀ x xy, csd x = some xy → xy = ([], [])) →
      t.visX csd u = [] ∧ t.visY csd u = [] := by
    intro csd hc
    unfold OState.visX OState.visY
    constructor
    · cases h : csd (t.S.left u) with
      | none => rfl
      | some xy => rw [hc _ _ h]; rfl
    · cases h : csd (t.S.left⁻¹ u) with
      | none => rfl
      | some xy => rw [hc _ _ h]; rfl
  have hsv : ∀ x xy, stackVisit pl.q pl.ps x = some xy → xy = ([], []) := by
    intro x xy h
    unfold stackVisit at h
    split at h
    · obtain ⟨hA, hB⟩ := emptyVisit_ends vf hps
      rw [hA, hB] at h; cases h; rfl
    · cases h
  obtain ⟨h₁, h₂⟩ := hX pl.csd fun x xy h => emptyVisit_csd vf hps h
  obtain ⟨h₃, h₄⟩ := hX (stackVisit pl.q pl.ps) hsv
  unfold OState.visSeg OState.visCore
  rw [h₁, h₂, h₃, h₄]
  simp

theorem emptyVisit_tree (v : VRec D) :
    (t.visTree (SymPlGH.Decision.Even.Open.stackWord pl.ps) pl.csd v).clean = v.tree.clean := by
  unfold OState.visTree
  have hσ : ∀ p ∈ t.leafVisits (SymPlGH.Decision.Even.Open.stackWord pl.ps) pl.csd v.ds, p.2.clean = .leaf p.1 := by
    intro p hp
    unfold OState.leafVisits at hp
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hp
    cases hc : pl.csd x with
    | none => rw [hc] at hx; cases hx
    | some xy =>
      rw [hc] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      rw [emptyVisit_csd vf hps hc, hps]
      show (visitStrip ([] : Word) [] [] (t.cname x)).clean = _
      simp only [visitStrip, dualWord_nil', CTree.clean_strip_nil]
      rfl
  cases hc : pl.csd v.root with
  | none =>
    simp only [rootVisit]
    exact CTree.clean_substMany_of_clean _ hσ _
  | some xy =>
    rw [emptyVisit_csd vf hps hc, hps]
    show (CTree.strip ([] : Word) [] [] _).clean = _
    rw [CTree.clean_strip_nil]
    rw [hps] at hσ
    exact CTree.clean_substMany_of_clean _ hσ _

/-- **The vertex trees after a visit with the empty stack**, up to cleaning and order. -/
theorem emptyVisit_verts : ∃ W : List (VRec D), W.Perm t'.verts ∧
    List.Forall₂ (fun v w : VRec D => w.root = v.root ∧ w.ds = v.ds ∧ w.tree.clean = v.tree.clean) t.verts W := by
  refine ⟨(pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map fun v =>
    (⟨v.root, v.ds, t.visTree (SymPlGH.Decision.Even.Open.stackWord pl.ps) pl.csd v⟩ : VRec D), vf.verts.symm, ?_⟩
  rw [vf.verts_old]
  simp only [List.map_append, List.map_cons]
  refine List.rel_append ?_ (.cons ?_ ?_)
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun v _ => ⟨rfl, rfl, emptyVisit_tree vf hps v⟩
  · refine ⟨rfl, rfl, ?_⟩
    rw [emptyVisit_tree vf hps]
    simp only
    obtain ⟨hA, hB⟩ := emptyVisit_ends vf hps
    exact (CTree.clean_substAt_of_clean (stackOn_leaf_clean_nil _ pl.ps hps hA hB) pl.T₀).symm
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun v _ => ⟨rfl, rfl, emptyVisit_tree vf hps v⟩

end Empty

/-! ## The description -/

omit [Fintype D] [DecidableEq D] in
theorem Deco.reading_congr_mem (dc dc' : Deco D) (L : List D)
    (h : ∀ w ∈ L, ∀ w' ∈ L, dc'.entry w w' = dc.entry w w') : dc'.reading L = dc.reading L := by
  have key : ∀ (p : D), p ∈ L → ∀ ws : List D, (∀ w ∈ ws, w ∈ L) → dc'.chain p ws = dc.chain p ws := by
    intro p hp ws
    induction ws generalizing p with
    | nil => intro _; rfl
    | cons w ws ih =>
      intro hws
      have hw := hws w List.mem_cons_self
      show dc'.chain w ws ++ dc'.entry w p = dc.chain w ws ++ dc.entry w p
      rw [ih w hw fun x hx => hws x (List.mem_cons_of_mem _ hx), h w hw p hp]
  unfold Deco.reading
  cases hg : L.getLast? with
  | none => rfl
  | some g => exact key g (List.mem_of_getLast? hg) L fun x hx => hx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A record describing the state before a host visit with the empty stack describes the state after it**, with
the same naming and enumeration. -/
theorem DenotesE.of_emptyVisit {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count} {t t' : OState D}
    {pl : VisitPlan D} (vf : VisitFacts Kt.dim t t' pl) (hps : SymPlGH.Decision.Even.Open.stackWord pl.ps = [])
    (hu : UInv Kt letters decs PM t)
    (h : DenotesE Kt K r nm e t) : DenotesE Kt K r nm e t' := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := h
  have hS : t'.S = t.S := OState.S_of_base vf.base
  have hsh : ∀ y, t'.C.shore y = t.C.shore y := fun y => by rw [OState.shore_of_base vf.base]
  have hcol : ∀ y, t'.C.faceColour y = t.C.faceColour y := fun y => by rw [OState.faceColour_of_base vf.base]
  have hb : ∀ y, t'.black y = t.black y := fun y => by rw [OState.black_of_base vf.base]
  -- entries and readings of the faces
  have hent : ∀ L ∈ t.whites.map (·.ds) ++ facePieces t.pieces, ∀ w ∈ L, ∀ w' ∈ L,
      t'.deco.entry w w' = t.deco.entry w w' := by
    intro L hL w _ w' hw'
    have hr : t'.deco.right = t.deco.right := by show (⇑t'.S.right : D → D) = ⇑t.S.right; rw [hS]
    have hwh : t.black (t.S.right w') = false := by
      have hc := (face_cycle hu hL).apply_mem hw'
      exact uinv_face_white hu hL _ hc
    simp only [Deco.entry, hr, emptyVisit_fringeLegs vf hps]
    show _ ++ t'.seg (t.S.right w') = _ ++ t.seg (t.S.right w')
    rw [emptyVisit_seg vf hps _ hwh]
  have hrd : ∀ L ∈ t.whites.map (·.ds) ++ facePieces t.pieces, t'.deco.reading L = t.deco.reading L :=
    fun L hL => Deco.reading_congr_mem _ _ L (hent L hL)
  have hL₀ : ds₀ ∈ t.whites.map (·.ds) ++ facePieces t.pieces := by rw [hp]; simp [facePieces]
  have hp' : t'.pieces = [.face ds₀] := by rw [vf.pieces, hp]
  have hro₀ : t'.frame.outerReading = t.frame.outerReading := by
    rw [OState.outerReading_face hp', OState.outerReading_face hp, hrd ds₀ hL₀]
  -- the vertex trees
  obtain ⟨W, hWp, hWf⟩ := emptyVisit_verts vf hps
  obtain ⟨vs', hvp', hvf'⟩ := perm_forall₂_left hvp hWf
  have hcomb := forall₂_combine hvf' hvf
  refine ⟨hdim, ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, ⟨vs', hvp'.trans hWp, ?_⟩,
    fun y => ?_, ⟨outer, inner, hfaces, ⟨ds₀, hp', ?_⟩, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [hS]; exact hL y
  · rw [hS]; exact hR y
  · rw [hsh]; exact hSh y
  · rw [hcol]; exact hC y
  · rw [vf.cname]; exact hN y (by rw [← hb]; exact hy)
  · refine hcomb.imp fun v' w ⟨v, hvv, hvw⟩ => ⟨by rw [hvv.1]; exact hvw.1, ?_⟩
    rw [hvv.1, hsh]
    exact hvw.2.of_clean hvv.2.2
  · have hc := forall₂_combine (emptyVisit_fringes vf hps y) (hfr y)
    exact hc.imp fun f g ⟨f₀, hff, hfg⟩ => ⟨by rw [hff.1]; exact hfg.1, by
      rw [hff.1]; exact hfg.2.of_clean hff.2.1⟩
  · -- the outer face
    show FaceMatch K r nm e t'.deco.entry t'.ltr outer ds₀ t'.outerMap t'.frame.outerReading
    rw [vf.ltr, hro₀]
    have hfo' : FaceMatch K r nm e t'.deco.entry t.ltr outer ds₀ t.outerMap t.frame.outerReading :=
      FaceMatch.of_entry hfo fun w hw w' hw' => (hent ds₀ hL₀ w hw w' hw').symm
    refine FaceMatch.of_agree hdim hfo' fun l hl => ?_
    have hnd : (itemLegs t.frame.outerReading).Nodup := by
      rw [OState.outerReading_face hp]; unfold afterMark; rw [itemLegs_rotate]
      exact List.nodup_rotate.mpr (uinv_reading_legs_nodup hu hL₀)
    have hlen : l.length = (itemLegs t.frame.outerReading).length := by
      rw [← List.Forall₂.length_eq hl, List.length_map]
    have hm := map_assign id _ l hnd hlen
    have hv : Valid Kt.dim ((itemLegs t'.frame.outerReading).map fun n => t.ltr n)
        ((itemLegs t'.frame.outerReading).map (assign id (itemLegs t.frame.outerReading) l)) := by
      rw [hro₀, hm]; exact hl
    have := vf.outer _ hv
    rw [hro₀, hm] at this
    have hj : joinsVal ((facePieces t.pieces).flatMap (faceGapCups t.S (hostTagged t.S pl.L pl.fsd pl.csd)))
        (assign id (itemLegs t.frame.outerReading) l) = 1 := by
      refine joinsVal_empty _ (fun c hc => ?_) _
      obtain ⟨Lw, -, hc⟩ := List.mem_flatMap.mp hc
      unfold faceGapCups at hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact visitGapCups_empty _ (emptyVisit_tagged vf hps) c' (List.mem_filter.mp hc').1
    rw [this, hj, mul_one]
    have hm' : (itemLegs t.frame.outerReading).map
        (assign id (itemLegs t.frame.outerReading) l ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd)) = l := by
      rw [List.map_congr_left (g := assign id (itemLegs t.frame.outerReading) l)
        fun n _ => by simp only [Function.comp_apply, emptyVisit_ren vf hps n]]
      exact hm
    rw [hm']
  · -- the white faces
    obtain ⟨ws', hws', hrel⟩ := vf.whites
    obtain ⟨m, hm, hmp⟩ := List.perm_comp_forall₂ hwp hrel
    refine ⟨m, hmp.trans hws', ?_⟩
    rw [vf.ltr]
    rw [List.forall₂_iff_get] at hwf hm ⊢
    refine ⟨by rw [hwf.1, hm.1], fun k h₁ h₂ => ?_⟩
    have hkw : k < ws.length := by rw [← hwf.1]; exact h₁
    have hold := hwf.2 k h₁ hkw
    obtain ⟨hds, hR'⟩ := hm.2 k hkw h₂
    simp only [List.get_eq_getElem] at hold hds hR' ⊢
    show FaceMatch K r nm e t'.deco.entry t.ltr inner[k] m[k].ds m[k].R (t'.deco.reading m[k].ds)
    have hw₀ : ws[k] ∈ t.whites := hwp.subset (List.getElem_mem hkw)
    have hLw : ws[k].ds ∈ t.whites.map (·.ds) ++ facePieces t.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem hw₀)
    rw [← hds, hrd _ hLw]
    have hold' : FaceMatch K r nm e t'.deco.entry t.ltr inner[k] ws[k].ds ws[k].R (t.deco.reading ws[k].ds) :=
      FaceMatch.of_entry hold fun w hw w' hw' => (hent _ hLw w hw w' hw').symm
    refine FaceMatch.of_agree hdim hold' fun l hl => ?_
    have hnd := uinv_reading_legs_nodup hu hLw
    have hlen : l.length = (itemLegs (t.deco.reading ws[k].ds)).length := by
      rw [← List.Forall₂.length_eq hl, List.length_map]
    have hma := map_assign id _ l hnd hlen
    have hv : Valid Kt.dim ((itemLegs (t'.deco.reading ws[k].ds)).map fun n => t.ltr n)
        ((itemLegs (t'.deco.reading ws[k].ds)).map (assign id (itemLegs (t.deco.reading ws[k].ds)) l)) := by
      rw [hrd _ hLw, hma]; exact hl
    have := hR' _ hv
    rw [hrd _ hLw, hma] at this
    rw [this, emptyVisit_joins vf hps, mul_one]
    have hm' : (itemLegs (t.deco.reading ws[k].ds)).map
        (assign id (itemLegs (t.deco.reading ws[k].ds)) l ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd)) = l := by
      rw [List.map_congr_left (g := assign id (itemLegs (t.deco.reading ws[k].ds)) l)
        fun n _ => by simp only [Function.comp_apply, emptyVisit_ren vf hps n]]
      exact hma
    rw [hm']
  · rw [vf.ltr]; exact hlet
  · rw [vf.ltr]; exact hro
  · exact (emptyVisit_legs vf hps).trans hlegs
  · have hroots : (t'.verts.map fun v => t'.cname v.root).Perm (t.verts.map fun v => t.cname v.root) := by
      rw [vf.cname]
      have h₁ := (hWp.map fun v => t.cname v.root).symm
      refine h₁.trans ?_
      rw [map_root_of_forall₂ hWf]
    exact vf.corners.trans (hcor.trans (List.Perm.append_left _ hroots.symm))

end SymPlGH.Paper.Section14Record
