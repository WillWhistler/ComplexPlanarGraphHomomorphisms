module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubCorner

/-!
# The marks dropped at the vertex, read in the outer face (proof of Theorem 14.10, `Clearing`)

The normal form of the tree with its marks dropped (`HubClear.HubDropAt`: the cups `cu₁ ++ M' ++ cu₂`, the legs `Ax`
renamed to `Bx`); the outer face reads the sides of the chains over the marks (`HubClear.ghost_outer`) and the legs
of the cups `M` around them (`HubClear.cupM_outer`); the ghosts over the marks cap with the cups of the chains
(`HubClear.gM_cupInd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem ghostFirst_stackOn_nil (s : StripStack) (m : ℕ) :
    (Decision.Even.Open.stackOn s (.copy .nil)).ghostFirst = (Decision.Even.Open.stackOn s (.leaf m)).ghostFirst := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [Decision.Even.Open.stackOn, CTree.ghostFirst, ih]

theorem ghostSecond_stackOn_nil (s : StripStack) (m : ℕ) :
    (Decision.Even.Open.stackOn s (.copy .nil)).ghostSecond = (Decision.Even.Open.stackOn s (.leaf m)).ghostSecond := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [Decision.Even.Open.stackOn, CTree.ghostSecond, ih]

theorem cupInd_stackOn_nil (s : StripStack) (m : ℕ) (ℓ : ℕ → ℕ) :
    (Decision.Even.Open.stackOn s (.copy .nil)).cupInd ℓ = (Decision.Even.Open.stackOn s (.leaf m)).cupInd ℓ := by
  unfold CTree.cupInd
  rw [ghostFirst_stackOn_nil, ghostSecond_stackOn_nil]

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)

/-- **The marks dropped at the vertex**: the normal form of the tree with its marks dropped, its legs `Ax` renamed to
`Bx`, has the cups `cu₁ ++ M' ++ cu₂` where the old cups are `cu₁ ++ M ++ cu₂`. -/
structure HubDropAt (_P : HubClear Kt letters decs PM X x ds T blk gs rest)
    (cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)) (Ax Bx Bn : List ℕ) : Prop where
  ax : ∀ n ∈ Ax, n ∈ T.legs
  len : Ax.length = Bx.length
  axnd : Ax.Nodup
  push : Pushes [] (T.dropMarks.mapLegs (renameLegs Ax Bx)) ((gs ++ rest).filter fun c => !c.isMarkChain)
    (cu₁ ++ M' ++ cu₂)
  cups : (T.pushNF blk [] []).2 = cu₁ ++ M ++ cu₂
  val : DropV X.ltr (fun n => Kt.dim (X.ltr n).1) (gs ++ rest) M M' Ax Bx Bn
  ghostT : ∀ n ∈ ghostLegs (gs ++ rest), n ∈ T.legs → n ∈ Ax
  ghostIn : ∀ n ∈ ghostLegs (gs ++ rest), n ∈ T.legs ++ cupLegs (T.pushNF blk [] []).2
  bM : ∀ n ∈ Bx ++ Bn, n ∈ cupLegs M
  mM : ∀ n ∈ cupLegs M', n ∈ cupLegs M
  gM : ∀ y ∈ M, (∃ n ∈ y.2.1 ++ y.2.2, n ∈ ghostLegs (gs ++ rest)) ∨ (y.2.1 = [] ∧ y.2.2 = [])
  nM : ∀ n ∈ cupLegs M, n ∉ ghostLegs (gs ++ rest) → n ∈ Bx ++ Bn ∨ n ∈ cupLegs M'
  bn : ∀ n ∈ Bn, n ∈ cupLegs M'

include P

theorem exists_hubDrop : ∃ (cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)) (Ax Bx Bn : List ℕ),
    HubDropAt P cu₁ M M' cu₂ Ax Bx Bn := by
  obtain ⟨cu₁, M, M', cu₂, Ax, Bx, Bn, hAx, hlx, hAxnd, hP, hcu, hV, hgx, hgl, hBc, hM', hMg, hMn, hBn⟩ := DropRes.top P.dropRes
  exact ⟨cu₁, M, M', cu₂, Ax, Bx, Bn, ⟨fun n hn => by rw [← CTree.legs_dropMarks]; exact hAx n hn, hlx, hAxnd, hP, hcu, hV,
    fun n hn hT => hgx n hn (by rw [CTree.legs_dropMarks]; exact hT),
    fun n hn => by rw [← CTree.legs_dropMarks]; exact hgl n hn, hBc, hM', hMg, hMn, hBn⟩⟩

theorem gM_cupInd (ℓ : ℕ → ℕ) : (P.gM.map fun g => g.cupInd ℓ).prod = ghostProd (gs ++ rest) ℓ := by
  have hgs : gs.filter CTree.isMarkChain = [] := List.filter_eq_nil_iff.mpr fun g hg => by simp [P.gs_nonmark g hg]
  unfold ghostProd
  rw [List.filter_append, hgs, List.nil_append, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  have hc' := List.mem_filter.mp hc
  obtain ⟨s, m, rfl, hm⟩ := P.chains_mark c (List.mem_append_right _ hc'.1) hc'.2
  simp only [Function.comp, stackOn_stripMarks_cv, CTree.stripMarks_leaf_mark hm, cupInd_stackOn_nil s m ℓ]

/-- **The outer face reads the corner of every chain over a mark.** -/
theorem markChain_outer {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) {g : CTree} (hg : g ∈ gs ++ rest)
    (hm : g.isMarkChain = true) :
    ∃ y ∈ ds, X.black y = false ∧ (∀ it ∈ g.items, it ∈ P.ci y) ∧ ∃ w' ∈ ds₀, X.S.right w' = y := by
  obtain ⟨y, hy, hyw, hyi⟩ := P.markChain_corner hg hm
  obtain ⟨s, m, rfl, hm'⟩ := P.chains_mark g hg hm
  have hmi : Sum.inr m ∈ (Decision.Even.Open.stackOn s (.leaf m)).items := by
    rw [items_stackOn]; simp [CTree.items]
  exact ⟨y, hy, hyw, hyi, P.corner_outer hp hy hyw hm' (hyi _ hmi)⟩

theorem seg_Y {y : Dt} (hw : X.black y = false) : (X.bigonRootNext x ds T blk).seg y = P.ci y := by
  rw [bigonRootNext_eq]
  show (if X.black y then X.seg y else _) = _
  rw [hw]; rfl

/-- **The outer face reads the sides of the chains over the marks.** -/
theorem ghost_outer {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) :
    ∀ n ∈ ghostLegs (gs ++ rest), ∃ y ∈ ds, X.black y = false ∧ n ∈ itemLegs (P.ci y) ∧
      (∃ w' ∈ ds₀, X.S.right w' = y) := by
  intro n hn
  obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hn
  obtain ⟨hg₁, hg₂⟩ := List.mem_filter.mp hg
  obtain ⟨y, hy, hyw, hyi, w', hw', hwy⟩ := P.markChain_outer hp hg₁ hg₂
  have hni : Sum.inl n ∈ g.items := by
    rw [CTree.legs_eq_items] at hng
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hng
    cases it with
    | inl k => simp at he; rw [← he]; exact hit
    | inr k => simp at he
  exact ⟨y, hy, hyw, mem_itemLegs.mpr (hyi _ hni), w', hw', hwy⟩

/-- **The outer face reads the white corners of the vertex across its darts.** -/
theorem corner_reading {ds₀ : List Dt} {y : Dt} (hyw : X.black y = false) (hw : ∃ w' ∈ ds₀, X.S.right w' = y) :
    ∀ n ∈ itemLegs (P.ci y), n ∈ itemLegs ((X.bigonRootNext x ds T blk).deco.reading ds₀) := by
  obtain ⟨w', hw', hwy⟩ := hw
  intro n hn
  refine mem_itemLegs.mpr (Deco.seg_sub_reading (dc := (X.bigonRootNext x ds T blk).deco) hw' _ ?_)
  show Sum.inl n ∈ (X.bigonRootNext x ds T blk).seg (X.S.right w')
  rw [hwy, P.seg_Y hyw]
  exact mem_itemLegs.mp hn

/-- **The cups around the marks lie in the corner of a mark**, which the outer face reads. -/
theorem cupM_corner {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) {cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)}
    {Ax Bx Bn : List ℕ} (hH : HubDropAt P cu₁ M M' cu₂ Ax Bx Bn) :
    ∀ y ∈ M, ∀ n ∈ y.2.1 ++ y.2.2, ∃ z ∈ ds, X.black z = false ∧ (∃ w' ∈ ds₀, X.S.right w' = z) ∧
      ∀ n ∈ y.2.1 ++ y.2.2, n ∈ itemLegs (P.ci z) := by
  intro y hy n hn
  rcases hH.gM y hy with ⟨n₀, hn₀, hg⟩ | ⟨h₁, h₂⟩
  · obtain ⟨z, hz, hzw, hnz, hw⟩ := P.ghost_outer hp n₀ hg
    have hpc : ((y.2.1, y.2.2) : List ℕ × List ℕ) ∈ cupPairs (T.pushNF blk [] []).2 := by
      rw [hH.cups]
      exact List.mem_map.mpr ⟨y, by simp [hy], rfl⟩
    rw [P.data.2.2.1.cupsEq] at hpc
    obtain ⟨L, hL, hpL⟩ := List.mem_flatten.mp hpc
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hL
    have hin : ∀ n ∈ y.2.1 ++ y.2.2, n ∈ itemLegs (P.ci z') := fun n hn =>
      ((P.data.2.2.1.corners_in z' hz').mem_itemLegs n).mpr
        (.inr (List.mem_flatMap.mpr ⟨_, hpL, hn⟩))
    have e : z' = z := flatten_unique P.ci ds P.ds_nodup _ (P.contour_inl n₀) z' hz' z hz
      (mem_itemLegs.mp (hin n₀ hn₀)) (mem_itemLegs.mp hnz)
    subst e
    exact ⟨z', hz', hzw, hw, hin⟩
  · rw [h₁, h₂] at hn
    exact absurd hn List.not_mem_nil

end HubClear

end SymPlGH.Paper.Section14Record
