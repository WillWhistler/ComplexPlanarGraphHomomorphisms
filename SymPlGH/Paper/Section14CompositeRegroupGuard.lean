module

public import SymPlGH.Paper.Section14CompositeTreeCutsTree
public import SymPlGH.Paper.Section14CompositeNodesValid
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# A regrouping keeps the disc of a detached tree (Section 14.10, Lemma 14.43, 'A cup in a front')

A composite of a node with a juxtaposition of identities keeps the disc of the node when a cup can be placed in it
at every gap of the target items of the identities (`partsAt_mcomp_keep`). The gaps to be kept open contain the gaps
of the targets of both nodes of every composite, and their shifts by differences (`itemGaps_sub_gapPlan`,
`shift_mem_gapPlan`). When the target items of the identities spell the string of the dual items of a detached tree,
each of their gaps is a requested letter boundary of the front of its disc (`gapsOK_of_word`), so the regrouping of a
box keeps the disc of its detached tree, for the map and for the box applied to the base vector
(`partsAt_regroup_detached`, `partsAt_regroup_box`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word}

/-! ## The gaps to be kept open -/

theorem mem_itemGaps {r : Record} {j : ℕ} {S T : List Item} (h : r.exprLegs K j = some (S, T)) {n : ℕ}
    (hn : n ≤ T.length) : (discLetters Cat r.program (T.take n)).length ∈ Record.itemGaps Cat K r j := by
  unfold Record.itemGaps
  rw [h]
  exact List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩

theorem itemGaps_sub_gapBase {r : Record} {e a b : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) :
    (∀ x ∈ Record.itemGaps Cat K r a, x ∈ Record.gapBase Cat K r) ∧
      (∀ x ∈ Record.itemGaps Cat K r b, x ∈ Record.gapBase Cat K r) := by
  have hm : ∀ x, x ∈ Record.itemGaps Cat K r a ++ Record.itemGaps Cat K r b → x ∈ Record.gapBase Cat K r := by
    intro x hx
    unfold Record.gapBase
    refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he, ?_⟩
    rw [List.getElem?_eq_getElem he, hn]
    exact hx
  exact ⟨fun x hx => hm x (List.mem_append_left _ hx), fun x hx => hm x (List.mem_append_right _ hx)⟩

theorem gapBase_sub_gapPlan {r : Record} {x : ℕ} (hx : x ∈ Record.gapBase Cat K r) : x ∈ Record.gapPlan Cat K r :=
  List.mem_append_left _ hx

/-- **A gap moved by the difference of two gaps is kept open.** -/
theorem shift_mem_gapPlan {r : Record} {a b c : ℕ} (ha : a ∈ Record.gapBase Cat K r) (hb : b ∈ Record.gapBase Cat K r)
    (hc : c ∈ Record.gapBase Cat K r) : a + (b - c) ∈ Record.gapPlan Cat K r :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩)

/-- **The gaps of the targets of both nodes of a composite are kept open.** -/
theorem itemGaps_sub_gapPlan {r : Record} {e a b : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) :
    (∀ x ∈ Record.itemGaps Cat K r a, x ∈ Record.gapPlan Cat K r) ∧
      (∀ x ∈ Record.itemGaps Cat K r b, x ∈ Record.gapPlan Cat K r) :=
  ⟨fun x hx => gapBase_sub_gapPlan ((itemGaps_sub_gapBase he hn).1 x hx),
    fun x hx => gapBase_sub_gapPlan ((itemGaps_sub_gapBase he hn).2 x hx)⟩

/-! ## Gaps at letter boundaries -/

/-- **Every gap of a list of items spelling a word is a requested letter boundary**, when the gaps are requested. -/
theorem gapsOK_of_word {ws : WordProgram} (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {Δ : Disc Letter (Piece P)} {W : Word} {G : List ℕ}
    (hΔ : ∀ g ∈ G, ∀ k, g = (Cat.flatW (W.take k)).length → Disc.Placeable (plusKinds Cat ws) Δ g)
    {T : List Item} (hT : itemsWord ws T = W) (hTin : ∀ it ∈ T, it.InProgram ws)
    (hG : ∀ n, n ≤ T.length → (discLetters Cat ws (T.take n)).length ∈ G) : GapsOK Cat ws Δ T := by
  intro c₁ c₂ hc
  have h1 : T.take c₁.length = c₁ := by rw [hc, List.take_left]
  have hin : ∀ it ∈ c₁, it.InProgram ws := fun it hit => hTin it (by rw [hc]; exact List.mem_append_left _ hit)
  have hg := hG c₁.length (by rw [hc, List.length_append]; omega)
  rw [h1] at hg
  refine hΔ _ hg (itemsWord ws c₁).length ?_
  have hW : W = itemsWord ws c₁ ++ itemsWord ws c₂ := by rw [← hT, hc]; simp [itemsWord]
  rw [discLetters, pws_ports h hwl _ hin, hW, List.take_left]

/-! ## A regrouping keeps a disc -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A composite with a juxtaposition of identities keeps the disc of the first node** when a cup can be placed in
it at every gap of the target items of the identities. -/
theorem partsAt_mcomp_keep {r : Record} {e a b : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b)
    (hae : a < e) (hbe : b < e) {Δ : Disc Letter (Piece P)} (ha : (Record.partsAt Cat leg K r a).disc = some Δ)
    {t : Term Letter (Piece P)} (hb : (Record.partsAt Cat leg K r b).port = some t) (ht : t.atoms = 0)
    {S T : List Item} (hl : r.exprLegs K b = some (S, T)) (hg : GapsOK Cat r.program Δ T) :
    Record.partsAt Cat leg K r e = discParts Δ := by
  rw [partsAt_eq Cat leg K r e he, hn]
  simp only [nodeParts, if_pos hae, if_pos hbe, regroupParts, ha, hb, hl, Option.map_some]
  rw [if_pos ⟨ht, hg⟩]

/-- **The items of a composite**: the target of the first node spells the source of the second. -/
theorem exprLegs_mcomp_word {r : Record} {e a b : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b)
    (hae : a < e) (hbe : b < e) {Sa Ta Sb Tb : List Item} (ha : r.exprLegs K a = some (Sa, Ta))
    (hb : r.exprLegs K b = some (Sb, Tb)) (hs : (r.exprLegs K e).isSome) :
    itemsWord r.program Ta = itemsWord r.program Sb := by
  rw [exprLegs_eq K r e he, hn] at hs
  simp only [ENode.legs, if_pos hae, if_pos hbe, ha, hb, Option.bind_some] at hs
  by_contra hne
  rw [if_neg hne] at hs
  exact absurd hs (by simp)

/-- **A regrouping keeps a disc that admits a cup at every requested letter boundary of the target of the first
node**: the target items of the identities spell their source, which the target of the first node spells. -/
theorem partsAt_regroup_of_placeAt {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r) {e a b : ℕ}
    (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) (hae : a < e) (hbe : b < e)
    {Δ : Disc Letter (Piece P)} (ha : (Record.partsAt Cat leg K r a).disc = some Δ)
    {t : Term Letter (Piece P)} (hb : (Record.partsAt Cat leg K r b).port = some t) (ht : t.atoms = 0)
    {Sa Ta Sb Tb : List Item} (hla : r.exprLegs K a = some (Sa, Ta)) (hlb : r.exprLegs K b = some (Sb, Tb))
    (hs : (r.exprLegs K e).isSome) (hid : itemsWord r.program Tb = itemsWord r.program Sb)
    (hTin : ∀ it ∈ Tb, it.InProgram r.program)
    (hΔ : ∀ g ∈ Record.gapPlan Cat K r, ∀ k, g = (Cat.flatW ((itemsWord r.program Ta).take k)).length →
      Disc.Placeable (plusKinds Cat r.program) Δ g) :
    Record.partsAt Cat leg K r e = discParts Δ := by
  refine partsAt_mcomp_keep leg he hn hae hbe ha hb ht hlb ?_
  refine gapsOK_of_word H.pieces H.laws.dims.wl hΔ ?_ hTin fun n hn' =>
    (itemGaps_sub_gapPlan he hn).2 _ (mem_itemGaps hlb hn')
  rw [hid, exprLegs_mcomp_word he hn hae hbe hla hlb hs]

/-- The readout leaves of the detached trees of the expressions are split. -/
def Record.DetachedShapes (r : Record) : Prop :=
  ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → ∀ o ∈ t.readoutLeaves, ReadoutShape r.program o.2.2.2 o.2.2.1

/-- **The disc of a detached tree of the expressions admits a cup at every requested letter boundary of its
target.** -/
theorem detachedAt_placeAt {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hsh : Record.DetachedShapes r) {d : ℕ} (hd : d < r.exprs.length) {t : RTree} {w : ℕ}
    (hn : r.exprs[d] = .detached t w) {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K r d).disc = some Δ)
    {S T : List Item} (hl : r.exprLegs K d = some (S, T)) :
    ∀ g ∈ Record.gapPlan Cat K r, ∀ k, g = (Cat.flatW ((itemsWord r.program T).take k)).length →
      Disc.Placeable (plusKinds Cat r.program) Δ g := by
  have hL := exprLegs_eq K r d hd
  rw [hl, hn] at hL
  rcases hlt : t.items with _ | l
  · simp [ENode.legs, hlt] at hL
  simp only [ENode.legs, hlt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hL
  obtain ⟨-, rfl⟩ := hL
  have hc : ∀ a ∈ Cat.pws r.program (Cat.ports r.program (dualItems l)), ¬ (plusKinds Cat r.program).colour a :=
    fun a ha => hnc d S _ hl a (by rw [discLetters_append]; exact List.mem_append_right _ ha)
  have hmem := List.getElem_mem hd
  rw [hn] at hmem
  have hNB : t.NodesBelow r.program.length := H.below _ hmem
  have hsp := H.spells _ hmem t w rfl
  have hrs := hsh _ hmem t w rfl
  rw [partsAt_eq Cat leg K r d hd, hn] at hΔ
  have hw := (H.laws.detached r.program t w).1
  simp only [nodeParts, hw] at hΔ
  split at hΔ
  · next Δ' hΔ' =>
    simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    exact detached_placeAt leg H.laws.dims.wl H.pieces H.legs H.back (kindsVal_pieceVal Cat r.program)
      (pieceVal_ok Cat r.program H.pieces) H.laws.pass hΔ' hNB hsp hrs hlt hc
  · simp at hΔ

/-- **A fixed scalar times a node has the parts of the node.** -/
theorem partsAt_scalar {r : Record} {e a c : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .scalar c a)
    (hae : a < e) : Record.partsAt Cat leg K r e = Record.partsAt Cat leg K r a := by
  rw [partsAt_eq Cat leg K r e he, hn]
  simp only [nodeParts, if_pos hae]

/-- **A map applied to a node**: the local tensor in the port of the node, then the discs and legs of the map. -/
theorem partsAt_apply {r : Record} {e mm a : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .apply mm a)
    (hae : a < e) (hme : mm < e) {l : Term Letter (Piece P)} (hl : (Record.partsAt Cat leg K r a).port = some l)
    (hpos : 0 < l.atoms) {b : Body Letter (Piece P)} (hb : (Record.partsAt Cat leg K r mm).body = some b) :
    (Record.partsAt Cat leg K r e).disc = some (.local (l.src (plusKinds Cat r.program)) (some l) b) := by
  rw [partsAt_eq Cat leg K r e he, hn]
  simp only [nodeParts, if_pos hae, if_pos hme, compParts, hl, hb, if_pos hpos, discParts]

/-- **A cup placed in a disc can be placed in a construction (C1) with that disc alone.** -/
theorem placeable_local_single {ws : WordProgram} (p : Word) (lam : Option (Term Letter (Piece P)))
    {Δ : Disc Letter (Piece P)} {g : ℕ} (hg : g ≤ (Disc.front (plusKinds Cat ws) Δ).length)
    (h : Disc.Placeable (plusKinds Cat ws) Δ g) :
    Disc.Placeable (plusKinds Cat ws) (.local p lam (.disc Δ .nil)) g :=
  Or.inr (Or.inr (Or.inl ⟨hg, h⟩))

/-- **The front of the disc of a node of a well-typed record is the string of its target items.** -/
theorem front_len_partsAt {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    {d : ℕ} (hd : d < r.exprs.length) {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K r d).disc = some Δ)
    {S T : List Item} (hl : r.exprLegs K d = some (S, T)) :
    (Disc.front (plusKinds Cat r.program) Δ).length = (Cat.flatW (itemsWord r.program T)).length := by
  obtain ⟨-, -, hf, -⟩ := (parts_ok H hnc d hd S T hl).1 Δ hΔ
  obtain ⟨S', T', hl', -, -, hin⟩ := H.typed d hd
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
  rw [hf, discLetters, pws_ports H.pieces H.laws.dims.wl _ (fun it h => hin it (List.mem_append_right _ h))]

/-- **The regrouping of the map of a box keeps the disc of its detached tree** (Section 14.10, 'A cup in a front'):
the map is a fixed scalar times `φ_ψ`, composed with a juxtaposition of identities whose target items spell their
source. -/
theorem partsAt_regroup_detached {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hsh : Record.DetachedShapes r) {d a e b c : ℕ} {t : RTree} {w : ℕ}
    (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) (hae : a < e) (hbe : b < e) (hda : d < a)
    (hna : r.exprs[a]'(by omega) = .scalar c d) (hnd : r.exprs[d]'(by omega) = .detached t w)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K r d).disc = some Δ)
    {tt : Term Letter (Piece P)} (hb : (Record.partsAt Cat leg K r b).port = some tt) (ht : tt.atoms = 0)
    {S T Sb Tb : List Item} (hld : r.exprLegs K d = some (S, T)) (hlb : r.exprLegs K b = some (Sb, Tb))
    (hs : (r.exprLegs K e).isSome) (hid : itemsWord r.program Tb = itemsWord r.program Sb)
    (hTin : ∀ it ∈ Tb, it.InProgram r.program) :
    Record.partsAt Cat leg K r e = discParts Δ := by
  have hla : r.exprLegs K a = some (S, T) := by
    rw [exprLegs_eq K r a (by omega), hna]
    simp only [ENode.legs, if_pos hda, hld]
  have hpa : (Record.partsAt Cat leg K r a).disc = some Δ := by
    rw [partsAt_scalar leg (by omega) hna hda, hΔ]
  exact partsAt_regroup_of_placeAt leg H he hn hae hbe hpa hb ht hla hlb hs hid hTin
    (detachedAt_placeAt leg H hnc hsh (by omega) hnd hΔ hld)

/-- **The regrouping of a box keeps its disc** (Section 14.10, 'A cup in a front'): the box is the map, a fixed
scalar times `φ_ψ`, applied to a node with a local tensor in its port (the base vector), composed with a
juxtaposition of identities whose target items spell their source. -/
theorem partsAt_regroup_box {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hsh : Record.DetachedShapes r) {d mm z a e b c : ℕ} {t : RTree} {w : ℕ}
    (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) (hae : a < e) (hbe : b < e) (hma : mm < a)
    (hza : z < a) (hdm : d < mm) (hnap : r.exprs[a]'(by omega) = .apply mm z)
    (hna : r.exprs[mm]'(by omega) = .scalar c d) (hnd : r.exprs[d]'(by omega) = .detached t w)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K r d).disc = some Δ)
    {l : Term Letter (Piece P)} (hz : (Record.partsAt Cat leg K r z).port = some l) (hpos : 0 < l.atoms)
    {tt : Term Letter (Piece P)} (hb : (Record.partsAt Cat leg K r b).port = some tt) (ht : tt.atoms = 0)
    {S T Sa Ta Sb Tb : List Item} (hld : r.exprLegs K d = some (S, T)) (hla : r.exprLegs K a = some (Sa, Ta))
    (hlb : r.exprLegs K b = some (Sb, Tb))
    (hs : (r.exprLegs K e).isSome) (hid : itemsWord r.program Tb = itemsWord r.program Sb)
    (hTin : ∀ it ∈ Tb, it.InProgram r.program) :
    Record.partsAt Cat leg K r e =
      discParts (.local (l.src (plusKinds Cat r.program)) (some l) (.disc Δ .nil)) := by
  have hlm : r.exprLegs K mm = some (S, T) := by
    rw [exprLegs_eq K r mm (by omega), hna]
    simp only [ENode.legs, if_pos hdm, hld]
  have hTa : Ta = T := by
    have hL := exprLegs_eq K r a (by omega)
    rw [hla, hnap] at hL
    simp only [ENode.legs, if_pos hza, if_pos hma, hlm] at hL
    revert hL
    rcases r.exprLegs K z with _ | x
    · simp
    · simp only [Option.bind_some]
      split_ifs
      · intro hL; exact (Prod.mk.inj (Option.some.inj hL)).2
      · simp
  subst hTa
  have hbm : (Record.partsAt Cat leg K r mm).body = some (.disc Δ .nil) := by
    rw [partsAt_scalar leg (by omega) hna hdm, partsAt_eq Cat leg K r d (by omega), hnd]
    rw [partsAt_eq Cat leg K r d (by omega), hnd] at hΔ
    simp only [nodeParts] at hΔ ⊢
    revert hΔ
    split
    · split
      · intro hΔ; simp only [discParts, Option.some.injEq] at hΔ ⊢; rw [hΔ]
      · simp
    · simp
  have hpa := partsAt_apply leg (by omega) hnap hza hma hz hpos hbm
  have hfl := front_len_partsAt leg H hnc (by omega) hΔ hld
  refine partsAt_regroup_of_placeAt leg H he hn hae hbe hpa hb ht hla hlb hs hid hTin ?_
  intro g hg k hk
  refine placeable_local_single _ _ ?_ (detachedAt_placeAt leg H hnc hsh (by omega) hnd hΔ hld g hg k hk)
  rw [hfl, hk]; exact flatW_take_len_le _ _

end SymPlGH.Paper.Section14Composite
