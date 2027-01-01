/-
Adapted from `undec-formal/Undec/Network/Pictures.lean`,
commit `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: namespaces `Undec.Core.Holant.Source` to `SymPlGH.Source`, `Undec.Network` and `Undec.SingleConstraint` to `SymPlGH.Source.Rows`; module-system wrappers removed; imports resolved to SymPlGH modules; only the portion before `namespace Undec.Code` is kept (the conversion to the other project's code type is omitted); the import of `Undec.Network.Rotation` is dropped.
Use in the proof of record: Lemma 17.26:
contraction of a spanning tree per component and the noncrossing cap order.
-/

module

public import SymPlGH.Source.Map.MapMoves
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord
public import SymPlGH.Source.Permutation.PermutationMarkedWordErasure

/-! Oriented vertex readings of group-labelled plane maps. -/

@[expose] public section

namespace SymPlGH.Source.Rows

open SymPlGH.Source

variable {G : Type*} [Group G]

/-- The factors of the ordered product have exactly the conjugacy classes of
the given readings, with their multiplicities. -/
def ConjugateProduct (readings : List G) (value : G) : Prop :=
  ∃ factors : List G,
    (factors.map ConjClasses.mk).Perm (readings.map ConjClasses.mk) ∧ factors.prod = value

namespace ConjugateProduct

/-- A conjugate product is invariant under permuting the readings. -/
theorem of_perm {readings other : List G} {value : G}
    (h : ConjugateProduct readings value) (hp : readings.Perm other) :
    ConjugateProduct other value := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  exact ⟨factors, hclasses.trans (hp.map _), hprod⟩

private theorem conjugate_list_prod (g : G) (factors : List G) :
    (factors.map (fun x => g * x * g⁻¹)).prod = g * factors.prod * g⁻¹ := by
  induction factors with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.prod_cons, ih, conj_mul]

/-- Conjugate products are closed under conjugation of the value. -/
theorem of_isConj {readings : List G} {first second : G}
    (h : ConjugateProduct readings first) (hc : IsConj first second) :
    ConjugateProduct readings second := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  refine ⟨factors.map (fun x => g * x * g⁻¹), ?_, ?_⟩
  · have heq : (factors.map fun x => g * x * g⁻¹).map ConjClasses.mk =
        factors.map ConjClasses.mk := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩).symm
    exact heq.symm ▸ hclasses
  · rw [conjugate_list_prod, hprod, hg]

/-- If the readings of a list of vertices have conjugate product `value`, then some reordering of
    the vertices has readings conjugate to factors whose product is `value`. -/
theorem ordered {ι : Type*} (reading : ι → G) (vertices : List ι) {value : G}
    (h : ConjugateProduct (vertices.map reading) value) :
    ∃ order : List ι, order.Perm vertices ∧
      ∃ factors : List G, List.Forall₂ (fun i g => IsConj (reading i) g) order factors ∧
        factors.prod = value := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  rw [List.map_map] at hclasses
  have hlift : ∀ (vertices : List ι) (factors : List G),
      (factors.map ConjClasses.mk).Perm (vertices.map (ConjClasses.mk ∘ reading)) →
      ∃ order : List ι, order.Perm vertices ∧
        List.Forall₂ (fun i g => IsConj (reading i) g) order factors := by
    intro vertices factors hp
    induction factors generalizing vertices with
    | nil =>
        have : vertices = [] := by simpa using hp.symm.length_eq
        subst vertices
        exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
    | cons a rest ih =>
        have ha : ConjClasses.mk a ∈ (a :: rest).map ConjClasses.mk := by simp
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
        obtain ⟨before, after, rfl⟩ := List.append_of_mem hv
        have hp' : (v :: (before ++ after)).Perm (before ++ v :: after) :=
          List.perm_cons_append_cons _ (List.Perm.refl _)
        have htail := hp.trans (hp'.symm.map (ConjClasses.mk ∘ reading))
        rw [List.map_cons, List.map_cons, heq, List.perm_cons] at htail
        obtain ⟨order, horder, hterms⟩ := ih (before ++ after) htail
        exact ⟨v :: order, (horder.cons v).trans hp',
          List.Forall₂.cons (ConjClasses.mk_eq_mk_iff_isConj.mp heq) hterms⟩
  obtain ⟨order, horder, hterms⟩ := hlift vertices factors hclasses
  exact ⟨order, horder, factors, hterms, hprod⟩

private theorem split_head {head : G} {tail factors : List G}
    (hp : (factors.map ConjClasses.mk).Perm ((head :: tail).map ConjClasses.mk)) :
    ∃ (factor : G) (pre post : List G), factors = pre ++ factor :: post ∧
      ConjClasses.mk factor = ConjClasses.mk head ∧
      ((pre ++ post).map ConjClasses.mk).Perm (tail.map ConjClasses.mk) := by
  have hm : ConjClasses.mk head ∈ (head :: tail).map ConjClasses.mk := by simp
  obtain ⟨factor, hmem, hclass⟩ := List.mem_map.mp (hp.mem_iff.mpr hm)
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  have hmove : (factor :: (pre ++ post)).Perm (pre ++ factor :: post) := List.perm_middle.symm
  have hrest := (hmove.map ConjClasses.mk).trans hp
  rw [List.map_cons, List.map_cons, hclass, List.perm_cons] at hrest
  exact ⟨factor, pre, post, rfl, hclass, hrest⟩

/-- If the outer reading followed by the inner readings has conjugate product one, then the inner
    readings have conjugate product the inverse of the outer reading. -/
theorem boundary {outer : G} {inner : List G}
    (h : ConjugateProduct (outer :: inner) 1) : ConjugateProduct inner outer⁻¹ := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  obtain ⟨factor, pre, post, rfl, hclass, hrest⟩ := split_head hclasses
  have hcyc : factor * (post.prod * pre.prod) = 1 := by
    simp only [List.prod_append, List.prod_cons] at hprod
    have h := congrArg (fun g => pre.prod⁻¹ * g * pre.prod) hprod
    simpa only [← mul_assoc, inv_mul_cancel_left, mul_one, one_mul, inv_mul_cancel] using h
  have hp : (post ++ pre).prod = factor⁻¹ := by
    rw [List.prod_append]
    exact eq_inv_of_mul_eq_one_right hcyc
  refine of_isConj ⟨post ++ pre, ?_, hp⟩ ?_
  · exact (List.perm_append_comm.map ConjClasses.mk).trans hrest
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
  exact isConj_iff.mpr ⟨g, by rw [← conj_inv, hg]⟩

end ConjugateProduct

variable {α : Type*} [DecidableEq α]

/-- Each nonempty row lists one vertex's darts in cyclic order. Empty rows
carry the readings of isolated vertices, whose contributions are identities. -/
structure VertexRows (rotate : α → α) (rows : List (List α)) : Prop where
  nodup : rows.flatten.Nodup
  covers : ∀ dart, dart ∈ rows.flatten
  follows : ∀ row ∈ rows, ∀ dart ∈ row, row.formPerm dart = rotate dart

namespace VertexRows

/-- Vertex rows are invariant under permuting the rows. -/
theorem perm {rotate : α → α} {rows other : List (List α)}
    (hr : VertexRows rotate rows) (hp : rows.Perm other) : VertexRows rotate other where
  nodup := hp.flatten.nodup_iff.mp hr.nodup
  covers x := hp.flatten.mem_iff.mp (hr.covers x)
  follows row hrow := hr.follows row (hp.mem_iff.mpr hrow)

/-- Choosing a different first dart in the first row preserves its rotation. -/
theorem rotate_head {rotate : α → α} {row : List α} {rest : List (List α)}
    (hr : VertexRows rotate (row :: rest)) {other : List α} (hc : row ~r other) :
    VertexRows rotate (other :: rest) where
  nodup := ((hc.perm.append_right rest.flatten).nodup_iff).mp hr.nodup
  covers x := (hc.perm.append_right rest.flatten).mem_iff.mp (hr.covers x)
  follows row' hrow' x hx := by
    rcases List.mem_cons.mp hrow' with rfl | hrest
    · rw [← List.formPerm_eq_of_isRotated ((List.nodup_append.mp hr.nodup).1) hc]
      exact hr.follows row (by simp) x (hc.perm.mem_iff.mpr hx)
    · exact hr.follows row' (by simp [hrest]) x hx

private theorem perm_extract {rotate : α → α} {rows : List (List α)}
    (hr : VertexRows rotate rows) (dart : α) :
    ∃ row rest, dart ∈ row ∧ rows.Perm (row :: rest) := by
  obtain ⟨row, hrow, hd⟩ := List.mem_flatten.mp (hr.covers dart)
  exact ⟨row, rows.erase row, hd, List.perm_cons_erase hrow⟩

omit [DecidableEq α] in
/-- A row can start at any one of its darts. -/
theorem rotate_to_first {l : List α} {dart : α} (hd : dart ∈ l) :
    ∃ tail, l ~r (dart :: tail) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
  exact ⟨post ++ pre, List.isRotated_append (l := pre) (l' := dart :: post)⟩

omit [DecidableEq α] in
private theorem exists_map_eq {β : Type*} (f : β → α) (l : List α)
    (hrange : ∀ a ∈ l, a ∈ Set.range f) : ∃ raw : List β, raw.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a rest ih =>
      obtain ⟨b, rfl⟩ := hrange a (by simp)
      obtain ⟨raw, hraw⟩ := ih fun x hx => hrange x (by simp [hx])
      exact ⟨b :: raw, by simp [hraw]⟩

private theorem lift {β : Type*} [DecidableEq β]
    (e : β ↪ α) {rows : List (List α)} {rotate : β → β}
    (hcover : ∀ x, x ∈ rows.flatten ↔ x ∈ Set.range e) (hnodup : rows.flatten.Nodup)
    (hfollows : ∀ row ∈ rows, ∀ x : β, e x ∈ row → row.formPerm (e x) = e (rotate x)) :
    ∃ raw, raw.map (List.map e) = rows ∧ VertexRows rotate raw := by
  obtain ⟨raw, hraw⟩ := exists_map_eq (List.map e) rows (fun row hrow =>
    exists_map_eq e row fun x hx => (hcover x).mp (List.mem_flatten.mpr ⟨row, hrow, hx⟩))
  have hflat : raw.flatten.map e = rows.flatten := by rw [List.map_flatten, hraw]
  refine ⟨raw, hraw, (List.nodup_map_iff e.injective).mp (hflat ▸ hnodup), ?_, ?_⟩
  · intro x
    have hx : e x ∈ raw.flatten.map e := by rw [hflat]; exact (hcover _).mpr ⟨x, rfl⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
    exact (e.injective heq) ▸ hy
  · intro row hrow x hx
    apply e.injective
    have hrow' : row.map e ∈ rows := hraw ▸ List.mem_map.mpr ⟨row, hrow, rfl⟩
    have hn := (List.nodup_flatten.mp hnodup).1 _ hrow'
    rw [← Permutation.formPerm_map_apply_of_mem row e hn x hx]
    exact hfollows _ hrow' x (List.mem_map.mpr ⟨x, hx, rfl⟩)

omit [DecidableEq α] in
private theorem survives {a b : α} {l : List α} (hn : (a :: b :: l).Nodup)
    (hc : ∀ x, x ∈ a :: b :: l) : ∀ x, x ∈ l ↔ x ≠ a ∧ x ≠ b := by
  intro x
  have ha := (List.nodup_cons.mp hn).1
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  refine ⟨fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩
  · rintro rfl
    exact ha (List.mem_cons_of_mem _ hx)
  · rintro rfl
    exact hb hx
  · simpa [hx.1, hx.2] using hc x

end VertexRows

open Permutation Equiv.Perm

private theorem eraseReturn_apply_of_ne (p : Equiv.Perm α) {a x : α} (hne : x ≠ a) :
    eraseReturnPoint p a x = if p x = a then p a else p x := by
  rw [eraseReturnPoint, Equiv.Perm.mul_apply]
  by_cases heq : p x = a
  · simp [heq]
  · rw [ite_eq_right heq, Equiv.swap_apply_of_ne_of_ne heq (fun h => hne (p.injective h))]

private theorem erasePair_apply_eraseReturn (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (x : PairSurvivor a b) : (erasePair p a b hab x).val =
      eraseReturnPoint (eraseReturnPoint p a) b x.val := by
  rw [erasePair_apply_val, eraseReturn_apply_of_ne _ x.prop.2,
    eraseReturn_apply_of_ne _ x.prop.1, eraseReturn_apply_of_ne _ hab.symm]
  have heq : erasePoint p a (pairSurvivorAfterFirst x) = secondAfterFirst hab ↔
      (erasePoint p a (pairSurvivorAfterFirst x)).val = b := Subtype.ext_iff
  simp only [heq, erasePoint_apply_val]
  rfl

private theorem eraseReturn_agrees {p q : Equiv.Perm α} {l : List α}
    (h : ∀ x ∈ l, p x = q x) (hc : ∀ x ∈ l, q x ∈ l) (a : α) :
    ∀ x ∈ l, eraseReturnPoint p a x = eraseReturnPoint q a x := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    rw [eraseReturnPoint_fixed, eraseReturnPoint_fixed]
  · rw [eraseReturn_apply_of_ne _ hxa, eraseReturn_apply_of_ne _ hxa, h x hx]
    split
    · rename_i heq
      exact h a (heq ▸ hc x hx)
    · rfl

private theorem eraseReturn_closed {p : Equiv.Perm α} {l : List α}
    (hc : ∀ x ∈ l, p x ∈ l) (a : α) : ∀ x ∈ l, eraseReturnPoint p a x ∈ l := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    simpa only [eraseReturnPoint_fixed] using hx
  · rw [eraseReturn_apply_of_ne _ hxa]
    split
    · rename_i heq
      exact hc a (heq ▸ hc x hx)
    · exact hc x hx

private theorem erasePair_agrees {p : Equiv.Perm α} {l : List α}
    (h : ∀ x ∈ l, p x = l.formPerm x) {a b : α} (hab : a ≠ b)
    (x : PairSurvivor a b) (hx : x.val ∈ l) :
    (erasePair p a b hab x).val = eraseReturnPoint (eraseReturnPoint l.formPerm a) b x.val := by
  rw [erasePair_apply_eraseReturn]
  exact eraseReturn_agrees (eraseReturn_agrees h (fun _ => List.formPerm_apply_mem_of_mem) a)
    (eraseReturn_closed (fun _ => List.formPerm_apply_mem_of_mem) a) b _ hx

/-- Deleting the two darts of a loop removes them from their common row and
retains the cyclic order of the remaining darts. -/
theorem deleteLoop_vertexRows (code : MapCode) (h : code.WellFormed)
    (a : Fin code.dartCount) {between after : List (Fin code.dartCount)}
    {rest : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation ((a :: between ++ code.pairing a :: after) :: rest)) :
    ∃ rows : List (List (Fin (code.deleteEdge h a).dartCount)),
      rows.map (List.map (code.deleteEdgeDart h a)) = (between ++ after) :: rest ∧
      VertexRows (code.deleteEdge h a).rotation rows := by
  let b := code.pairing a
  let embed := code.deleteEdgeDart h a
  have hperm : ((a :: between ++ b :: after) :: rest).flatten.Perm
      (a :: b :: ((between ++ after) :: rest).flatten) := by
    simpa only [List.flatten_cons, List.cons_append, List.append_assoc] using
      (List.perm_middle (a := b) (l₁ := between) (l₂ := after ++ rest.flatten)).cons a
  have hn := hperm.nodup_iff.mp hr.nodup
  have hboth := VertexRows.survives hn (fun x => hperm.mem_iff.mp (hr.covers x))
  refine VertexRows.lift embed (fun x => (hboth x).trans (code.mem_range_deleteEdgeDart h a x).symm)
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 ?_
  intro row hrow x hx
  rcases List.mem_cons.mp hrow with rfl | hrest
  · have hhead : a :: between ++ b :: after ∈ (a :: between ++ b :: after) :: rest := List.mem_cons_self
    have hword := (List.nodup_flatten.mp hr.nodup).1 _ hhead
    let survivor := code.deleteEdgeSurvivors h a x
    have hrot := congrArg Subtype.val (code.deleteEdge_rotation h a x)
    change embed ((code.deleteEdge h a).rotation x) =
      (erasePair (code.rotationPermutation h) a b (h.2.2 a).symm survivor).val at hrot
    have hmem : survivor.val ∈ a :: between ++ b :: after := by
      rcases List.mem_append.mp hx with hi | hi
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hi)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    rw [hrot, erasePair_agrees (l := a :: between ++ b :: after)
      (fun y hy => (hr.follows _ hhead y hy).symm) _ survivor hmem]
    simp only [List.cons_append] at hword ⊢
    rw [eraseReturnPoint_formPerm_head _ _ hword]
    have htail : (between ++ b :: after).Nodup := (List.nodup_cons.mp hword).2
    have hrotate : (between ++ b :: after) ~r (b :: after ++ between) := List.isRotated_append
    have hrotated := hrotate.perm.nodup_iff.mp htail
    rw [List.formPerm_eq_of_isRotated htail hrotate]
    simp only [List.cons_append] at hrotated ⊢
    rw [eraseReturnPoint_formPerm_head _ _ hrotated]
    have hrejoin : (after ++ between) ~r (between ++ after) := List.isRotated_append
    rw [List.formPerm_eq_of_isRotated (List.nodup_cons.mp hrotated).2 hrejoin]
    rfl
  · have hmem : ∀ y ∈ row, y ≠ a ∧ y ≠ b := fun y hy =>
      (hboth y).mp (List.mem_flatten.mpr ⟨row, List.mem_cons_of_mem _ hrest, hy⟩)
    have hsucc := hr.follows row (List.mem_cons_of_mem _ hrest) (embed x) hx
    have hnot := hmem _ (List.formPerm_apply_mem_of_mem hx)
    exact hsucc.trans (code.deleteEdge_rotation_of_successor_survives h a x
      (hsucc ▸ hnot.1) (hsucc ▸ hnot.2)).symm

private theorem formPerm_mapped_swap (l : List α) (hn : l.Nodup) (a b : α) :
    (l.map (Equiv.swap a b)).formPerm = Equiv.swap a b * l.formPerm * Equiv.swap a b := by
  let σ := Equiv.swap a b
  ext x
  obtain ⟨y, rfl⟩ := σ.surjective x
  change (l.map σ).formPerm (σ y) = σ (l.formPerm (σ (σ y)))
  simp only [σ, Equiv.swap_apply_self]
  by_cases hy : y ∈ l
  · exact formPerm_map_apply_of_mem l σ (hn.map σ.injective) y hy
  · have hmap : σ y ∉ l.map σ := by
      rintro hy'
      obtain ⟨z, hz, heq⟩ := List.mem_map.mp hy'
      exact hy (σ.injective heq ▸ hz)
    rw [List.formPerm_apply_of_notMem hmap, List.formPerm_apply_of_notMem hy]

private theorem swapped_vertex_words {a b : α} {left right : List α}
    (hnd : ((a :: left) ++ (b :: right)).Nodup)
    (hkeep : ∀ x ∈ left ++ right, x ≠ a ∧ x ≠ b) :
    ((b :: left) ++ (a :: right)).formPerm =
      ((a :: left).formPerm * (b :: right).formPerm) * Equiv.swap a b := by
  let σ := Equiv.swap a b
  have hleft : left.map σ = left := calc
    _ = left.map id := List.map_congr_left fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (hkeep x (List.mem_append_left _ hx)).1
        (hkeep x (List.mem_append_left _ hx)).2
    _ = left := congrFun List.map_id_fun left
  have hright : right.map σ = right := calc
    _ = right.map id := List.map_congr_left fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (hkeep x (List.mem_append_right _ hx)).1
        (hkeep x (List.mem_append_right _ hx)).2
    _ = right := congrFun List.map_id_fun right
  have hmap : ((a :: left) ++ (b :: right)).map σ = (b :: left) ++ (a :: right) := by
    simp only [List.map_append, List.map_cons, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [show Equiv.swap a b = σ from rfl, hleft, hright]
  rw [← hmap, formPerm_mapped_swap _ hnd, formPerm_merge_at_heads a b left right hnd]
  have hs : Equiv.swap a b * Equiv.swap a b = 1 := by
    ext x
    exact Equiv.swap_apply_self a b x
  simp only [← mul_assoc, hs, one_mul]

private theorem erase_swapped_words {a b : α} {left right : List α}
    (hn : ((b :: left) ++ (a :: right)).Nodup) :
    eraseReturnPoint (eraseReturnPoint ((b :: left) ++ (a :: right)).formPerm a) b =
      (left ++ right).formPerm := by
  have hn' := List.nodup_append_comm.mp hn
  have hn'' := (List.nodup_cons.mp hn').2
  have h1 : ((b :: left) ++ (a :: right)).formPerm = (a :: (right ++ b :: left)).formPerm :=
    List.formPerm_eq_of_isRotated hn List.isRotated_append
  have h2 : (right ++ b :: left).formPerm = (b :: (left ++ right)).formPerm :=
    List.formPerm_eq_of_isRotated hn'' List.isRotated_append
  rw [h1, eraseReturnPoint_formPerm_head a (right ++ (b :: left)) hn', h2,
    eraseReturnPoint_formPerm_head b (left ++ right) (List.nodup_append_comm.mp hn'')]

/-- Contracting an edge between two rows concatenates their remaining ports. -/
theorem contractEdge_vertexRows (code : MapCode) (h : code.WellFormed)
    (a : Fin code.dartCount) {left right : List (Fin code.dartCount)}
    {rest : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation ((a :: left) :: (code.pairing a :: right) :: rest)) :
    ∃ rows : List (List (Fin (code.contractEdge h a).dartCount)),
      rows.map (List.map (code.contractEdgeDart h a)) = (left ++ right) :: rest ∧
      VertexRows (code.contractEdge h a).rotation rows := by
  let b := code.pairing a
  let r := code.rotationPermutation h
  let embed := code.contractEdgeDart h a
  have hab := (h.2.2 a).symm
  have hperm : (((a :: left) :: (b :: right) :: rest).flatten).Perm
      (a :: b :: ((left ++ right) :: rest).flatten) := by
    have h := (List.perm_middle (a := b) (l₁ := left) (l₂ := right ++ rest.flatten)).cons a
    simpa only [List.flatten_cons, List.cons_append, List.append_assoc] using h
  have hn := hperm.nodup_iff.mp hr.nodup
  have hboth := VertexRows.survives hn (fun x => hperm.mem_iff.mp (hr.covers x))
  refine VertexRows.lift embed (fun x => (hboth x).trans
    (code.mem_range_contractEdgeDart h a x).symm) (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 ?_
  intro row hrow x hx
  rcases List.mem_cons.mp hrow with heq | hrest
  · subst row
    have hsplit : (((a :: left) ++ (b :: right)) ++ rest.flatten).Nodup := by
      rw [List.append_assoc]
      exact hr.nodup
    have hwords := (List.nodup_append.mp hsplit).1
    have hdisj := List.disjoint_of_nodup_append hwords
    have hkeep : ∀ z ∈ left ++ right, z ≠ a ∧ z ≠ b := fun z hz =>
      (hboth z).mp (List.mem_flatten.mpr ⟨left ++ right, List.mem_cons_self, hz⟩)
    have hsplice := swapped_vertex_words hwords hkeep
    let σ := Equiv.swap a b
    have hagree (z : Fin code.dartCount) (hz : z ∈ (a :: left) ++ (b :: right)) :
        r z = ((a :: left).formPerm * (b :: right).formPerm) z := by
      rw [Equiv.Perm.mul_apply]
      rcases List.mem_append.mp hz with hleft | hright
      · rw [List.formPerm_apply_of_notMem (fun hm => hdisj hleft hm)]
        exact (hr.follows (a :: left) List.mem_cons_self z hleft).symm
      · rw [List.formPerm_apply_of_notMem
          (fun hm => hdisj hm (List.formPerm_apply_mem_of_mem hright))]
        exact (hr.follows (b :: right) (List.mem_cons_of_mem _ List.mem_cons_self) z hright).symm
    have hswap : Equiv.swap (r a) (r b) * r = r * σ := by
      have hs : r * σ * r⁻¹ = Equiv.swap (r a) (r b) := Equiv.symm_trans_swap_trans a b r
      rw [← hs, mul_assoc, inv_mul_cancel, mul_one]
    have hlocal (z : Fin code.dartCount) (hz : z ∈ (b :: left) ++ (a :: right)) :
        (Equiv.swap (r a) (r b) * r) z = ((b :: left) ++ (a :: right)).formPerm z := by
      rw [hswap, hsplice, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      apply hagree (σ z)
      by_cases ha : z = a
      · subst z
        exact List.mem_append_right _ (by simp [σ])
      by_cases hb : z = b
      · subst z
        exact List.mem_append_left _ (by simp [σ])
      rw [show σ z = z from Equiv.swap_apply_of_ne_of_ne ha hb]
      simpa [ha, hb] using hz
    let survivor := code.contractEdgeSurvivors h a x
    have hrot := congrArg Subtype.val (code.contractEdge_rotation h a x)
    change embed ((code.contractEdge h a).rotation x) =
      (erasePair (Equiv.swap (r a) (r b) * r) a b hab survivor).val at hrot
    have hsurvivor : survivor.val ∈ (b :: left) ++ (a :: right) := by
      change embed x ∈ (b :: left) ++ (a :: right)
      rcases List.mem_append.mp hx with hl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hl)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    have hfirst : ((a :: left) ++ (b :: right)).Perm (a :: b :: (left ++ right)) :=
      (List.perm_middle (a := b) (l₁ := left) (l₂ := right)).cons a
    have hsecond : ((b :: left) ++ (a :: right)).Perm (b :: a :: (left ++ right)) :=
      (List.perm_middle (a := a) (l₁ := left) (l₂ := right)).cons b
    have hswitch : (a :: b :: (left ++ right)).Perm (b :: a :: (left ++ right)) :=
      List.Perm.swap b a _
    have hwords' := ((hfirst.trans hswitch).trans hsecond.symm).nodup_iff.mp hwords
    rw [hrot, erasePair_agrees hlocal hab survivor hsurvivor, erase_swapped_words hwords']
    rfl
  · have hmem : ∀ y ∈ row, y ≠ a ∧ y ≠ b := fun y hy =>
      (hboth y).mp (List.mem_flatten.mpr ⟨row, List.mem_cons_of_mem _ hrest, hy⟩)
    have hsucc := hr.follows row (by simp [hrest]) (embed x) hx
    have hnot := hmem _ (List.formPerm_apply_mem_of_mem hx)
    exact hsucc.trans (code.contractEdge_rotation_of_successor_survives h a x
      (hsucc ▸ hnot.1) (hsucc ▸ hnot.2)).symm

/-- Two darts in a certified vertex row are in the same rotation cycle. -/
theorem sameCycle_of_mem_vertexRow {r : Equiv.Perm α} {rows : List (List α)}
    (hr : VertexRows r rows) {row : List α} (hrow : row ∈ rows)
    {a b : α} (ha : a ∈ row) (hb : b ∈ row) : r.SameCycle a b := by
  by_cases heq : a = b
  · exact heq ▸ Equiv.Perm.SameCycle.refl r a
  have hlen : 2 ≤ row.length := by
    rcases row with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · simp at ha
    · simp at ha hb
      exact (heq (ha.trans hb.symm)).elim
    · simp
  have hret : FirstReturnOnMarked r {x | x ∈ row} row.formPerm := by
    intro x hx
    refine ⟨1, Nat.one_pos, ?_, fun n hn hlt => by omega⟩
    simpa only [pow_one] using (hr.follows row hrow x hx).symm
  exact hret.formPerm_sameCycle r row ((List.nodup_flatten.mp hr.nodup).1 row hrow) hlen a b ha hb

private theorem VertexRows.extract_adjacent {r : Equiv.Perm α} {rows : List (List α)}
    (hr : VertexRows r rows) (a : α) (hadj : r a ≠ a) :
    ∃ (row tail : List α) (rest : List (List α)), rows.Perm (row :: rest) ∧
      row ~r (a :: r a :: tail) := by
  obtain ⟨row, rest, ha, hp⟩ := hr.perm_extract a
  obtain ⟨tail, hrot⟩ := VertexRows.rotate_to_first ha
  have hr' := (hr.perm hp).rotate_head hrot
  have hf := hr'.follows (a :: tail) List.mem_cons_self a List.mem_cons_self
  rcases tail with _ | ⟨b, tail⟩
  · exact (hadj (by simpa using hf.symm)).elim
  · have hn := (List.nodup_flatten.mp hr'.nodup).1 (a :: b :: tail) List.mem_cons_self
    have heq : b = r a := (List.formPerm_apply_head a b tail hn).symm.trans hf
    exact ⟨row, tail, rest, hp, heq ▸ hrot⟩

/-- Choosing a different first dart in the second row preserves its rotation. -/
theorem VertexRows.rotate_second {rotate : α → α} {first second : List α}
    {rest : List (List α)} (hr : VertexRows rotate (first :: second :: rest))
    {other : List α} (hc : second ~r other) :
    VertexRows rotate (first :: other :: rest) := by
  have h1 := hr.perm (List.Perm.swap second first rest)
  exact (h1.rotate_head hc).perm (List.Perm.swap first other rest)

/-- Vertex rows transport along an equivalence. -/
theorem VertexRows.map_equiv {β : Type*} [DecidableEq β]
    (e : α ≃ β) {r : α → α} {r' : β → β}
    {rows : List (List α)} (hr : VertexRows r rows) (hc : ∀ x, e (r x) = r' (e x)) :
    VertexRows r' (rows.map (List.map e)) where
  nodup := List.map_flatten ▸ hr.nodup.map e.injective
  covers y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← List.map_flatten]
    exact List.mem_map.mpr ⟨x, hr.covers x, rfl⟩
  follows row hrow y hy := by
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hn := ((List.nodup_flatten.mp hr.nodup).1 source hs).map e.injective
    rw [formPerm_map_apply_of_mem source e hn x hx, hr.follows source hs x hx, hc]

/-- Vertex rows determine the rotation. -/
theorem VertexRows.rotation_eq {r s : α → α} {rows : List (List α)}
    (hr : VertexRows r rows) (hs : VertexRows s rows) : r = s := by
  funext d
  obtain ⟨row, hi, hd⟩ := List.mem_flatten.mp (hr.covers d)
  exact (hr.follows row hi d hd).symm.trans (hs.follows row hi d hd)

/-- Vertex rows of two systems give vertex rows of their sum. -/
theorem VertexRows.sum {β : Type*} [DecidableEq β]
    {r : α → α} {s : β → β} {left : List (List α)} {right : List (List β)}
    (hl : VertexRows r left) (hr : VertexRows s right) :
    VertexRows (Sum.map r s) (left.map (List.map Sum.inl) ++ right.map (List.map Sum.inr)) := by
  have hflat : (left.map (List.map Sum.inl) ++ right.map (List.map Sum.inr)).flatten =
      left.flatten.map Sum.inl ++ right.flatten.map Sum.inr := by
    rw [List.flatten_append, ← List.map_flatten, ← List.map_flatten]
  refine ⟨?_, ?_, ?_⟩
  · rw [hflat, List.nodup_append]
    refine ⟨hl.nodup.map Sum.inl_injective, hr.nodup.map Sum.inr_injective, ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, hbad⟩ := List.mem_map.mp hy
    cases hbad
  · rw [hflat]
    rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, hl.covers a, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hr.covers b, rfl⟩)
  · intro row hrow x hx
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have hn : (old.map (Sum.inl : α → α ⊕ β)).Nodup :=
        ((List.nodup_flatten.mp hl.nodup).1 old hold).map Sum.inl_injective
      rw [formPerm_map_apply_of_mem old _ hn a ha, hl.follows old hold a ha]
      rfl
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hn : (old.map (Sum.inr : β → α ⊕ β)).Nodup :=
        ((List.nodup_flatten.mp hr.nodup).1 old hold).map Sum.inr_injective
      rw [formPerm_map_apply_of_mem old _ hn b hb, hr.follows old hold b hb]
      rfl

end SymPlGH.Source.Rows
