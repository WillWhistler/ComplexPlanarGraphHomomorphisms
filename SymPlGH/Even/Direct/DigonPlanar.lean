module

public import SymPlGH.Even.Direct.ContractPlanar
public import SymPlGH.Source.Permutation.PermutationContractContourHeads

/-!
# Deleting one edge of an empty digon

Lemma 14.23 (Section 14): an edge parallel to another edge, the two closing
an empty digon, can be removed without changing planarity. With the rows `x :: c :: L` at one end
and `pc :: px :: R` at the other (`px`, `pc` the partners of `x`, `c`), contracting `x` makes `c` a
loop whose darts are consecutive, and deleting it leaves the rows `L ++ R`; in the map without `x`,
contracting `c` leaves the same rows. Two maps reached from one dart set by row steps with the same
final rows are isomorphic (`isomorphism_of_rowEnds`), so the map is plane exactly when the map
without `x` is (`isPlanar_iff_deleteDigon`).

The rows of a map after deleting a non-loop edge are its rows with the two darts removed
(`deleteEdge_vertexRows_nonloop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Rows SymPlGH.Source.Permutation

section Erase

variable {α : Type*} [DecidableEq α]

/-- Erasing a return point away from `a` skips `a`. -/
theorem eraseReturnPoint_apply_ne (p : Equiv.Perm α) {a x : α} (hne : x ≠ a) :
    eraseReturnPoint p a x = if p x = a then p a else p x := by
  rw [eraseReturnPoint,Equiv.Perm.mul_apply]
  by_cases heq : p x = a
  · simp [heq]
  · rw [ite_eq_right heq,Equiv.swap_apply_of_ne_of_ne heq (fun h => hne (p.injective h))]

/-- Erasing a return point depends only on the map on a closed list. -/
theorem eraseReturnPoint_agrees {p q : Equiv.Perm α} {l : List α}
    (h : ∀ x ∈ l, p x = q x) (hc : ∀ x ∈ l, q x ∈ l) (a : α) :
    ∀ x ∈ l, eraseReturnPoint p a x = eraseReturnPoint q a x := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    rw [eraseReturnPoint_fixed,eraseReturnPoint_fixed]
  · rw [eraseReturnPoint_apply_ne _ hxa,eraseReturnPoint_apply_ne _ hxa,h x hx]
    split
    · rename_i heq
      exact h a (heq ▸ hc x hx)
    · rfl

/-- Erasing a return point fixes darts away from `a` whose image is not `a`. -/
theorem eraseReturnPoint_of_ne (p : Equiv.Perm α) {a x : α} (hx : x ≠ a) (h : p x ≠ a) :
    eraseReturnPoint p a x = p x := by
  rw [eraseReturnPoint_apply_ne _ hx,ite_eq_right h]

end Erase

/-- A list in the range of `f` is the image of a list. -/
theorem exists_map_eq' {α β : Type*} (f : β → α) (l : List α)
    (hrange : ∀ a ∈ l, a ∈ Set.range f) : ∃ raw : List β, raw.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a rest ih =>
      obtain ⟨b,rfl⟩ := hrange a (by simp)
      obtain ⟨raw,hraw⟩ := ih fun x hx => hrange x (by simp [hx])
      exact ⟨b :: raw,by simp [hraw]⟩

/-- Vertex rows lift along an embedding covering them. -/
theorem vertexRows_lift {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ↪ α) {rows : List (List α)} {rotate : β → β}
    (hcover : ∀ x, x ∈ rows.flatten ↔ x ∈ Set.range e) (hnodup : rows.flatten.Nodup)
    (hfollows : ∀ row ∈ rows, ∀ x : β, e x ∈ row → row.formPerm (e x) = e (rotate x)) :
    ∃ raw, raw.map (List.map e) = rows ∧ VertexRows rotate raw := by
  obtain ⟨raw,hraw⟩ := exists_map_eq' (List.map e) rows (fun row hrow =>
    exists_map_eq' e row fun x hx => (hcover x).mp (List.mem_flatten.mpr ⟨row,hrow,hx⟩))
  have hflat : raw.flatten.map e = rows.flatten := by rw [List.map_flatten,hraw]
  refine ⟨raw,hraw,(List.nodup_map_iff e.injective).mp (hflat ▸ hnodup),?_,?_⟩
  · intro x
    have hx : e x ∈ raw.flatten.map e := by rw [hflat]; exact (hcover _).mpr ⟨x,rfl⟩
    obtain ⟨y,hy,heq⟩ := List.mem_map.mp hx
    exact (e.injective heq) ▸ hy
  · intro row hrow x hx
    apply e.injective
    have hrow' : row.map e ∈ rows := hraw ▸ List.mem_map.mpr ⟨row,hrow,rfl⟩
    have hn := (List.nodup_flatten.mp hnodup).1 _ hrow'
    rw [← Permutation.formPerm_map_apply_of_mem row e hn x hx]
    exact hfollows _ hrow' x (List.mem_map.mpr ⟨x,hx,rfl⟩)

/-- **The rows after deleting a non-loop edge**: the two darts leave their rows, the cyclic order
of the other darts is kept. -/
theorem deleteEdge_vertexRows_nonloop (code : MapCode) (h : code.WellFormed) (a : Fin code.dartCount)
    {left right : List (Fin code.dartCount)} {rest : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation ((a :: left) :: (code.pairing a :: right) :: rest)) :
    ∃ rows : List (List (Fin (code.deleteEdge h a).dartCount)),
      rows.map (List.map (code.deleteEdgeDart h a)) = left :: right :: rest ∧
      VertexRows (code.deleteEdge h a).rotation rows := by
  set b := code.pairing a
  have hab : a ≠ b := (h.2.2 a).symm
  have hn := hr.nodup
  simp only [List.flatten_cons] at hn
  have rowA : (a :: left).Nodup := (List.nodup_append.mp hn).1
  have rowB : (b :: right).Nodup := (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1
  have disjAB : ∀ x ∈ a :: left, ∀ y ∈ (b :: right) ++ rest.flatten, x ≠ y :=
    fun x hx y hy => (List.nodup_append.mp hn).2.2 x hx y hy
  have disjBR : ∀ x ∈ b :: right, ∀ y ∈ rest.flatten, x ≠ y :=
    fun x hx y hy => (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2 x hx y hy
  have aNotB : ∀ y ∈ b :: right, y ≠ a := fun y hy e => disjAB a List.mem_cons_self y (List.mem_append_left _ hy) e.symm
  have aNotR : ∀ y ∈ rest.flatten, y ≠ a := fun y hy e => disjAB a List.mem_cons_self y (by simp [hy]) e.symm
  have bNotA : ∀ y ∈ a :: left, y ≠ b := fun y hy e => disjAB y hy b (by simp) e
  have bNotR : ∀ y ∈ rest.flatten, y ≠ b := fun y hy e => disjBR b List.mem_cons_self y hy e.symm
  have followA : ∀ y ∈ a :: left, code.rotation y = (a :: left).formPerm y :=
    fun y hy => (hr.follows _ List.mem_cons_self y hy).symm
  have followB : ∀ y ∈ b :: right, code.rotation y = (b :: right).formPerm y :=
    fun y hy => (hr.follows _ (by simp) y hy).symm
  let embed := code.deleteEdgeDart h a
  have rot : ∀ x, embed ((code.deleteEdge h a).rotation x) =
      eraseReturnPoint (eraseReturnPoint (code.rotationPermutation h) a) b (embed x) := by
    intro x
    have := congrArg Subtype.val (code.deleteEdge_rotation h a x)
    rw [erasePair_apply_val_eq_eraseReturnPoint] at this
    exact this
  have aNotL : a ∉ left := (List.nodup_cons.mp rowA).1
  have bNotRt : b ∉ right := (List.nodup_cons.mp rowB).1
  refine vertexRows_lift embed (fun x => ?_) ?_ (fun row hrow x hx => ?_)
  · rw [mem_range_deleteEdgeDart]
    have cov := hr.covers x
    simp only [List.flatten_cons,List.mem_append,List.mem_cons] at cov ⊢
    constructor
    · rintro (hx | hx | hx)
      · exact ⟨fun e => aNotL (by rw [← e]; exact hx),bNotA x (List.mem_cons_of_mem _ hx)⟩
      · exact ⟨aNotB x (List.mem_cons_of_mem _ hx),fun e => bNotRt (by rw [show b = x from e.symm]; exact hx)⟩
      · exact ⟨aNotR x hx,bNotR x hx⟩
    · rintro ⟨ha,hb⟩
      rcases cov with (h1 | h1) | ((h1 | h1) | h1)
      · exact absurd h1 ha
      · exact Or.inl h1
      · exact absurd h1 hb
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  · simp only [List.flatten_cons] at hn ⊢
    exact hn.sublist (List.Sublist.append (List.sublist_cons_self a left)
      (List.Sublist.append (List.sublist_cons_self b right) (List.Sublist.refl _)))
  · rw [rot x]
    simp only [List.mem_cons] at hrow
    rcases hrow with h1 | h1 | hrest
    · rw [h1] at hx ⊢
      have hxA : embed x ∈ a :: left := List.mem_cons_of_mem _ hx
      have step1 : eraseReturnPoint (code.rotationPermutation h) a (embed x) = left.formPerm (embed x) := by
        rw [eraseReturnPoint_agrees (q := (a :: left).formPerm) (l := a :: left)
          (fun y hy => by rw [rotationPermutation_apply]; exact followA y hy)
          (fun _ => List.formPerm_apply_mem_of_mem) a _ hxA,
          eraseReturnPoint_formPerm_head _ _ rowA]
      have inLeft : left.formPerm (embed x) ∈ left := List.formPerm_apply_mem_of_mem hx
      have ne2 : eraseReturnPoint (code.rotationPermutation h) a (embed x) ≠ b := by
        rw [step1]; exact bNotA _ (List.mem_cons_of_mem _ inLeft)
      rw [eraseReturnPoint_of_ne _ (bNotA _ hxA) ne2,step1]
    · rw [h1] at hx ⊢
      have hxB : embed x ∈ b :: right := List.mem_cons_of_mem _ hx
      have agree : ∀ y ∈ b :: right,
          eraseReturnPoint (code.rotationPermutation h) a y = (b :: right).formPerm y := by
        intro y hy
        have ne : (code.rotationPermutation h) y ≠ a := by
          rw [rotationPermutation_apply,followB y hy]
          exact aNotB _ (List.formPerm_apply_mem_of_mem hy)
        rw [eraseReturnPoint_of_ne _ (aNotB y hy) ne,rotationPermutation_apply,followB y hy]
      rw [eraseReturnPoint_agrees agree (fun _ => List.formPerm_apply_mem_of_mem) b _ hxB,
        eraseReturnPoint_formPerm_head _ _ rowB]
    · have hxR : embed x ∈ rest.flatten := List.mem_flatten.mpr ⟨row,hrest,hx⟩
      have succ := hr.follows row (by simp [hrest]) (embed x) hx
      have succR : code.rotation (embed x) ∈ rest.flatten :=
        List.mem_flatten.mpr ⟨row,hrest,succ ▸ List.formPerm_apply_mem_of_mem hx⟩
      have ne1 : (code.rotationPermutation h) (embed x) ≠ a := by
        rw [rotationPermutation_apply]; exact aNotR _ succR
      have first : eraseReturnPoint (code.rotationPermutation h) a (embed x) = code.rotation (embed x) := by
        rw [eraseReturnPoint_of_ne _ (aNotR _ hxR) ne1,rotationPermutation_apply]
      have ne2 : eraseReturnPoint (code.rotationPermutation h) a (embed x) ≠ b := by
        rw [first]; exact bNotR _ succR
      rw [eraseReturnPoint_of_ne _ (bNotR _ hxR) ne2,first,succ]

/-- **The end of a run of row steps** is a map reached by contractions and loop deletions, whose
rows read (through an injective reading compatible with the pairings) as the final rows. -/
theorem exists_end_of_rowSteps {n : ℕ} (p : Fin n → Fin n) {rows rowsF : List (List (Fin n))}
    (h : RowSteps p rows rowsF) :
    ∀ (C : MapCode), C.WellFormed → ∀ (emb : Fin C.dartCount → Fin n), Function.Injective emb →
      (∀ d, emb (C.pairing d) = p (emb d)) → ∀ crows, VertexRows C.rotation crows →
      crows.map (List.map emb) = rows →
      ∃ (M : MapCode) (embM : Fin M.dartCount → Fin n) (crowsM : List (List (Fin M.dartCount))),
        C.ContractsTo M ∧ M.WellFormed ∧ Function.Injective embM ∧ (∀ d, embM (M.pairing d) = p (embM d)) ∧
          VertexRows M.rotation crowsM ∧ crowsM.map (List.map embM) = rowsF := by
  induction h with
  | refl rows =>
      intro C hw emb inj pair crows hr hc
      exact ⟨C,emb,crows,.iso (Isomorphism.refl C),hw,inj,pair,hr,hc⟩
  | contract a left right rest r _ ih =>
      intro C hw emb inj pair crows hr hc
      obtain ⟨r1,crest1,rfl,h1,hc1⟩ := List.map_eq_cons_iff.mp hc
      obtain ⟨r2,crest,rfl,h2,hc2⟩ := List.map_eq_cons_iff.mp hc1
      obtain ⟨ca,cl,rfl,ha,hl⟩ := List.map_eq_cons_iff.mp h1
      obtain ⟨cb,cr,rfl,hb,hrr⟩ := List.map_eq_cons_iff.mp h2
      have cbEq : cb = C.pairing ca := inj (by rw [hb,pair,ha])
      subst cbEq
      have nonloop : ¬(C.rotationPermutation hw).SameCycle ca (C.pairing ca) := by
        intro hs
        have mem := mem_row_of_sameCycle hw hr List.mem_cons_self List.mem_cons_self hs
        have nd := hr.nodup
        simp only [List.flatten_cons] at nd
        exact (List.nodup_append.mp nd).2.2 _ mem _ (by simp) rfl
      obtain ⟨rows',hmap,hr'⟩ := contractEdge_vertexRows C hw ca hr
      obtain ⟨M,embM,crowsM,hcon,rest'⟩ := ih _ (C.contractEdge_wellFormed hw ca)
        (fun d => emb (C.contractEdgeDart hw ca d)) (inj.comp (C.contractEdgeDart hw ca).injective)
        (fun d => by rw [contractEdge_pairing,pair]) rows' hr' (by
          have := congrArg (List.map (List.map emb)) hmap
          simp only [List.map_map,Function.comp_def,List.map_cons,List.map_append] at this
          rw [this,hl,hrr,hc2])
      exact ⟨M,embM,crowsM,.step hw ca nonloop hcon,rest'⟩
  | loop a after rest r _ ih =>
      intro C hw emb inj pair crows hr hc
      obtain ⟨r1,crest,rfl,h1,hc1⟩ := List.map_eq_cons_iff.mp hc
      obtain ⟨ca,c1,rfl,ha,h1'⟩ := List.map_eq_cons_iff.mp h1
      obtain ⟨cb,cafter,rfl,hb,haf⟩ := List.map_eq_cons_iff.mp h1'
      have cbEq : cb = C.pairing ca := inj (by rw [hb,pair,ha])
      subst cbEq
      have adjacent : C.rotation ca = C.pairing ca := by
        rw [← hr.follows _ List.mem_cons_self ca List.mem_cons_self]
        have nd := hr.nodup
        simp only [List.flatten_cons] at nd
        exact List.formPerm_apply_head _ _ _ (List.nodup_append.mp nd).1
      obtain ⟨rows',hmap,hr'⟩ := deleteLoop_vertexRows C hw ca (between := []) (by simpa using hr)
      obtain ⟨M,embM,crowsM,hcon,rest'⟩ := ih _ (C.deleteEdge_wellFormed hw ca)
        (fun d => emb (C.deleteEdgeDart hw ca d)) (inj.comp (C.deleteEdgeDart hw ca).injective)
        (fun d => by rw [deleteEdge_pairing,pair]) rows' hr' (by
          have := congrArg (List.map (List.map emb)) hmap
          simp only [List.map_map,Function.comp_def,List.map_cons,List.nil_append] at this
          rw [this,haf,hc1])
      exact ⟨M,embM,crowsM,.deleteLoop hw ca adjacent hcon,rest'⟩
  | perm rows rows' r hp _ ih =>
      intro C hw emb inj pair crows hr hc
      subst hc
      obtain ⟨crows',hp',hf⟩ := perm_preimage (List.map emb) crows rows' hp
      exact ih C hw emb inj pair crows' (hr.perm hp') hf
  | rotate row row' rest r hrot _ ih =>
      intro C hw emb inj pair crows hr hc
      obtain ⟨crow,crest,rfl,h1,hc1⟩ := List.map_eq_cons_iff.mp hc
      obtain ⟨k,rfl⟩ := hrot
      exact ih C hw emb inj pair ((crow.rotate k) :: crest) (hr.rotate_head ⟨k,rfl⟩) (by simp [List.map_rotate,h1,hc1])

/-- **Maps with the same rows are isomorphic**: two maps whose rows read, through injective
readings compatible with one pairing, as the same rows. -/
theorem isomorphism_of_rowEnds {n : ℕ} (p : Fin n → Fin n) {M₁ M₂ : MapCode}
    (e₁ : Fin M₁.dartCount → Fin n) (e₂ : Fin M₂.dartCount → Fin n) (i₁ : Function.Injective e₁)
    (i₂ : Function.Injective e₂) (p₁ : ∀ d, e₁ (M₁.pairing d) = p (e₁ d)) (p₂ : ∀ d, e₂ (M₂.pairing d) = p (e₂ d))
    {r₁ : List (List (Fin M₁.dartCount))} {r₂ : List (List (Fin M₂.dartCount))}
    (h₁ : VertexRows M₁.rotation r₁) (h₂ : VertexRows M₂.rotation r₂)
    (same : r₁.map (List.map e₁) = r₂.map (List.map e₂)) : Nonempty (Isomorphism M₁ M₂) := by
  have flat : r₁.flatten.map e₁ = r₂.flatten.map e₂ := by rw [List.map_flatten,List.map_flatten,same]
  have range : ∀ d : Fin M₁.dartCount, ∃ d' : Fin M₂.dartCount, e₂ d' = e₁ d := by
    intro d
    have : e₁ d ∈ r₂.flatten.map e₂ := flat ▸ List.mem_map_of_mem (h₁.covers d)
    obtain ⟨d',_,h⟩ := List.mem_map.mp this
    exact ⟨d',h⟩
  choose f hf using range
  have finj : Function.Injective f := fun a b h => i₁ (by rw [← hf a,← hf b,h])
  have fsurj : Function.Surjective f := by
    intro y
    have : e₂ y ∈ r₁.flatten.map e₁ := flat ▸ List.mem_map_of_mem (h₂.covers y)
    obtain ⟨d,_,h⟩ := List.mem_map.mp this
    exact ⟨d,i₂ ((hf d).trans h)⟩
  let eq := Equiv.ofBijective f ⟨finj,fsurj⟩
  have rowsEq : r₁.map (List.map eq) = r₂ := by
    have inj2 : Function.Injective (List.map (List.map e₂)) :=
      List.map_injective_iff.mpr (List.map_injective_iff.mpr i₂)
    apply inj2
    rw [← same,List.map_map]
    refine List.map_congr_left fun row _ => ?_
    simp only [Function.comp_apply,List.map_map]
    exact List.map_congr_left fun d _ => hf d
  have hT := h₁.map_equiv eq (r' := fun y => eq (M₁.rotation (eq.symm y))) fun x => by simp
  rw [rowsEq] at hT
  have rot := hT.rotation_eq h₂
  refine ⟨⟨eq,fun d => ?_,fun d => ?_⟩⟩
  · have := congrFun rot (eq d)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · apply i₂
    show e₂ (f (M₁.pairing d)) = e₂ (M₂.pairing (f d))
    rw [hf,p₁,p₂,hf]

/-- **Deleting one edge of an empty digon** keeps planarity: the rows `x :: c :: L` and
`pc :: px :: R` (the edges `x` and `c` parallel, consecutive at both ends). -/
theorem isPlanar_iff_deleteDigon (C : MapCode) (hw : C.WellFormed) (x c : Fin C.dartCount)
    {L R : List (Fin C.dartCount)} {rest : List (List (Fin C.dartCount))}
    (hr : VertexRows C.rotation ((x :: c :: L) :: (C.pairing c :: C.pairing x :: R) :: rest)) :
    C.IsPlanar ↔ (C.deleteEdge hw x).IsPlanar := by
  have inv : ∀ d, C.pairing (C.pairing d) = d := hw.2.1
  -- the rows with the second row rotated to start at the partner of `x`
  have hr' : VertexRows C.rotation ((x :: c :: L) :: (C.pairing x :: (R ++ [C.pairing c])) :: rest) := by
    have swap1 := hr.perm (List.Perm.swap _ _ rest)
    have rot1 := swap1.rotate_head (other := C.pairing x :: (R ++ [C.pairing c]))
      ⟨1,by simp⟩
    exact rot1.perm (List.Perm.swap _ _ rest)
  -- the map itself: contract `x`, then delete the loop `c`
  have steps₁ : RowSteps C.pairing ((x :: c :: L) :: (C.pairing x :: (R ++ [C.pairing c])) :: rest)
      ((L ++ R) :: rest) := by
    refine .contract x (c :: L) (R ++ [C.pairing c]) rest _ ?_
    refine .rotate _ (C.pairing c :: c :: (L ++ R)) rest _ ?_ ?_
    · have : (c :: L ++ (R ++ [C.pairing c])) = (c :: (L ++ R)) ++ [C.pairing c] := by simp
      rw [this]
      exact (List.isRotated_append (l := c :: (L ++ R)) (l' := [C.pairing c]))
    · have := RowSteps.loop (p := C.pairing) (C.pairing c) (L ++ R) rest _ (.refl _)
      rwa [inv c] at this
  -- the map without `x`: contract `c`
  obtain ⟨dr,hmap,hdr⟩ := deleteEdge_vertexRows_nonloop C hw x hr'
  have steps₂ : RowSteps C.pairing ((c :: L) :: (R ++ [C.pairing c]) :: rest) ((L ++ R) :: rest) := by
    refine .perm _ ((R ++ [C.pairing c]) :: (c :: L) :: rest) _ (List.Perm.swap _ _ rest) ?_
    refine .rotate _ (C.pairing c :: R) _ _ (List.isRotated_append (l := R) (l' := [C.pairing c])) ?_
    refine .perm _ ((c :: L) :: (C.pairing c :: R) :: rest) _ (List.Perm.swap _ _ rest) ?_
    exact .contract c L R rest _ (.refl _)
  obtain ⟨M₁,e₁,r₁,c₁,_,i₁,p₁,h₁,f₁⟩ := exists_end_of_rowSteps _ steps₁ C hw id Function.injective_id
    (fun _ => rfl) _ hr' (by simp)
  obtain ⟨M₂,e₂,r₂,c₂,_,i₂,p₂,h₂,f₂⟩ := exists_end_of_rowSteps _ steps₂ (C.deleteEdge hw x)
    (C.deleteEdge_wellFormed hw x) (C.deleteEdgeDart hw x) (C.deleteEdgeDart hw x).injective
    (fun d => deleteEdge_pairing C hw x d) dr hdr hmap
  obtain ⟨iso⟩ := isomorphism_of_rowEnds C.pairing e₁ e₂ i₁ i₂ p₁ p₂ h₁ h₂ (f₁.trans f₂.symm)
  rw [c₁.isPlanar_iff,iso.isPlanar_iff,← c₂.isPlanar_iff]


/-- `M'` reduces to `M`: contractions of non-loop edges, deletions of adjacent loops and deletions of
one edge of an empty digon, then an isomorphism. -/
inductive Reduces : MapCode → MapCode → Prop
  | iso {M' M : MapCode} (i : Isomorphism M' M) : Reduces M' M
  | step {M' M : MapCode} (hw : M'.WellFormed) (dart : Fin M'.dartCount)
      (nonloop : ¬(M'.rotationPermutation hw).SameCycle dart (M'.pairing dart))
      (rest : Reduces (M'.contractEdge hw dart) M) : Reduces M' M
  | deleteLoop {M' M : MapCode} (hw : M'.WellFormed) (dart : Fin M'.dartCount)
      (adjacent : M'.rotation dart = M'.pairing dart)
      (rest : Reduces (M'.deleteEdge hw dart) M) : Reduces M' M
  | deleteDigon {M' M : MapCode} (hw : M'.WellFormed) (x c : Fin M'.dartCount)
      {L R : List (Fin M'.dartCount)} {rows : List (List (Fin M'.dartCount))}
      (hr : VertexRows M'.rotation ((x :: c :: L) :: (M'.pairing c :: M'.pairing x :: R) :: rows))
      (rest : Reduces (M'.deleteEdge hw x) M) : Reduces M' M

/-- A map that reduces to another is planar exactly when the other is. -/
theorem Reduces.isPlanar_iff {M' M : MapCode} (h : M'.Reduces M) : M'.IsPlanar ↔ M.IsPlanar := by
  induction h with
  | iso i => exact i.isPlanar_iff
  | step hw dart nonloop _ ih => exact (contractEdge_isPlanar_iff _ hw dart nonloop).symm.trans ih
  | deleteLoop hw dart adjacent _ ih => exact (deleteEdge_isPlanar_iff_adjacent _ hw dart adjacent).symm.trans ih
  | deleteDigon hw x c hr _ ih => exact (isPlanar_iff_deleteDigon _ hw x c hr).trans ih

/-- Row steps with the deletion of one edge of an empty digon. -/
inductive DigonSteps {n : ℕ} (p : Fin n → Fin n) : List (List (Fin n)) → List (List (Fin n)) → Prop
  | refl (rows : List (List (Fin n))) : DigonSteps p rows rows
  | contract (a : Fin n) (left right : List (Fin n)) (rest r : List (List (Fin n))) :
      DigonSteps p ((left ++ right) :: rest) r → DigonSteps p ((a :: left) :: (p a :: right) :: rest) r
  | loop (a : Fin n) (after : List (Fin n)) (rest r : List (List (Fin n))) :
      DigonSteps p (after :: rest) r → DigonSteps p ((a :: p a :: after) :: rest) r
  | digon (x c : Fin n) (L R : List (Fin n)) (rest r : List (List (Fin n))) :
      DigonSteps p ((c :: L) :: (R ++ [p c]) :: rest) r →
        DigonSteps p ((x :: c :: L) :: (p c :: p x :: R) :: rest) r
  | perm (rows rows' r : List (List (Fin n))) : rows.Perm rows' → DigonSteps p rows' r → DigonSteps p rows r
  | rotate (row row' : List (Fin n)) (rest r : List (List (Fin n))) :
      row.IsRotated row' → DigonSteps p (row' :: rest) r → DigonSteps p (row :: rest) r


end SymPlGH.Source.MapCode
