module

public import SymPlGH.Even.Direct.DigonPlanar

/-!
# Row steps on labelled darts

Lemma 14.23: the rows criterion of `DigonPlanar` with the darts read as labels of any
type (for drawings, a ribbon name and an end), so that row steps are written on the labels of the
ports (`LabelSteps`, `isPlanar_iff_of_labelSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Rows SymPlGH.Source.Permutation

/-- **Maps with the same rows are isomorphic**: two maps whose rows read, through injective
readings compatible with one pairing, as the same rows. -/
theorem isomorphism_of_labelEnds {α : Type} [DecidableEq α] (p : α → α) {M₁ M₂ : MapCode}
    (e₁ : Fin M₁.dartCount → α) (e₂ : Fin M₂.dartCount → α) (i₁ : Function.Injective e₁)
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

/-- Row steps with the deletion of one edge of an empty digon. -/
inductive LabelSteps {α : Type} [DecidableEq α] (p : α → α) : List (List (α)) → List (List (α)) → Prop
  | refl (rows : List (List (α))) : LabelSteps p rows rows
  | contract (a : α) (left right : List (α)) (rest r : List (List (α))) :
      LabelSteps p ((left ++ right) :: rest) r → LabelSteps p ((a :: left) :: (p a :: right) :: rest) r
  | loop (a : α) (after : List (α)) (rest r : List (List (α))) :
      LabelSteps p (after :: rest) r → LabelSteps p ((a :: p a :: after) :: rest) r
  | digon (x c : α) (L R : List (α)) (rest r : List (List (α))) :
      LabelSteps p ((c :: L) :: (R ++ [p c]) :: rest) r →
        LabelSteps p ((x :: c :: L) :: (p c :: p x :: R) :: rest) r
  | perm (rows rows' r : List (List (α))) : rows.Perm rows' → LabelSteps p rows' r → LabelSteps p rows r
  | rotate (row row' : List (α)) (rest r : List (List (α))) :
      row.IsRotated row' → LabelSteps p (row' :: rest) r → LabelSteps p (row :: rest) r

/-- A sequence of label steps reaches a well-formed code with the final rows. -/
theorem exists_end_of_labelSteps {α : Type} [DecidableEq α] (p : α → α) {rows rowsF : List (List (α))}
    (h : LabelSteps p rows rowsF) :
    ∀ (C : MapCode), C.WellFormed → ∀ (emb : Fin C.dartCount → α), Function.Injective emb →
      (∀ d, emb (C.pairing d) = p (emb d)) → ∀ crows, VertexRows C.rotation crows →
      crows.map (List.map emb) = rows →
      ∃ (M : MapCode) (embM : Fin M.dartCount → α) (crowsM : List (List (Fin M.dartCount))),
        C.Reduces M ∧ M.WellFormed ∧ Function.Injective embM ∧ (∀ d, embM (M.pairing d) = p (embM d)) ∧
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
  | digon x c L R rest r _ ih =>
      intro C hw emb inj pair crows hr hc
      obtain ⟨r1,crest1,rfl,h1,hc1⟩ := List.map_eq_cons_iff.mp hc
      obtain ⟨r2,crest,rfl,h2,hc2⟩ := List.map_eq_cons_iff.mp hc1
      obtain ⟨cx,r1',rfl,hx,h1'⟩ := List.map_eq_cons_iff.mp h1
      obtain ⟨cc,cL,rfl,hcc,hL⟩ := List.map_eq_cons_iff.mp h1'
      obtain ⟨d1,r2',rfl,hd1,h2'⟩ := List.map_eq_cons_iff.mp h2
      obtain ⟨d2,cR,rfl,hd2,hR⟩ := List.map_eq_cons_iff.mp h2'
      have e1 : d1 = C.pairing cc := inj (by rw [hd1,pair,hcc])
      have e2 : d2 = C.pairing cx := inj (by rw [hd2,pair,hx])
      subst e1 e2
      have hr' : VertexRows C.rotation ((cx :: cc :: cL) :: (C.pairing cx :: (cR ++ [C.pairing cc])) :: crest) := by
        have swap1 := hr.perm (List.Perm.swap _ _ crest)
        have rot1 := swap1.rotate_head (other := C.pairing cx :: (cR ++ [C.pairing cc])) ⟨1,by simp⟩
        exact rot1.perm (List.Perm.swap _ _ crest)
      obtain ⟨dr,hmap,hdr⟩ := deleteEdge_vertexRows_nonloop C hw cx hr'
      obtain ⟨M,embM,crowsM,hcon,rest'⟩ := ih _ (C.deleteEdge_wellFormed hw cx)
        (fun d => emb (C.deleteEdgeDart hw cx d)) (inj.comp (C.deleteEdgeDart hw cx).injective)
        (fun d => by rw [deleteEdge_pairing,pair]) dr hdr (by
          have := congrArg (List.map (List.map emb)) hmap
          simp only [List.map_map,Function.comp_def,List.map_cons,List.map_append,List.map_nil] at this
          rw [this,hcc,hL,hR,hc2,pair,hcc])
      exact ⟨M,embM,crowsM,.deleteDigon hw cx cc hr hcon,rest'⟩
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



/-- **The rows criterion with labels**: row steps (contractions, adjacent loops, empty digons) on
the rows of `M'` read through an injective labelling compatible with the pairings, ending at the
rows of `M` read through another such labelling: `M'` is plane exactly when `M` is. -/
theorem isPlanar_iff_of_labelSteps {α : Type} [DecidableEq α] (p : α → α) (M' : MapCode) (hw : M'.WellFormed)
    (ℓ : Fin M'.dartCount → α) (inj : Function.Injective ℓ) (pair : ∀ d, ℓ (M'.pairing d) = p (ℓ d))
    {crows : List (List (Fin M'.dartCount))} (hr : VertexRows M'.rotation crows)
    {rows rowsF : List (List α)} (hc : crows.map (List.map ℓ) = rows) (steps : LabelSteps p rows rowsF)
    (M : MapCode) (e : Fin M.dartCount → α) (einj : Function.Injective e)
    (epair : ∀ d, e (M.pairing d) = p (e d)) (rowsM : List (List (Fin M.dartCount)))
    (hM : VertexRows M.rotation rowsM) (final : rowsM.map (List.map e) = rowsF) :
    M'.IsPlanar ↔ M.IsPlanar := by
  obtain ⟨M₁,e₁,r₁,red,_,i₁,p₁,h₁,f₁⟩ := exists_end_of_labelSteps p steps M' hw ℓ inj pair crows hr hc
  obtain ⟨iso⟩ := isomorphism_of_labelEnds p e₁ e i₁ einj p₁ epair h₁ hM (f₁.trans final.symm)
  rw [red.isPlanar_iff,iso.isPlanar_iff]

namespace LabelSteps

variable {α : Type} [DecidableEq α] {p : α → α}

/-- Steps go on to a run of further steps. -/
theorem trans {a b c : List (List α)} (h₁ : LabelSteps p a b) (h₂ : LabelSteps p b c) : LabelSteps p a c := by
  induction h₁ with
  | refl => exact h₂
  | contract a left right rest r _ ih => exact .contract a left right rest c (ih h₂)
  | loop a after rest r _ ih => exact .loop a after rest c (ih h₂)
  | digon x c' L R rest r _ ih => exact .digon x c' L R rest c (ih h₂)
  | perm rows rows' r hp _ ih => exact .perm rows rows' c hp (ih h₂)
  | rotate row row' rest r hr _ ih => exact .rotate row row' rest c hr (ih h₂)

/-- Steps on some rows are steps on these rows followed by others. -/
theorem append_rows {rows rows' : List (List α)} (h : LabelSteps p rows rows') (extra : List (List α)) :
    LabelSteps p (rows ++ extra) (rows' ++ extra) := by
  induction h with
  | refl => exact .refl _
  | contract a left right rest r _ ih => exact .contract a left right (rest ++ extra) _ ih
  | loop a after rest r _ ih => exact .loop a after (rest ++ extra) _ ih
  | digon x c L R rest r _ ih => exact .digon x c L R (rest ++ extra) _ ih
  | perm rows rows' r hp _ ih => exact .perm _ (rows' ++ extra) _ (hp.append_right extra) ih
  | rotate row row' rest r hr _ ih => exact .rotate row row' (rest ++ extra) _ hr ih

/-- Rotate the second row. -/
theorem rotate_second {row₁ row row' : List α} {rest r : List (List α)} (hr : row.IsRotated row')
    (h : LabelSteps p (row₁ :: row' :: rest) r) : LabelSteps p (row₁ :: row :: rest) r :=
  .perm _ (row :: row₁ :: rest) _ (List.Perm.swap _ _ rest) (.rotate row row' (row₁ :: rest) r hr
    (.perm _ (row₁ :: row' :: rest) _ (List.Perm.swap _ _ rest) h))

end LabelSteps

end SymPlGH.Source.MapCode
