module

public import SymPlGH.Even.Direct.LabelSteps
public import SymPlGH.Even.Direct.DigonPlanar
public import SymPlGH.Source.Map.MapContourConsecutiveSplitPlanarity

/-!
# Plane label rows

Lemma 14.23 (every writer replaces a region by a plane gadget). Rows of labels
(one row per vertex, labels of darts with an involution `p` for the pairing) are **plane** (`RowsPlanar`) when they
are the label rows of a plane map. Row steps keep plane rows (`RowsPlanar.steps`), and so does the split of a row into
two consecutive blocks (`RowsPlanar.split`, by `contourConsecutiveSplit_isPlanar`). A map whose label rows are plane is
plane (`RowsPlanar.isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Rows SymPlGH.Source.Permutation

variable {α : Type} [DecidableEq α]

/-- **Plane label rows**: the rows, read through an injective labelling compatible with the pairing `p`, of the
vertex rows of a plane map. -/
def RowsPlanar (p : α → α) (rows : List (List α)) : Prop :=
  ∃ (M : MapCode) (ℓ : Fin M.dartCount → α) (crows : List (List (Fin M.dartCount))),
    M.IsPlanar ∧ Function.Injective ℓ ∧ (∀ d, ℓ (M.pairing d) = p (ℓ d)) ∧ VertexRows M.rotation crows ∧
      crows.map (List.map ℓ) = rows

omit [DecidableEq α] in
/-- The label rows of a plane map are plane. -/
theorem rowsPlanar_of_map (p : α → α) (M : MapCode) (planar : M.IsPlanar) (ℓ : Fin M.dartCount → α)
    (inj : Function.Injective ℓ) (pair : ∀ d, ℓ (M.pairing d) = p (ℓ d))
    {crows : List (List (Fin M.dartCount))} (hr : VertexRows M.rotation crows) :
    RowsPlanar p (crows.map (List.map ℓ)) :=
  ⟨M,ℓ,crows,planar,inj,pair,hr,rfl⟩

/-- **Row steps keep plane rows** (contractions of non-loop edges, deletions of adjacent loops and of one edge of
an empty digon, reorderings and rotations of rows). -/
theorem RowsPlanar.steps {p : α → α} {rows rows' : List (List α)} (h : RowsPlanar p rows)
    (steps : LabelSteps p rows rows') : RowsPlanar p rows' := by
  obtain ⟨M,ℓ,crows,planar,inj,pair,hr,hc⟩ := h
  obtain ⟨M₁,e₁,r₁,red,_,i₁,p₁,h₁,f₁⟩ := exists_end_of_labelSteps p steps M planar.1 ℓ inj pair crows hr hc
  exact ⟨M₁,e₁,r₁,red.isPlanar_iff.mp planar,i₁,p₁,h₁,f₁⟩

omit [DecidableEq α] in
/-- **A consecutive split keeps plane rows**: a row cut into two nonempty consecutive blocks. -/
theorem RowsPlanar.split {p : α → α} {L R : List α} {rest : List (List α)} (h : RowsPlanar p ((L ++ R) :: rest))
    (hL : L ≠ []) (hR : R ≠ []) : RowsPlanar p (L :: R :: rest) := by
  obtain ⟨M,ℓ,crows,planar,inj,pair,hr,hc⟩ := h
  obtain ⟨row,crest,rfl,hrow,hrest⟩ := List.map_eq_cons_iff.mp hc
  -- the row of the map splits at the same place
  have hlen : (row.map ℓ).length = L.length + R.length := by rw [hrow,List.length_append]
  set cL := row.take L.length with hc_l
  set cR := row.drop L.length with hcR
  have hrowSplit : row = cL ++ cR := (List.take_append_drop _ _).symm
  have mL : cL.map ℓ = L := by
    rw [hc_l,List.map_take,hrow,List.take_left' rfl]
  have mR : cR.map ℓ = R := by
    rw [hcR,List.map_drop,hrow,List.drop_left' rfl]
  obtain ⟨a,first,hfirst⟩ : ∃ a first, cL = a :: first := by
    cases h' : cL with
    | nil => exact absurd (by rw [← mL,h']; rfl) hL
    | cons a first => exact ⟨a,first,rfl⟩
  obtain ⟨b,second,hsecond⟩ : ∃ b second, cR = b :: second := by
    cases h' : cR with
    | nil => exact absurd (by rw [← mR,h']; rfl) hR
    | cons b second => exact ⟨b,second,rfl⟩
  have hrows : row :: crest = ([] ++ (a :: first ++ b :: second) :: crest) := by
    rw [List.nil_append,← hfirst,← hsecond,← hrowSplit]
  have rot : M.rotationPermutation planar.1 = contourRowsRotation ([] ++ (a :: first ++ b :: second) :: crest) := by
    rw [← hrows]
    exact eq_contourRowsRotation_of_apply_eq _ hr.nodup hr.covers fun r hr' x hx => by
      rw [rotationPermutation_apply]; exact (hr.follows r hr' x hx).symm
  have nodup : ([] ++ (a :: first ++ b :: second) :: crest).flatten.Nodup := by rw [← hrows]; exact hr.nodup
  have full : ∀ dart, dart ∈ ([] ++ (a :: first ++ b :: second) :: crest).flatten := by
    rw [← hrows]; exact hr.covers
  have planar' := contourConsecutiveSplit_isPlanar M planar [] crest a b first second nodup full rot
  set M' : MapCode := { M with rotation := (contourRowsRotation ([] ++ (a :: first) :: (b :: second) :: crest)) }
    with hM'
  have newRows : ([] ++ (a :: first) :: (b :: second) :: crest).flatten.Nodup := by
    have := nodup
    simp only [List.nil_append,List.flatten_cons,List.cons_append,List.append_assoc] at this ⊢
    exact this
  refine ⟨M',ℓ,(a :: first) :: (b :: second) :: crest,planar',inj,pair,⟨?_,?_,?_⟩,?_⟩
  · simpa using newRows
  · intro d
    have := full d
    simp only [List.nil_append,List.flatten_cons,List.cons_append,List.mem_cons,List.mem_append] at this ⊢
    tauto
  · intro r hr' x hx
    show r.formPerm x = contourRowsRotation ([] ++ (a :: first) :: (b :: second) :: crest) x
    exact (contourRowsRotation_apply_of_mem_row newRows (by simpa using hr') hx).symm
  · simp only [List.map_cons,← hfirst,← hsecond,mL,mR,hrest]

/-- **A map with plane label rows is plane.** -/
theorem RowsPlanar.isPlanar {p : α → α} {rows : List (List α)} (h : RowsPlanar p rows) (M : MapCode)
    (ℓ : Fin M.dartCount → α) (inj : Function.Injective ℓ) (pair : ∀ d, ℓ (M.pairing d) = p (ℓ d))
    {crows : List (List (Fin M.dartCount))} (hr : VertexRows M.rotation crows) (hc : crows.map (List.map ℓ) = rows) :
    M.IsPlanar := by
  obtain ⟨M₀,ℓ₀,crows₀,planar,inj₀,pair₀,hr₀,hc₀⟩ := h
  obtain ⟨iso⟩ := isomorphism_of_labelEnds p ℓ₀ ℓ inj₀ inj pair₀ pair hr₀ hr (hc₀.trans hc.symm)
  exact iso.isPlanar_iff.mp planar

end SymPlGH.Source.MapCode
