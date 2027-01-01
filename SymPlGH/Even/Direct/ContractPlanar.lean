module

public import SymPlGH.Source.Map.MapMoves
public import SymPlGH.Source.Map.MapComponentQuotient
public import SymPlGH.Source.VertexRows
public import SymPlGH.Even.Direct.DrawingMap

/-!
# Planarity by contraction of plane gadgets

Lemma 14.23 (the drawing stays plane because every writer
replaces a vertex or a region by a plane gadget). A map `M'` *contracts to* `M` when finitely many
contractions of non-loop edges, followed by an isomorphism, turn `M'` into `M`
(`MapCode.ContractsTo`). Contracting a non-loop edge preserves and reflects planarity
(`contractEdge_isPlanar_iff`) and isomorphisms preserve it, so `M'` is planar exactly when `M` is
(`MapCode.ContractsTo.isPlanar_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Rows

/-- `M'` contracts to `M`: contractions of non-loop edges and deletions of loops whose two darts
are consecutive at their vertex, then an isomorphism. -/
inductive ContractsTo : MapCode → MapCode → Prop
  | iso {M' M : MapCode} (i : Isomorphism M' M) : ContractsTo M' M
  | step {M' M : MapCode} (hw : M'.WellFormed) (dart : Fin M'.dartCount)
      (nonloop : ¬(M'.rotationPermutation hw).SameCycle dart (M'.pairing dart))
      (rest : ContractsTo (M'.contractEdge hw dart) M) : ContractsTo M' M
  | deleteLoop {M' M : MapCode} (hw : M'.WellFormed) (dart : Fin M'.dartCount)
      (adjacent : M'.rotation dart = M'.pairing dart)
      (rest : ContractsTo (M'.deleteEdge hw dart) M) : ContractsTo M' M

/-- **A map that contracts to a plane map is plane, and conversely.** -/
theorem ContractsTo.isPlanar_iff {M' M : MapCode} (h : M'.ContractsTo M) : M'.IsPlanar ↔ M.IsPlanar := by
  induction h with
  | iso i => exact i.isPlanar_iff
  | step hw dart nonloop _ ih => exact (contractEdge_isPlanar_iff _ hw dart nonloop).symm.trans ih
  | deleteLoop hw dart adjacent _ ih => exact (deleteEdge_isPlanar_iff_adjacent _ hw dart adjacent).symm.trans ih

/-- Steps on rows of darts (darts of an original map with pairing `p`): contract an edge joining
the heads of two rows, delete a loop whose darts are consecutive at the head of a row, reorder the
rows, or rotate the first row. -/
inductive RowSteps {n : ℕ} (p : Fin n → Fin n) : List (List (Fin n)) → List (List (Fin n)) → Prop
  | refl (rows : List (List (Fin n))) : RowSteps p rows rows
  | contract (a : Fin n) (left right : List (Fin n)) (rest r : List (List (Fin n))) :
      RowSteps p ((left ++ right) :: rest) r → RowSteps p ((a :: left) :: (p a :: right) :: rest) r
  | loop (a : Fin n) (after : List (Fin n)) (rest r : List (List (Fin n))) :
      RowSteps p (after :: rest) r → RowSteps p ((a :: p a :: after) :: rest) r
  | perm (rows rows' r : List (List (Fin n))) : rows.Perm rows' → RowSteps p rows' r → RowSteps p rows r
  | rotate (row row' : List (Fin n)) (rest r : List (List (Fin n))) :
      row.IsRotated row' → RowSteps p (row' :: rest) r → RowSteps p (row :: rest) r

/-- A list whose image is a permutation of `l2` is a permutation of a list with image `l2`. -/
theorem perm_preimage {β γ : Type*} (f : β → γ) (l : List β) (l2 : List γ) (h : (l.map f).Perm l2) :
    ∃ l', l.Perm l' ∧ l'.map f = l2 := by
  generalize hm : l.map f = m at h
  induction h generalizing l with
  | nil => exact ⟨[],by simpa using hm,rfl⟩
  | cons x _ ih =>
      obtain ⟨b,lb,rfl,rfl,hb⟩ := List.map_eq_cons_iff.mp hm
      obtain ⟨lb',hp,hf⟩ := ih lb hb
      exact ⟨b :: lb',hp.cons b,by simp [hf]⟩
  | swap x y l1 =>
      obtain ⟨b1,lb,rfl,rfl,hb⟩ := List.map_eq_cons_iff.mp hm
      obtain ⟨b2,lc,rfl,rfl,hc⟩ := List.map_eq_cons_iff.mp hb
      exact ⟨b2 :: b1 :: lc,List.Perm.swap b2 b1 lc,by simp [hc]⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨l1,hp1,hf1⟩ := ih1 l hm
      obtain ⟨l2,hp2,hf2⟩ := ih2 l1 hf1
      exact ⟨l2,hp1.trans hp2,hf2⟩

/-- In a well-formed rotation system, darts in the same cycle as a member of a row lie in that row. -/
theorem mem_row_of_sameCycle {C : MapCode} (hw : C.WellFormed) {rows : List (List (Fin C.dartCount))}
    (hr : VertexRows C.rotation rows) {row : List (Fin C.dartCount)} (hrow : row ∈ rows)
    {a b : Fin C.dartCount} (ha : a ∈ row) (hs : (C.rotationPermutation hw).SameCycle a b) : b ∈ row := by
  have all : ∀ i : ℕ, ((C.rotationPermutation hw) ^ i) a ∈ row := by
    intro i
    induction i with
    | zero => simpa using ha
    | succ i ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,rotationPermutation_apply,← hr.follows row hrow _ ih]
        exact List.formPerm_apply_mem_of_mem ih
  obtain ⟨i,_,rfl⟩ := hs.exists_pow_eq'
  exact all i

end SymPlGH.Source.MapCode

namespace SymPlGH.Record.Direct

open SymPlGH.Source

/-- **A connected plane drawing** (Lemma 14.23): a drawing whose map is plane and connected is a plane
drawing with the nesting record of one outer component, named by the dart `0`. -/
theorem Macro.isPlaneDrawing_of_connected (m : Macro) (planar : m.toMap.IsPlanar) (conn : m.toMap.Connected)
    (pos : 0 < m.toMap.dartCount) : m.IsPlaneDrawing [(0,none)] := by
  refine ⟨planar,⟨⟨by simp,fun c => ?_⟩,by simp,⟨id,by simp⟩⟩⟩
  simp only [List.map_cons,List.map_nil,List.mem_singleton]
  constructor
  · intro hmin
    have := hmin ⟨0,pos⟩ (conn c ⟨0,pos⟩)
    simpa using this
  · intro h target _
    omega

/-- **A plane drawing with outer components only**: a drawing whose map is plane, with the nesting
record listing every component (by its least dart) as an outer component. -/
theorem Macro.isPlaneDrawing_of_minima (m : Macro) (planar : m.toMap.IsPlanar) (cs : List ℕ) (nd : cs.Nodup)
    (minima : ∀ c : Fin m.toMap.dartCount, m.toMap.IsComponentMinimum c ↔ c.val ∈ cs) :
    m.IsPlaneDrawing (cs.map fun c => (c,none)) := by
  refine ⟨planar,⟨⟨?_,fun c => ?_⟩,by simp,⟨id,by simp⟩⟩⟩
  · simpa [List.map_map,Function.comp_def] using nd
  · simpa [List.map_map,Function.comp_def] using minima c

end SymPlGH.Record.Direct
