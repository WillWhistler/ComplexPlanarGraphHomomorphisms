module

public import SymPlGH.Problem.SameShoreSubstitutionWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedPhysicalSum

/-!
# Exact value of same-shore gadget substitution

The colour at each old vertex is shared by all its incident terminal
slots. The independent private sums supply one copy of the pinned
signature per source-edge occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ShoreTyped

open PlanarHom (TwoTerminal)
open SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators

variable {I E : Type} {G : TwoTerminal I E} [Fintype I] [Fintype E]

/-- The original palette evaluates every private mark word on its
declared colour. The separate shore indicator is part of the signature. -/
def privateMarkWeight {q r : ℕ} (P : Presentation r q)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (i : I) : Fin q ⊕ Fin r → P.field.K
  | .inl y => ((right i).map (fun m => P.rightFields.get m y)).prod
  | .inr x => ((left i).map (fun m => P.leftFields.get m x)).prod

def localColumn {q : ℕ} (g : ShoreTyped G false false) (a b : Fin q)
    (γ : Fin (Fintype.card g.PrivateColumn) → Fin q) : Bool ⊕ g.PrivateColumn → Fin q
  | .inl t => cond t b a
  | .inr i => γ (Fintype.equivFin g.PrivateColumn i)

def localFactor {q r : ℕ} (P : Presentation r q) (g : ShoreTyped G false false)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (a b : Fin q)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q) : P.field.K :=
  (∏ f, P.block (u (Fintype.equivFin g.PrivateRow (g.sameShorePorts f).1))
    (g.localColumn a b v (g.sameShorePorts f).2)) *
  (∏ i, privateMarkWeight P left right ((Fintype.equivFin g.PrivateRow).symm i).val (.inr (u i))) *
  (∏ j, privateMarkWeight P left right ((Fintype.equivFin g.PrivateColumn).symm j).val (.inl (v j)))

/-- The pinned value written by a fixed same-shore template. -/
def sameShoreSignature {q r : ℕ} (P : Presentation r q) (g : ShoreTyped G false false)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length)) :
    Matrix (Fin q) (Fin q) P.field.K :=
  fun a b => ∑ u, ∑ v, g.localFactor P left right a b u v

private def localColouring {q r : ℕ} (g : ShoreTyped G false false)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q) (i : I) : Fin q ⊕ Fin r :=
  match g.privateShoreEquiv i with
  | .inl row => .inr (u (Fintype.equivFin g.PrivateRow row))
  | .inr column => .inl (v (Fintype.equivFin g.PrivateColumn column))

omit [Fintype E] in
private theorem localColouring_row {q r : ℕ} (g : ShoreTyped G false false)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q) (i : g.PrivateRow) :
    g.localColouring u v i.val = .inr (u (Fintype.equivFin g.PrivateRow i)) := by
  unfold localColouring
  have hi : g.privateShoreEquiv i.val = .inl i :=
    Equiv.sumCompl_symm_apply_of_pos (p := fun j : I => g.side (.inr j) = true) i.property
  rw [hi]

omit [Fintype E] in
private theorem localColouring_column {q r : ℕ} (g : ShoreTyped G false false)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q) (i : g.PrivateColumn) :
    g.localColouring u v i.val = .inl (v (Fintype.equivFin g.PrivateColumn i)) := by
  unfold localColouring
  have hi : g.privateShoreEquiv i.val = .inr i :=
    Equiv.sumCompl_symm_apply_of_neg (p := fun j : I => g.side (.inr j) = true) i.property
  rw [hi]

omit [Fintype E] in
private theorem localColouring_good {q r : ℕ} (g : ShoreTyped G false false)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q) (i : I) :
    sumColourShore (g.localColouring u v i) = g.side (.inr i) := by
  by_cases h : g.side (.inr i) = true
  · rw [g.localColouring_row u v ⟨i, h⟩]
    exact h.symm
  · rw [g.localColouring_column u v ⟨i, h⟩]
    exact (Bool.eq_false_iff.mpr h).symm

omit [Fintype E] in
private theorem localColouring_injective {q r : ℕ} (g : ShoreTyped G false false) :
    Function.Injective (fun uv : (Fin (Fintype.card g.PrivateRow) → Fin r) ×
      (Fin (Fintype.card g.PrivateColumn) → Fin q) => g.localColouring uv.1 uv.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ he
  apply Prod.ext
  · funext i
    let row := (Fintype.equivFin g.PrivateRow).symm i
    have h := congrFun he row.val
    change g.localColouring u v row.val = g.localColouring u' v' row.val at h
    rw [g.localColouring_row u v row, g.localColouring_row u' v' row,
      Equiv.apply_symm_apply] at h
    exact Sum.inr.inj h
  · funext i
    let column := (Fintype.equivFin g.PrivateColumn).symm i
    have h := congrFun he column.val
    change g.localColouring u v column.val = g.localColouring u' v' column.val at h
    rw [g.localColouring_column u v column, g.localColouring_column u' v' column,
      Equiv.apply_symm_apply] at h
    exact Sum.inl.inj h

omit [Fintype E] in
private theorem exists_localColouring {q r : ℕ} (g : ShoreTyped G false false)
    (γ : I → Fin q ⊕ Fin r)
    (hγ : ∀ i, sumColourShore (γ i) = g.side (.inr i)) :
    ∃ u v, g.localColouring u v = γ := by
  have rows (i : g.PrivateRow) : ∃ a, γ i.val = .inr a := by
    have hi := (hγ i.val).trans i.property
    cases h : γ i.val with
    | inl a => rw [h] at hi; exact (Bool.false_ne_true hi).elim
    | inr a => exact ⟨a, rfl⟩
  have columns (i : g.PrivateColumn) : ∃ a, γ i.val = .inl a := by
    have hi := (hγ i.val).trans (Bool.eq_false_iff.mpr i.property)
    cases h : γ i.val with
    | inl a => exact ⟨a, rfl⟩
    | inr a => rw [h] at hi; exact (Bool.false_ne_true hi.symm).elim
  let u (i : Fin (Fintype.card g.PrivateRow)) :=
    Classical.choose (rows ((Fintype.equivFin g.PrivateRow).symm i))
  let v (i : Fin (Fintype.card g.PrivateColumn)) :=
    Classical.choose (columns ((Fintype.equivFin g.PrivateColumn).symm i))
  refine ⟨u, v, funext fun i => ?_⟩
  by_cases h : g.side (.inr i) = true
  · rw [g.localColouring_row u v ⟨i, h⟩]
    simpa only [u, Equiv.symm_apply_apply] using (Classical.choose_spec (rows ⟨i, h⟩)).symm
  · rw [g.localColouring_column u v ⟨i, h⟩]
    simpa only [v, Equiv.symm_apply_apply] using (Classical.choose_spec (columns ⟨i, h⟩)).symm

omit [Fintype E] in
private theorem extend_row {q r : ℕ} (g : ShoreTyped G false false) (a b : Fin q)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q)
    (z : Bool ⊕ I) (hz : g.side z = true) :
    TwoTerminal.extend (.inl a) (.inl b) (g.localColouring u v) z =
      .inr (u (Fintype.equivFin g.PrivateRow (g.sameShoreRowPort z hz))) := by
  rcases z with (t | i)
  · cases t
    · exact (Bool.false_ne_true (g.left_side.symm.trans hz)).elim
    · exact (Bool.false_ne_true (g.right_side.symm.trans hz)).elim
  · exact g.localColouring_row u v ⟨i, hz⟩

omit [Fintype E] in
private theorem extend_column {q r : ℕ} (g : ShoreTyped G false false) (a b : Fin q)
    (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q)
    (z : Bool ⊕ I) (hz : g.side z ≠ true) :
    TwoTerminal.extend (.inl a) (.inl b) (g.localColouring u v) z =
      .inl (g.localColumn a b v (g.sameShoreColumnPort z hz)) := by
  rcases z with (t | i)
  · cases t <;> rfl
  · exact g.localColouring_column u v ⟨i, hz⟩

omit [Fintype E] in
private theorem physical_edge_factor {q r : ℕ} (P : Presentation r q) (g : ShoreTyped G false false)
    (a b : Fin q) (u : Fin (Fintype.card g.PrivateRow) → Fin r)
    (v : Fin (Fintype.card g.PrivateColumn) → Fin q) (f : E) :
    symmetricShoreTable (fun y x => P.block x y)
      (TwoTerminal.extend (.inl a) (.inl b) (g.localColouring u v) (G.src f))
      (TwoTerminal.extend (.inl a) (.inl b) (g.localColouring u v) (G.dst f)) =
    P.block (u (Fintype.equivFin g.PrivateRow (g.sameShorePorts f).1))
      (g.localColumn a b v (g.sameShorePorts f).2) := by
  by_cases h : g.side (G.src f) = true
  · have hd : g.side (G.dst f) ≠ true := fun ht => g.edge_alternating f (h.trans ht.symm)
    rw [g.extend_row a b u v (G.src f) h, g.extend_column a b u v (G.dst f) hd]
    simp [symmetricShoreTable, forwardShoreTable, sameShorePorts, h]
  · have hd : g.side (G.dst f) = true := by
      by_contra h'
      exact g.edge_alternating f ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr h').symm)
    rw [g.extend_column a b u v (G.src f) h, g.extend_row a b u v (G.dst f) hd]
    unfold sameShorePorts
    rw [dite_eq_right h]
    simp [symmetricShoreTable, forwardShoreTable]

/-- The signature of the numbered query is exactly the physical
signature with the given private fields and orientation. -/
theorem sameShoreSignature_eq_physical {q r : ℕ} (P : Presentation r q)
    (g : ShoreTyped G false false)
    (left : I → List (Fin P.leftFields.length)) (right : I → List (Fin P.rightFields.length))
    (a b : Fin q) :
    g.sameShoreSignature P left right a b =
      g.privateMarkedPhysicalSum (fun y x => P.block x y)
        (privateMarkWeight P left right) (.inl a) (.inl b) := by
  unfold sameShoreSignature privateMarkedPhysicalSum
  let good (γ : I → Fin q ⊕ Fin r) := ∀ i, sumColourShore (γ i) = g.side (.inr i)
  let term (γ : I → Fin q ⊕ Fin r) :=
    (∏ i, if sumColourShore (γ i) = g.side (.inr i)
      then privateMarkWeight P left right i (γ i) else 0) *
    ∏ e, symmetricShoreTable (fun y x => P.block x y)
      (TwoTerminal.extend (.inl a) (.inl b) γ (G.src e))
      (TwoTerminal.extend (.inl a) (.inl b) γ (G.dst e))
  change _ = ∑ γ, term γ
  have hfilter : (∑ γ : I → Fin q ⊕ Fin r with good γ, term γ) = ∑ γ, term γ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ _
    by_cases hh : good γ
    · rw [ite_eq_left hh]
    · rw [ite_eq_right hh]
      obtain ⟨i, hi⟩ := not_forall.mp hh
      unfold term
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
  rw [← hfilter, ← Fintype.sum_prod_type (fun uv :
    (Fin (Fintype.card g.PrivateRow) → Fin r) × (Fin (Fintype.card g.PrivateColumn) → Fin q) =>
      g.localFactor P left right a b uv.1 uv.2)]
  apply Finset.sum_bij (fun uv _ => g.localColouring uv.1 uv.2)
  · intro uv _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.localColouring_good uv.1 uv.2⟩
  · intro uv _ uv' _ he
    exact g.localColouring_injective he
  · intro γ hγ
    obtain ⟨u, v, hv⟩ := g.exists_localColouring γ (Finset.mem_filter.mp hγ).2
    exact ⟨(u, v), Finset.mem_univ _, hv⟩
  · rintro ⟨u, v⟩ _
    unfold localFactor term
    simp only [g.localColouring_good u v, ite_true, g.physical_edge_factor P a b u v]
    rw [← g.privateShoreEquiv.symm.prod_comp
      (fun i => privateMarkWeight P left right i (g.localColouring u v i)), Fintype.prod_sum_type]
    have row (i : g.PrivateRow) : g.privateShoreEquiv.symm (.inl i) = i.val := rfl
    have column (i : g.PrivateColumn) : g.privateShoreEquiv.symm (.inr i) = i.val := rfl
    simp only [row, column, localColouring_row, localColouring_column]
    rw [← (Fintype.equivFin g.PrivateRow).symm.prod_comp
      (fun i => privateMarkWeight P left right i.val (.inr (u (Fintype.equivFin g.PrivateRow i)))),
      ← (Fintype.equivFin g.PrivateColumn).symm.prod_comp
        (fun i => privateMarkWeight P left right i.val (.inl (v (Fintype.equivFin g.PrivateColumn i))))]
    simp only [Equiv.apply_symm_apply]
    ac_rfl

def blocksAssignmentEquiv (C : Type) (m p : ℕ) :
    (Fin m → Fin p → C) ≃ (Fin (m * p) → C) :=
  (Equiv.curry (Fin m) (Fin p) C).symm.trans
    (finProdFinEquiv.arrowCongr (Equiv.refl C))

@[simp] theorem blocksAssignmentEquiv_apply {C : Type} {m p : ℕ}
    (γ : Fin m → Fin p → C) (i : Fin (m * p)) :
    blocksAssignmentEquiv C m p γ i = γ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := rfl

def columnAssignmentEquiv (C : Type) (n m p : ℕ) :
    ((Fin n → C) × (Fin m → Fin p → C)) ≃ (Fin (n + m * p) → C) :=
  (Equiv.prodCongr (Equiv.refl _) (blocksAssignmentEquiv C m p)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin (m * p)) C).symm.trans
      (finSumFinEquiv.arrowCongr (Equiv.refl C)))

@[simp] theorem columnAssignmentEquiv_old {C : Type} {n m p : ℕ}
    (old : Fin n → C) (new : Fin m → Fin p → C) (i : Fin n) :
    columnAssignmentEquiv C n m p (old, new) (finSumFinEquiv (.inl i)) = old i := by
  simp [columnAssignmentEquiv]

@[simp] theorem columnAssignmentEquiv_new {C : Type} {n m p : ℕ}
    (old : Fin n → C) (new : Fin m → Fin p → C) (i : Fin (m * p)) :
    columnAssignmentEquiv C n m p (old, new) (finSumFinEquiv (.inr i)) =
      new (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  simp [columnAssignmentEquiv]

@[simp] theorem appendPrivateRows_old {C : Type} {n m p : ℕ}
    (old : Fin n → C) (new : Fin p → C) (i : Fin n) :
    appendPrivateRows (m := m) old new (finSumFinEquiv (.inl i)) = old i := by
  rw [finSumFinEquiv_apply_left]
  exact Fin.append_left' _ _ _

@[simp] theorem appendPrivateRows_new {C : Type} {n m p : ℕ}
    (old : Fin n → C) (new : Fin p → C) (i : Fin (m * p)) :
    appendPrivateRows (m := m) old new (finSumFinEquiv (.inr i)) = new (finProdFinEquiv.symm i).2 := by
  rw [finSumFinEquiv_apply_right]
  exact Fin.append_right _ _ _

end SymPlGH.TwoSorted.ShoreTyped
