module

public import SymPlGH.Problem.CableComponents
public import SymPlGH.Problem.CableRootedCompileOn

/-!
# The rooted compiler of width `w` with the block on one strand

Every argument of the palette is a `w`-tuple of colours and only its strand
`s₀` carries the block. The free root is tied by the block tie to the strand
`s₀` of one edge of every component of the cable (`cableTarget`); there are no
rims, the drawings themselves join their ports. With the root pinned at `c₀`,
the rooted value is the Holant value of the palette restricted to the
arguments whose strand `s₀` lies in the block of `c₀` (`base_rooted_value`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.GraphComponentCode SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement
open SymPlGH.MixedRootedClass PlanarHom.Fisher
open scoped Classical BigOperators

section Block

variable {A K : Type} [CommSemiring A] [Field K] {d : ℕ} {Bk : Type}

/-- Restricting a palette to colours satisfying a predicate multiplies a row value by the indicator
    that all its ports satisfy the predicate. -/
theorem rowValue_restrictBy (P : Fin d → Prop) (side : List (Statement.Signature A d)) {e : ℕ} (a : Fin e → Fin d)
    (row : Row e) :
    rowValue (side.map (restrictBlockBySig P)) a row =
      if ∀ p ∈ row.ports, P (a p) then rowValue side a row else 0 := by
  by_cases hl : row.label < side.length
  · have hl' : row.label < (side.map (restrictBlockBySig P)).length := by simpa using hl
    rw [rowValue_of_get _ _ _ hl' (restrictBlockBySig P (side.get ⟨row.label, hl⟩)) (by simp),
      rowValue_of_get _ _ _ hl _ rfl]
    by_cases ha : row.ports.length = (side.get ⟨row.label, hl⟩).arity
    · have ha' : row.ports.length = (restrictBlockBySig P (side.get ⟨row.label, hl⟩)).arity := ha
      rw [dite_eq_left_of_eq_true (eq_true ha'), dite_eq_left_of_eq_true (eq_true ha)]
      dsimp only [restrictBlockBySig]
      have equiv : (∀ p : Fin (side.get ⟨row.label, hl⟩).arity, P (a (row.ports.get ⟨p.val, by omega⟩))) ↔
          ∀ x ∈ row.ports, P (a x) := by
        constructor
        · intro h x hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          exact h ⟨i, by omega⟩
        · intro h p
          exact h _ (List.get_mem _ _)
      simp only [equiv]
    · have ha' : ¬ row.ports.length = (restrictBlockBySig P (side.get ⟨row.label, hl⟩)).arity := ha
      rw [dite_eq_right_of_eq_false (eq_false ha'), dite_eq_right_of_eq_false (eq_false ha)]
      simp
  · have hl' : ¬ row.label < (side.map (restrictBlockBySig P)).length := by simpa using hl
    unfold rowValue
    rw [dite_eq_right_of_eq_false (eq_false hl'), dite_eq_right_of_eq_false (eq_false hl)]
    simp

variable (ι : A →+* K) (pal : Palette A d) (blk : Fin d → Bk) (β₀ : Bk)

/-- The tie of a target edge. -/
def edgeTie {e : ℕ} (a : Fin e → Fin d) (x : ℕ) : K :=
  if h : x < e then (if blk (a ⟨x, h⟩) = β₀ then 1 else 0) else 0

/-- Edges joined in the variable graph carry one block when every row does. -/
theorem reach_block (code : RawCode) (a : Fin code.edgeCount → Fin d)
    (hall : ∀ row ∈ code.left ++ code.right, ∀ p ∈ row.ports, ∀ q ∈ row.ports, blk (a p) = blk (a q))
    {u v : ℕ} (h : Reach (variableGraph code).edges u v) (hu : u < code.edgeCount) (hv : v < code.edgeCount) :
    blk (a ⟨u, hu⟩) = blk (a ⟨v, hv⟩) := by
  let f : ℕ → Option Bk := fun n => if hn : n < code.edgeCount then some (blk (a ⟨n, hn⟩)) else none
  suffices key : f u = f v by simpa [f, hu, hv] using key
  clear hv
  induction h with
  | refl => rfl
  | tail _ step ih =>
    rw [ih]
    obtain ⟨_, e, he, hst⟩ := step
    simp only [variableGraph, List.mem_flatMap, List.mem_map] at he
    obtain ⟨row, hrow, pr, hpr, rfl⟩ := he
    have hp1 : pr.1 ∈ row.ports := (List.of_mem_zip hpr).1
    have hp2 : pr.2 ∈ row.ports := List.mem_of_mem_tail (List.of_mem_zip hpr).2
    have uni := hall row hrow pr.1 hp1 pr.2 hp2
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; subst h1; subst h2; simp [f, uni]
    · simp only at h1 h2; subst h1; subst h2; simp [f, uni]

/-- **The ties select the block.** Every edge is joined in the variable graph
to a target edge, and a row vanishes unless the blocks of its arguments agree. -/
theorem ties_block (code : RawCode) (well : code.WellFormed pal)
    (blockLocal : ∀ σ ∈ pal.left ++ pal.right, ∀ x : Fin σ.arity → Fin d,
      (∃ p q, blk (x p) ≠ blk (x q)) → σ.table x = 0)
    (es : List ℕ) (hes : ∀ e ∈ es, e < code.edgeCount)
    (cover : ∀ x : Fin code.edgeCount, ∃ e ∈ es, Reach (variableGraph code).edges e x.val)
    (a : Fin code.edgeCount → Fin d) :
    (es.map (edgeTie blk β₀ a)).prod *
        ι ((code.left.map (rowValue pal.left a)).prod * (code.right.map (rowValue pal.right a)).prod) =
      ι ((code.left.map (rowValue (restrictBlockBy pal (fun x => blk x = β₀)).left a)).prod *
        (code.right.map (rowValue (restrictBlockBy pal (fun x => blk x = β₀)).right a)).prod) := by
  have hmap : ∀ (side : List (Statement.Signature A d)) (rows : List (Row code.edgeCount)),
      rows.map (rowValue (side.map (restrictBlockBySig fun x => blk x = β₀)) a) =
        rows.map fun row => if ∀ p ∈ row.ports, blk (a p) = β₀ then rowValue side a row else 0 :=
    fun side rows => List.map_congr_left fun row _ => rowValue_restrictBy _ side a row
  change _ = ι ((code.left.map (rowValue (pal.left.map (restrictBlockBySig fun x => blk x = β₀)) a)).prod *
    (code.right.map (rowValue (pal.right.map (restrictBlockBySig fun x => blk x = β₀)) a)).prod)
  rw [hmap, hmap]
  by_cases good : ∀ e : Fin code.edgeCount, blk (a e) = β₀
  · have hone : (es.map (edgeTie (K := K) blk β₀ a)).prod = 1 := by
      apply List.prod_eq_one
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have hlt := hes x hx
      simp [edgeTie, hlt, good]
    rw [hone, one_mul]
    congr 3 <;> (apply List.map_congr_left; intro row _; simp [good])
  · push Not at good
    obtain ⟨e0, he0⟩ := good
    have hmem : e0 ∈ sidePorts code.left := List.count_pos_iff.mp (by rw [well.2.2.1 e0]; omega)
    obtain ⟨row0, hrow0, he0row⟩ := List.mem_flatMap.mp hmem
    have rhs0 : (code.left.map fun row =>
        if ∀ p ∈ row.ports, blk (a p) = β₀ then rowValue pal.left a row else 0).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨row0, hrow0, by
        have hn : ¬ (∀ p ∈ row0.ports, blk (a p) = β₀) := fun h => he0 (h e0 he0row)
        simp only [hn, ↓reduceIte]⟩)
    rw [rhs0, zero_mul, map_zero]
    by_cases hz : (code.left.map (rowValue pal.left a)).prod * (code.right.map (rowValue pal.right a)).prod = 0
    · rw [hz, map_zero, mul_zero]
    · have nz : ∀ row ∈ code.left ++ code.right, ∃ side : List (Statement.Signature A d),
          side ⊆ pal.left ++ pal.right ∧ row.Valid side ∧ rowValue side a row ≠ 0 := by
        intro row hrow
        rcases List.mem_append.mp hrow with h | h
        · exact ⟨pal.left, List.subset_append_left _ _, well.1 row h, fun h0 =>
            hz (by rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, h, h0⟩), zero_mul])⟩
        · exact ⟨pal.right, List.subset_append_right _ _, well.2.1 row h, fun h0 =>
            hz (by rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, h, h0⟩), mul_zero])⟩
      have hall : ∀ row ∈ code.left ++ code.right, ∀ p ∈ row.ports, ∀ q ∈ row.ports, blk (a p) = blk (a q) := by
        intro row hrow p hp q hq
        obtain ⟨side, hsub, ⟨hlab, hlen⟩, hne⟩ := nz row hrow
        by_contra hpq
        apply hne
        rw [rowValue_eq _ _ row hlab hlen]
        apply blockLocal _ (hsub (List.get_mem _ _))
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, by simpa using hpq⟩
      obtain ⟨e, he, reach⟩ := cover e0
      have hlt := hes e he
      have same := reach_block blk code a hall reach hlt e0.isLt
      have hzero : (es.map (edgeTie (K := K) blk β₀ a)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨e, he, by
          have hn : ¬ blk (a ⟨e, hlt⟩) = β₀ := by rw [same]; exact he0
          simp [edgeTie, hlt, hn]⟩)
      rw [hzero, zero_mul]

end Block

/-! ### Drawings that join their ports -/

/-- Every vertex of a drawing is joined to a port and consecutive ports are joined. -/
def DrawingConn {n : ℕ} {V E : Type} (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) : Prop :=
  PortConnected G ∧ ∀ k : Fin (n - 1), Conn G (.inl (pathSource k)) (.inl (pathTarget k))

/-- A stemmed gadget is connected. -/
theorem stemmed_conn {b n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (label : E → Fin b) (tie : Fin b) (hG : DrawingConn G) :
    TemplateConn (DrawnTemplate.stemmed G D label tie) := by
  let vtx := (Equiv.refl (Fin n)).sumCongr (Fintype.equivFin (Fin n ⊕ V))
  let ed := Fintype.equivFin (E ⊕ Fin n)
  have tr : ∀ {a c}, Conn (portStemGraph G) a c →
      Conn (DrawnTemplate.stemmed G D label tie).graph (vtx a) (vtx c) :=
    fun h => Conn.reindex vtx ed h
  have toPort : ∀ y : Fin n ⊕ V, ∃ i, Conn (portStemGraph G) (.inr y) (.inl i) := by
    rintro (k | v)
    · exact ⟨k, (stem_conn_new _ k).symm'⟩
    · obtain ⟨p, hp⟩ := hG.1 v
      exact ⟨p, (stem_conn_of _ hp).trans' (stem_conn_new _ p).symm'⟩
  refine ⟨?_, fun k => ?_⟩
  · rintro (i | x)
    · exact ⟨i, Relation.EqvGen.refl _⟩
    · obtain ⟨i, hi⟩ := toPort ((Fintype.equivFin _).symm x)
      refine ⟨i, ?_⟩
      have := tr hi
      have e : vtx (.inr ((Fintype.equivFin _).symm x)) = .inr x :=
        congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply x)
      rw [e] at this
      exact this
  · have h := ((stem_conn_new G (pathSource k)).trans' (stem_conn_of _ (hG.2 k))).trans'
      (stem_conn_new G (pathTarget k)).symm'
    exact tr h

/-- The gadget of a drawing is connected. -/
theorem ofDrawing_conn {b n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E)
    (D : OrderedBoundaryDrawing G) (label : E → Fin b) (hG : DrawingConn G) :
    TemplateConn (DrawnTemplate.ofDrawing G D label) := by
  let vtx := (Equiv.refl (Fin n)).sumCongr (Fintype.equivFin V)
  let ed := Fintype.equivFin E
  have tr : ∀ {a c}, Conn G a c → Conn (DrawnTemplate.ofDrawing G D label).graph (vtx a) (vtx c) :=
    fun h => Conn.reindex vtx ed h
  refine ⟨?_, fun k => tr (hG.2 k)⟩
  rintro (i | x)
  · exact ⟨i, Relation.EqvGen.refl _⟩
  · obtain ⟨p, hp⟩ := hG.1 ((Fintype.equivFin _).symm x)
    refine ⟨p, ?_⟩
    have := tr hp
    have e : vtx (.inr ((Fintype.equivFin _).symm x)) = .inr x :=
      congrArg Sum.inr ((Fintype.equivFin _).apply_symm_apply x)
    rw [e] at this
    exact this

/-- Casting a drawing keeps it connected. -/
theorem castDrawing_conn {A K' C : Type} [CommSemiring A] [CommSemiring K'] [Fintype C] {d' b : ℕ}
    {ι : A →+* K'} {M : Fin b → Matrix C C K'} {colour : Fin d' ≃ C} {σ τ : Statement.Signature A d'} (h : σ = τ)
    (D : BinaryDrawing ι M colour σ) (hD : DrawingConn D.graph) : DrawingConn (castDrawing h D).graph := by
  subst h
  exact hD

/-! ### The rooted value -/

section Assembly

variable {d b w : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C Bk : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt : Fin b) (s₀ : Fin w)

/-- **The rooted compiled graph with the block on the strand `s₀`.** -/
abbrev baseCableGraph (code : RawCode) : MixedCode :=
  compile (templates (drawnFamily (cablePresentation pal w C colour).palette (cableLeft pal drawLeft)
    (cableRight pal drawRight) tie))
    (rootNetworkBy (cablePresentation pal w C colour).palette.left.length bt.val (cableTarget w s₀) (cableCode w code))

/-- The cable target divided by the width is the head of the part divided by the width. -/
theorem cableTarget_div (part : List ℕ) : cableTarget w s₀ part / w = part.headD 0 / w := by
  unfold cableTarget
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := s₀.isLt; omega), Nat.div_eq_of_lt s₀.isLt, zero_add]

/-- The cable edge at block `t / w` and offset `s₀` is `t`, where `t` is the cable target of
    `part`. -/
theorem cableEdge_target (part : List ℕ) {e : ℕ} (hlt : cableTarget w s₀ part < e * w)
    (hx' : cableTarget w s₀ part / w < e) :
    cableEdge (⟨cableTarget w s₀ part / w, hx'⟩ : Fin e) s₀ = ⟨cableTarget w s₀ part, hlt⟩ := by
  apply Fin.ext
  simp only [cableEdge, cableTarget_div]
  rfl

variable (blockOf : C → Bk) (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
variable (blockLocal : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
  (∃ p p', blockOf (colour (x p) s₀) ≠ blockOf (colour (x p') s₀)) → σ.table x = 0)

include hbt blockLocal in
/-- **The rooted value with the block on the strand `s₀`.** -/
theorem base_rooted_value (hw : 0 < w) (code : RawCode) (well : code.WellFormed pal.palette) (tieId : M tie = 1)
    (c₀ : C) :
    rootedClassValue M id c₀ (0, baseCableGraph pal drawLeft drawRight tie bt s₀ code) =
      ι (holant (restrictBlockBy pal.palette (fun x => blockOf (colour x s₀) = blockOf c₀)) code) := by
  have cwell := cable_wellFormed colour pal.palette code well
  have htgt := cableTarget_in code well.2.2.1 s₀
  refine (rootedValue_targets (pal := (cablePresentation pal w C colour).palette)
    (drawLeft := cableLeft pal drawLeft) (drawRight := cableRight pal drawRight) bt (cableCode w code)
    cwell tieId htgt c₀).trans ?_
  unfold holant
  rw [map_sum]
  let blk : Fin d → Bk := fun x => blockOf (colour x s₀)
  let es : List ℕ := (parts (variableGraph (cableCode w code))).map fun P => cableTarget w s₀ P / w
  have hes : ∀ e ∈ es, e < code.edgeCount := by
    intro e he
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have := target_lt htgt ⟨j, hj⟩
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
  have cover : ∀ x : Fin code.edgeCount, ∃ e ∈ es, Reach (variableGraph code).edges e x.val := by
    intro x
    obtain ⟨P, hP, hq⟩ := vertex_mem_part (variableGraph (cableCode w code)) (cableEdge x s₀).val
      (cableEdge x s₀).isLt
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    refine ⟨_, List.mem_map.mpr ⟨_, hP, rfl⟩, ?_⟩
    have reach := together_reach (variableGraph (cableCode w code)) ⟨_, hP, htgt ⟨j, hj⟩, hq⟩
    have := cable_reach_project code reach
    rwa [cableEdge_val_div] at this
  refine Fintype.sum_equiv (strandAssignmentEquiv w code.edgeCount colour) _ _ (fun a' => ?_)
  let a := strandAssignmentEquiv w code.edgeCount colour a'
  have hcol : ∀ (x : Fin code.edgeCount) (t : Fin w), colour (a x) t = colourIndex C (a' (cableEdge x t)) := by
    intro x t
    simp [a, strandAssignmentEquiv]
  have hrows : ((cableCode w code).left.map (rowValue (cablePresentation pal w C colour).palette.left a')).prod *
      ((cableCode w code).right.map (rowValue (cablePresentation pal w C colour).palette.right a')).prod =
      (code.left.map (rowValue pal.palette.left a)).prod * (code.right.map (rowValue pal.palette.right a)).prod := by
    simp only [cableCode, List.map_map]
    congr 2
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour false pal.palette.left a' row
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour true pal.palette.right a' row
  have hties : ((parts (variableGraph (cableCode w code))).map
      (targetTie M bt (colourIndex C) c₀ (cableTarget w s₀) a')).prod = (es.map (edgeTie blk (blockOf c₀) a)).prod := by
    simp only [es, List.map_map]
    congr 1
    apply List.map_congr_left
    intro P hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have hlt : cableTarget w s₀ (parts (variableGraph (cableCode w code)))[j] < code.edgeCount * w :=
      target_lt htgt ⟨j, hj⟩
    have hlt' : cableTarget w s₀ (parts (variableGraph (cableCode w code)))[j] / w < code.edgeCount :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    simp only [Function.comp_apply, targetTie, edgeTie]
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt'), hbt]
    simp only [blk, hcol]
    rw [cableEdge_target s₀ _ hlt hlt', eq_comm (a := blockOf c₀)]
  refine (congrArg₂ (· * ·) hties (congrArg ι hrows)).trans ?_
  exact ties_block ι pal.palette blk (blockOf c₀) code well blockLocal es hes cover a

end Assembly

end SymPlGH.Cable
