module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13AssignmentRoster
public import SymPlGH.Diagram.HalfEdgeSupportExpansion

/-!
# Physical value of cubic gadget 13

The edge-major assignment roster is used to identify the actual
fixed-palette tensor evaluation with its six-generator spin network.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open scoped Classical BigOperators

variable {K : Type} [Field K]

private theorem m13Compatible_iff (a b : K) (u v : Fin 2)
    (assignment : Fin 26 → Fin 2) :
    ((kowalczykDegreeThreeM13Gadget a b).shape.denote
      (kowalczykDegreeThreeM13Gadget a b).wellFormed
      (kowalczykDegreeThreeM13Gadget a b).signature).Compatible
        assignment
        (![u,v] ∘ (kowalczykDegreeThreeM13Gadget a b).boundaryEquiv) ↔
      (∀ edge : Fin 13,
        assignment (Fin.ofNat 26 (2 * edge.val)) =
          assignment (Fin.ofNat 26 (2 * edge.val + 1))) ∧
      assignment 23 = u ∧ assignment 25 = v := by
  change ((∀ flag : Fin 26,
      assignment (kowalczykDegreeThreeM13Shape.pairing flag) = assignment flag) ∧
      ∀ boundary : Fin 2,
        assignment (kowalczykDegreeThreeM13Shape.boundaryFlag boundary) =
          ![u, v] boundary) ↔ _
  constructor
  · rintro ⟨hpair, hboundary⟩
    constructor
    · intro edge
      have hodd :
          kowalczykDegreeThreeM13Shape.pairing
            (Fin.ofNat 26 (2 * edge.val + 1)) =
              Fin.ofNat 26 (2 * edge.val) := by
        fin_cases edge <;> rfl
      simpa only [hodd] using
        hpair (Fin.ofNat 26 (2 * edge.val + 1))
    · constructor
      · simpa [kowalczykDegreeThreeM13Shape] using hboundary 0
      · simpa [kowalczykDegreeThreeM13Shape] using hboundary 1
  · rintro ⟨hpair, h23, h25⟩
    constructor
    · intro flag
      have h0 := hpair (0 : Fin 13)
      have h1 := hpair (1 : Fin 13)
      have h2 := hpair (2 : Fin 13)
      have h3 := hpair (3 : Fin 13)
      have h4 := hpair (4 : Fin 13)
      have h5 := hpair (5 : Fin 13)
      have h6 := hpair (6 : Fin 13)
      have h7 := hpair (7 : Fin 13)
      have h8 := hpair (8 : Fin 13)
      have h9 := hpair (9 : Fin 13)
      have h10 := hpair (10 : Fin 13)
      have h11 := hpair (11 : Fin 13)
      have h12 := hpair (12 : Fin 13)
      fin_cases flag <;>
        (simp [kowalczykDegreeThreeM13Shape] at *; aesop)
    · intro boundary
      fin_cases boundary
      · simpa [kowalczykDegreeThreeM13Shape] using h23
      · simpa [kowalczykDegreeThreeM13Shape] using h25

private theorem m13_right_signature (a b : K) (row : Fin 2 → Fin 2) :
    closedPaletteSignature (guoWilliamsF2Palette a b)
      2 (true, 0) row =
      guoWilliamsGenerator a b (row 1) (row 0) := by
  simp [closedPaletteSignature, guoWilliamsF2Palette,
    caiFuBoundedCopyPalette, caiFuBinaryCoreSignature]

private theorem m13_left_signature (a b : K) (row : Fin 3 → Fin 2) :
    closedPaletteSignature (guoWilliamsF2Palette a b)
      3 (false, 3) row =
      (caiFuCopySignature (F := K) 3).table (row ∘ Fin.rev) := by
  simp [closedPaletteSignature, guoWilliamsF2Palette,
    caiFuBoundedCopyPalette, List.getElem_map,
    List.getElem_range, caiFuCopySignature]
  rfl

private noncomputable def m13CanonicalVertexWeight
    (a b : K) (u v t left right : Fin 2) : Fin 10 → K :=
  ![guoWilliamsGenerator a b u t, 1,
    guoWilliamsGenerator a b t left,
    guoWilliamsGenerator a b t right, 1, 1,
    guoWilliamsGenerator a b left right,
    guoWilliamsGenerator a b left v,
    guoWilliamsGenerator a b right v, 1]

private theorem m13CanonicalVertexWeight_eq
    (a b : K) (u v t left right : Fin 2) (vertex : Fin 10) :
    (kowalczykDegreeThreeM13Gadget a b).signature vertex
      (fun port =>
        kowalczykDegreeThreeM13FlagAssignment u v t left right
          (kowalczykDegreeThreeM13Shape.portFlag vertex port)) =
      m13CanonicalVertexWeight a b u v t left right vertex := by
  fin_cases vertex <;>
    dsimp [kowalczykDegreeThreeM13Gadget, m13Labels,
      m13CanonicalVertexWeight, kowalczykDegreeThreeM13Shape]
  all_goals
    first | rw [m13_right_signature] | rw [m13_left_signature]
  all_goals
    simp [kowalczykDegreeThreeM13FlagAssignment,
      m13EdgeStates, caiFuCopySignature,
      guoWilliamsGenerator, funext_iff,
      Matrix.cons_val_zero]
  case «0» =>
    fin_cases u <;> fin_cases t <;> rfl
  case «1» =>
    fin_cases t
    · simp [Fin.forall_fin_succ]
      change (0 : Fin 2) = 0
      rfl
    · simp [Fin.forall_fin_succ]
      change (1 : Fin 2) = 1
      rfl
  case «2» =>
    fin_cases left <;> fin_cases t <;> rfl
  case «3» =>
    fin_cases t <;> fin_cases right <;> rfl
  case «4» =>
    fin_cases left <;> simp [Fin.forall_fin_succ]
  case «5» =>
    fin_cases right <;> simp [Fin.forall_fin_succ]
  case «7» =>
    fin_cases left <;> fin_cases v <;> rfl
  case «8» =>
    fin_cases right <;> fin_cases v <;> rfl
  case «9» =>
    fin_cases v <;> simp [Fin.forall_fin_succ]

private theorem m13_canonical_weight
    (a b : K) (u v t left right : Fin 2) :
    let gadget := kowalczykDegreeThreeM13Gadget a b
    let diagram := gadget.shape.denote gadget.wellFormed gadget.signature
    diagram.assignmentWeight
        (kowalczykDegreeThreeM13FlagAssignment u v t left right) =
      guoWilliamsGenerator a b u t *
      guoWilliamsGenerator a b t left *
      guoWilliamsGenerator a b t right *
      guoWilliamsGenerator a b left right *
      guoWilliamsGenerator a b left v *
      guoWilliamsGenerator a b right v := by
  change (∏ vertex : Fin 10,
    (kowalczykDegreeThreeM13Gadget a b).signature vertex
      (fun port =>
        kowalczykDegreeThreeM13FlagAssignment u v t left right
          (kowalczykDegreeThreeM13Shape.portFlag vertex port))) = _
  calc
    (∏ vertex : Fin 10,
      (kowalczykDegreeThreeM13Gadget a b).signature vertex
        (fun port =>
          kowalczykDegreeThreeM13FlagAssignment u v t left right
            (kowalczykDegreeThreeM13Shape.portFlag vertex port))) =
        ∏ vertex : Fin 10,
          m13CanonicalVertexWeight a b u v t left right vertex := by
          apply Finset.prod_congr rfl
          intro vertex _
          exact m13CanonicalVertexWeight_eq a b u v t left right vertex
    _ = _ := by
      simp [m13CanonicalVertexWeight, Fin.prod_univ_succ]
      ring

private theorem m13CopyThree_guarded (bits : Fin 3 → Fin 2) :
    (caiFuCopySignature (F := K) 3).table bits =
      if bits = (fun _ => 0) ∨ bits = (fun _ => 1) then 1 else 0 := by
  have h01 : (fun _ : Fin 3 => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro heq
    have h := congrFun heq (0 : Fin 3)
    norm_num at h
  by_cases h0 : bits = (fun _ => 0)
  · subst bits
    simp [caiFuCopySignature, h01]
  · by_cases h1 : bits = (fun _ => 1)
    · subst bits
      simp [caiFuCopySignature]
      exact h0
    · simp [caiFuCopySignature, h0, h1]

private def M13LocalCondition
    (vertex : Fin 10)
    (row : Fin (kowalczykDegreeThreeM13Shape.arity vertex) → Fin 2) : Prop :=
  (m13Labels vertex).1 = true ∨
    row ∘ Fin.rev = (fun _ => 0) ∨
      row ∘ Fin.rev = (fun _ => 1)

private noncomputable def m13LocalWeight (a b : K)
    (vertex : Fin 10)
    (row : Fin (kowalczykDegreeThreeM13Shape.arity vertex) → Fin 2) : K :=
  if (m13Labels vertex).1 then
    (kowalczykDegreeThreeM13Gadget a b).signature vertex row
  else 1

private theorem m13LocalTensor_guarded (a b : K)
    (vertex : Fin 10)
    (row : Fin (kowalczykDegreeThreeM13Shape.arity vertex) → Fin 2) :
    (kowalczykDegreeThreeM13Gadget a b).signature vertex row =
      if M13LocalCondition vertex row then
        m13LocalWeight a b vertex row else 0 := by
  fin_cases vertex <;>
    dsimp [M13LocalCondition, m13LocalWeight,
      m13Labels, kowalczykDegreeThreeM13Shape]
  all_goals try simp
  all_goals (
    change closedPaletteSignature (guoWilliamsF2Palette a b)
      3 (false, 3) row = _
    exact (m13_left_signature a b row).trans
      (m13CopyThree_guarded (row ∘ Fin.rev)))

private theorem m13CopyRowCondition_iff (row : Fin 3 → Fin 2) :
    (row ∘ Fin.rev = (fun _ => 0) ∨
      row ∘ Fin.rev = (fun _ => 1)) ↔
      row 0 = row 1 ∧ row 1 = row 2 := by
  let x := row 0
  let y := row 1
  let z := row 2
  have hrow : row = ![x,y,z] := by
    funext port
    fin_cases port <;> rfl
  rw [hrow]
  clear_value x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [Function.comp_def, funext_iff, Fin.forall_fin_succ]

private theorem m13Local1_iff (assignment : Fin 26 → Fin 2) :
    M13LocalCondition (1 : Fin 10)
      (fun port => assignment
        (kowalczykDegreeThreeM13Shape.portFlag (1 : Fin 10) port)) ↔
      assignment 1 = assignment 4 ∧ assignment 4 = assignment 2 := by
  have h := m13CopyRowCondition_iff
    (fun port : Fin 3 => assignment
      (kowalczykDegreeThreeM13Shape.portFlag (1 : Fin 10) port))
  convert h using 1 <;>
    simp [M13LocalCondition, m13Labels,
      kowalczykDegreeThreeM13Shape]
  intro _
  rfl

private theorem m13Local4_iff (assignment : Fin 26 → Fin 2) :
    M13LocalCondition (4 : Fin 10)
      (fun port => assignment
        (kowalczykDegreeThreeM13Shape.portFlag (4 : Fin 10) port)) ↔
      assignment 7 = assignment 10 ∧ assignment 10 = assignment 14 := by
  have h := m13CopyRowCondition_iff
    (fun port : Fin 3 => assignment
      (kowalczykDegreeThreeM13Shape.portFlag (4 : Fin 10) port))
  convert h using 1 <;>
    simp [M13LocalCondition, m13Labels,
      kowalczykDegreeThreeM13Shape]

private theorem m13Local5_iff (assignment : Fin 26 → Fin 2) :
    M13LocalCondition (5 : Fin 10)
      (fun port => assignment
        (kowalczykDegreeThreeM13Shape.portFlag (5 : Fin 10) port)) ↔
      assignment 9 = assignment 16 ∧ assignment 16 = assignment 13 := by
  have h := m13CopyRowCondition_iff
    (fun port : Fin 3 => assignment
      (kowalczykDegreeThreeM13Shape.portFlag (5 : Fin 10) port))
  convert h using 1 <;>
    simp [M13LocalCondition, m13Labels,
      kowalczykDegreeThreeM13Shape]

private theorem m13Local9_iff (assignment : Fin 26 → Fin 2) :
    M13LocalCondition (9 : Fin 10)
      (fun port => assignment
        (kowalczykDegreeThreeM13Shape.portFlag (9 : Fin 10) port)) ↔
      assignment 19 = assignment 21 ∧ assignment 21 = assignment 24 := by
  have h := m13CopyRowCondition_iff
    (fun port : Fin 3 => assignment
      (kowalczykDegreeThreeM13Shape.portFlag (9 : Fin 10) port))
  convert h using 1 <;>
    simp [M13LocalCondition, m13Labels,
      kowalczykDegreeThreeM13Shape]

private def M13EQValid (assignment : Fin 26 → Fin 2) : Prop :=
  (assignment 1 = assignment 4 ∧ assignment 4 = assignment 2) ∧
  (assignment 7 = assignment 10 ∧ assignment 10 = assignment 14) ∧
  (assignment 9 = assignment 16 ∧ assignment 16 = assignment 13) ∧
  (assignment 19 = assignment 21 ∧ assignment 21 = assignment 24)

private theorem m13AllLocal_iff (assignment : Fin 26 → Fin 2) :
    (∀ vertex : Fin 10,
      M13LocalCondition vertex
        (fun port => assignment
          (kowalczykDegreeThreeM13Shape.portFlag vertex port))) ↔
      M13EQValid assignment := by
  constructor
  · intro hall
    exact ⟨(m13Local1_iff assignment).mp (hall 1),
      (m13Local4_iff assignment).mp (hall 4),
      (m13Local5_iff assignment).mp (hall 5),
      (m13Local9_iff assignment).mp (hall 9)⟩
  · rintro ⟨h1, h4, h5, h9⟩ vertex
    fin_cases vertex
    all_goals first
      | exact (m13Local1_iff assignment).mpr h1
      | exact (m13Local4_iff assignment).mpr h4
      | exact (m13Local5_iff assignment).mpr h5
      | exact (m13Local9_iff assignment).mpr h9
      | simp [M13LocalCondition, m13Labels]

private theorem m13Valid_iff (u v : Fin 2)
    (assignment : Fin 26 → Fin 2) :
    (((∀ edge : Fin 13,
        assignment (Fin.ofNat 26 (2 * edge.val)) =
          assignment (Fin.ofNat 26 (2 * edge.val + 1))) ∧
      assignment 23 = u ∧ assignment 25 = v) ∧
      M13EQValid assignment) ↔
      KowalczykDegreeThreeM13AssignmentValid u v assignment := by
  unfold KowalczykDegreeThreeM13AssignmentValid M13EQValid
  constructor <;> intro h <;> aesop

set_option maxRecDepth 4096 in
/-- The literal 26-flag planar boundary evaluates to the six-generator
three-spin network, with no circle factor or hidden scalar. -/
theorem kowalczykDegreeThreeM13ActualBoundary_value
    (a b : K) (u v : Fin 2) :
    (kowalczykDegreeThreeM13ActualBoundary a b).sourceValue ![u,v] =
      kowalczykDegreeThreeM13SpinNetwork a b u v := by
  classical
  let gadget := kowalczykDegreeThreeM13Gadget a b
  let diagram := gadget.shape.denote gadget.wellFormed gadget.signature
  have hlocal (vertex : diagram.Vertex)
      (row : Fin (diagram.arity vertex) → Fin 2) :
      diagram.signature vertex row =
        if M13LocalCondition vertex row then
          m13LocalWeight a b vertex row else 0 :=
    m13LocalTensor_guarded a b vertex row
  have hguard (assignment : diagram.FlagAssignment) :
      (diagram.Compatible assignment (![u,v] ∘ gadget.boundaryEquiv) ∧
        ∀ vertex, M13LocalCondition vertex
          (diagram.vertexAssignment assignment vertex)) ↔
      KowalczykDegreeThreeM13AssignmentValid u v assignment := by
    exact ((m13Compatible_iff a b u v assignment).and
      (m13AllLocal_iff assignment)).trans
        (m13Valid_iff u v assignment)
  have hweight (top left right : Fin 2) :
      (∏ vertex : diagram.Vertex,
        m13LocalWeight a b vertex
          (diagram.vertexAssignment
            (kowalczykDegreeThreeM13FlagAssignment
              u v top left right) vertex)) =
      diagram.assignmentWeight
        (kowalczykDegreeThreeM13FlagAssignment
          u v top left right) := by
    unfold HalfEdge.assignmentWeight
    apply Finset.prod_congr rfl
    intro vertex _
    have hvalid := kowalczykDegreeThreeM13FlagAssignment_valid
      u v top left right
    have hsupport := (hguard _).mpr hvalid
    have hvertex := hsupport.2 vertex
    have h := hlocal vertex
      (diagram.vertexAssignment
        (kowalczykDegreeThreeM13FlagAssignment
          u v top left right) vertex)
    simp only [ite_eq_left hvertex] at h
    exact h.symm
  have hterm (top left right : Fin 2) :
      (2 : K) ^ diagram.circles *
        ∏ vertex, m13LocalWeight a b vertex
          (diagram.vertexAssignment
            (kowalczykDegreeThreeM13FlagAssignment
              u v top left right) vertex) =
      guoWilliamsGenerator a b u top *
      guoWilliamsGenerator a b top left *
      guoWilliamsGenerator a b top right *
      guoWilliamsGenerator a b left right *
      guoWilliamsGenerator a b left v *
      guoWilliamsGenerator a b right v := by
    calc
      _ = diagram.assignmentWeight
          (kowalczykDegreeThreeM13FlagAssignment
            u v top left right) := by
            simp only [show diagram.circles = 0 from rfl,
              pow_zero, one_mul]
            exact hweight top left right
      _ = _ := m13_canonical_weight a b u v top left right
  calc
    (kowalczykDegreeThreeM13ActualBoundary a b).sourceValue ![u,v] =
      ∑ assignment : diagram.FlagAssignment,
        if diagram.Compatible assignment
              (![u,v] ∘ gadget.boundaryEquiv) ∧
            ∀ vertex, M13LocalCondition vertex
              (diagram.vertexAssignment assignment vertex) then
          (2 : K) ^ diagram.circles *
            ∏ vertex, m13LocalWeight a b vertex
              (diagram.vertexAssignment assignment vertex)
        else 0 := by
          change diagram.evaluate (![u,v] ∘ gadget.boundaryEquiv) = _
          unfold HalfEdge.evaluate
          apply Finset.sum_congr rfl
          intro assignment _
          rw [HalfEdge.assignmentWeight_eq_if_localSupport
            diagram M13LocalCondition (m13LocalWeight a b) hlocal assignment]
          by_cases hc : diagram.Compatible assignment
              (![u,v] ∘ gadget.boundaryEquiv)
          · by_cases hl : ∀ vertex,
                M13LocalCondition vertex
                  (diagram.vertexAssignment assignment vertex)
            · have hconj : diagram.Compatible assignment
                  (![u,v] ∘ gadget.boundaryEquiv) ∧
                  ∀ vertex, M13LocalCondition vertex
                    (diagram.vertexAssignment assignment vertex) := ⟨hc, hl⟩
              have hl' : ∀ vertex : diagram.Vertex,
                  M13LocalCondition vertex
                    (diagram.vertexAssignment assignment vertex) := hl
              simp only [ite_eq_left hc, ite_eq_left hl', ite_eq_left hconj]
              rfl
            · have hconj : ¬(diagram.Compatible assignment
                  (![u,v] ∘ gadget.boundaryEquiv) ∧
                  ∀ vertex, M13LocalCondition vertex
                    (diagram.vertexAssignment assignment vertex)) :=
                fun h => hl h.2
              have hl' : ¬∀ vertex : diagram.Vertex,
                  M13LocalCondition vertex
                    (diagram.vertexAssignment assignment vertex) := hl
              simp only [ite_eq_left hc, ite_eq_right hl',
                ite_eq_right hconj, mul_zero]
          · have hconj : ¬(diagram.Compatible assignment
                (![u,v] ∘ gadget.boundaryEquiv) ∧
                ∀ vertex, M13LocalCondition vertex
                  (diagram.vertexAssignment assignment vertex)) :=
              fun h => hc h.1
            simp only [ite_eq_right hc, ite_eq_right hconj]
    _ = ∑ assignment : Fin 26 → Fin 2,
        if KowalczykDegreeThreeM13AssignmentValid u v assignment then
          (2 : K) ^ diagram.circles *
            ∏ vertex, m13LocalWeight a b vertex
              (diagram.vertexAssignment assignment vertex)
        else 0 := by
          apply Finset.sum_congr rfl
          intro assignment _
          by_cases h : diagram.Compatible assignment
              (![u,v] ∘ gadget.boundaryEquiv) ∧
            ∀ vertex, M13LocalCondition vertex
              (diagram.vertexAssignment assignment vertex)
          · have hv := (hguard assignment).mp h
            simp only [ite_eq_left h, ite_eq_left hv]
          · have hv : ¬KowalczykDegreeThreeM13AssignmentValid
                u v assignment := by
              exact mt (hguard assignment).mpr h
            simp only [ite_eq_right h, ite_eq_right hv]
    _ = ∑ top : Fin 2, ∑ left : Fin 2, ∑ right : Fin 2,
          (2 : K) ^ diagram.circles *
            ∏ vertex, m13LocalWeight a b vertex
              (diagram.vertexAssignment
                (kowalczykDegreeThreeM13FlagAssignment
                  u v top left right) vertex) := by
          exact kowalczykDegreeThreeM13_sum_valid u v _
    _ = kowalczykDegreeThreeM13SpinNetwork a b u v := by
          unfold kowalczykDegreeThreeM13SpinNetwork
          apply Finset.sum_congr rfl
          intro top _
          apply Finset.sum_congr rfl
          intro left _
          apply Finset.sum_congr rfl
          intro right _
          exact hterm top left right


end SymPlGH.Bridge
